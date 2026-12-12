import Target

private abbrev Bootstrap.Site (V : Type) := V × Fin 3

private def Bootstrap.adj {V : Type} (G : SimpleGraph V) (v w : Site V) : Prop :=
  G.Adj v.1 w.1 ∧ v.2 ≠ w.2

private noncomputable def Bootstrap.step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (infected : Finset (Site V)) : Finset (Site V) := by
  classical
  exact infected ∪ Finset.univ.filter (fun v => 2 ≤ (infected.filter fun w => adj G v w).card)

private noncomputable def Bootstrap.round {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (initial : Finset (Site V)) (t : ℕ) : Finset (Site V) :=
  Nat.rec (motive := fun _ => Finset (Site V)) initial (fun _ infected => step G infected) t

private def Bootstrap.reached {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (initial : Finset (Site V)) (v : Site V) : Prop :=
  ∃ t, v ∈ round G initial t

private theorem Bootstrap.step_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset (Site V)} (h : I ⊆ J) : step G I ⊆ step G J := by
  classical
  intro v hv
  simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.imp (h ·) (fun hv => hv.trans (Finset.card_le_card (Finset.filter_subset_filter _ h)))

private theorem Bootstrap.round_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (initial : Finset (Site V)) : Monotone (round G initial) := by
  classical
  apply monotone_nat_of_le_succ
  intro t
  exact Finset.subset_union_left

private theorem Bootstrap.reached_of_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {initial : Finset (Site V)} {v : Site V} (h : v ∈ initial) : reached G initial v :=
  ⟨0, h⟩

private theorem Bootstrap.reached_of_neighbors {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {initial : Finset (Site V)} {v w₁ w₂ : Site V} (h₁ : reached G initial w₁)
    (h₂ : reached G initial w₂) (ha₁ : adj G v w₁) (ha₂ : adj G v w₂)
    (hne : w₁ ≠ w₂) : reached G initial v := by
  classical
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  let t := max t₁ t₂
  refine ⟨t + 1, ?_⟩
  change v ∈ step G (round G initial t)
  rw [step, Finset.mem_union]
  right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have z₁ : w₁ ∈ (round G initial t).filter (adj G v) :=
    Finset.mem_filter.mpr ⟨round_mono G initial (le_max_left _ _) ht₁, ha₁⟩
  have z₂ : w₂ ∈ (round G initial t).filter (adj G v) :=
    Finset.mem_filter.mpr ⟨round_mono G initial (le_max_right _ _) ht₂, ha₂⟩
  by_contra! hc
  have hle : ((round G initial t).filter (adj G v)).card ≤ 1 := by
    change ((round G initial t).filter (adj G v)).card < 2 at hc
    omega
  exact hne (Finset.card_le_one.mp hle w₁ z₁ w₂ z₂)

private theorem Bootstrap.all_eventually {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (initial : Finset (Site V)) (h : ∀ v, reached G initial v) :
    ∃ t, round G initial t = Finset.univ := by
  classical
  have localTime (A : Finset (Site V)) : ∃ t, A ⊆ round G initial t := by
    induction A using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert v A hv ih =>
      obtain ⟨t, ht⟩ := h v
      obtain ⟨u, hu⟩ := ih
      refine ⟨max t u, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
      · exact round_mono G initial (le_max_left _ _) ht
      · exact hu.trans (round_mono G initial (le_max_right _ _))
  obtain ⟨t, ht⟩ := localTime Finset.univ
  exact ⟨t, Finset.Subset.antisymm (Finset.subset_univ _) ht⟩

private theorem Bootstrap.spread {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    {initial : Finset (Site V)} {u : V} (hu : ∀ c, reached G initial (u,c)) :
    ∃ t, round G initial t = Finset.univ := by
  apply all_eventually
  have edge_spread (a b : V) (hab : G.Adj a b) (ha : ∀ c, reached G initial (a,c)) :
      ∀ c, reached G initial (b,c) := by
    intro c
    have hc : ∃ d e : Fin 3, c ≠ d ∧ c ≠ e ∧ d ≠ e := by decide +revert
    obtain ⟨d, e, hd, he, hne⟩ := hc
    exact reached_of_neighbors G (ha d) (ha e) ⟨hab.symm, hd⟩ ⟨hab.symm, he⟩
      (fun heq => hne (congrArg Prod.snd heq))
  have walk_spread {a b : V} (walk : G.Walk a b) :
      (∀ c, reached G initial (a,c)) → ∀ c, reached G initial (b,c) := by
    induction walk with
    | nil => exact id
    | cons had _ ih => exact fun hs => ih (edge_spread _ _ had hs)
  intro ⟨v,c⟩
  obtain ⟨w⟩ := hG.preconnected u v
  exact walk_spread w hu c

private def Bootstrap.closes {V : Type} (G : SimpleGraph V) (S : Set (Site V)) : Prop :=
  ∀ v w₁ w₂, w₁ ∈ S → w₂ ∈ S → adj G v w₁ → adj G v w₂ → w₁ ≠ w₂ → v ∈ S

private theorem Bootstrap.reached_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset (Site V)} {S : Set (Site V)} (hS : closes G S)
    (hI : ∀ v ∈ I, v ∈ S) : ∀ v, reached G I v → v ∈ S := by
  classical
  have step_sub (A : Finset (Site V)) (hA : ∀ v ∈ A, v ∈ S) :
      ∀ v ∈ step G A, v ∈ S := by
    intro v hv
    rw [step, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact hA v hv
    · have h := (Finset.mem_filter.mp hv).2
      have hex : ∃ w₁ ∈ A.filter (adj G v), ∃ w₂ ∈ A.filter (adj G v), w₁ ≠ w₂ := by
        by_contra! hle
        have hcard := Finset.card_le_one.mpr hle
        change 2 ≤ (A.filter (adj G v)).card at h
        omega
      obtain ⟨w₁, h₁, w₂, h₂, hne⟩ := hex
      have h₁' := Finset.mem_filter.mp h₁
      have h₂' := Finset.mem_filter.mp h₂
      exact hS v w₁ w₂ (hA _ h₁'.1) (hA _ h₂'.1) h₁'.2 h₂'.2 hne
  have round_sub (t : ℕ) : ∀ v ∈ round G I t, v ∈ S := by
    induction t with
    | zero => exact hI
    | succ t ih => exact step_sub _ ih
  rintro v ⟨t, ht⟩
  exact round_sub t v ht

private def Bootstrap.percolating {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ I : Finset (Site V), I.Nonempty ∧ I.card = k ∧ ∃ t, round G I t = Finset.univ

private theorem Bootstrap.at_most_three {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) : percolating G 3 := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let I : Finset (Site V) := {v} ×ˢ Finset.univ
  refine ⟨I, ⟨(v,0), by simp [I]⟩, by simp [I], ?_⟩
  exact spread G hG (fun c => reached_of_mem G (show (v,c) ∈ I by simp [I]))

private def Bootstrap.triangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

private def Bootstrap.square {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

private theorem Bootstrap.two_triangle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (h : triangle G) : percolating G 2 := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := h
  let I : Finset (Site V) := {(a,0), (a,1)}
  refine ⟨I, ⟨(a,0), by simp [I]⟩, by simp [I], ?_⟩
  have a₀ : reached G I (a,0) := reached_of_mem G (by simp [I])
  have a₁ : reached G I (a,1) := reached_of_mem G (by simp [I])
  have b₂ : reached G I (b,2) :=
    reached_of_neighbors G a₀ a₁ ⟨hab.symm, by change (2 : Fin 3) ≠ 0; decide⟩ ⟨hab.symm, by change (2 : Fin 3) ≠ 1; decide⟩ (by simp)
  have c₂ : reached G I (c,2) :=
    reached_of_neighbors G a₀ a₁ ⟨hca, by change (2 : Fin 3) ≠ 0; decide⟩ ⟨hca, by change (2 : Fin 3) ≠ 1; decide⟩ (by simp)
  have b₀ : reached G I (b,0) :=
    reached_of_neighbors G a₁ c₂ ⟨hab.symm, by change (0 : Fin 3) ≠ 1; decide⟩ ⟨hbc, by change (0 : Fin 3) ≠ 2; decide⟩ (by simp)
  have b₁ : reached G I (b,1) :=
    reached_of_neighbors G a₀ c₂ ⟨hab.symm, by change (1 : Fin 3) ≠ 0; decide⟩ ⟨hbc, by change (1 : Fin 3) ≠ 2; decide⟩ (by simp)
  apply spread G hG (u := b)
  intro i
  fin_cases i
  · exact b₀
  · exact b₁
  · exact b₂

private theorem Bootstrap.two_square {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (h : square G) : percolating G 2 := by
  classical
  obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := h
  let I : Finset (Site V) := {(a,0), (c,0)}
  refine ⟨I, ⟨(a,0), by simp [I]⟩, by simp [I, hac], ?_⟩
  have a₀ : reached G I (a,0) := reached_of_mem G (by simp [I])
  have c₀ : reached G I (c,0) := reached_of_mem G (by simp [I])
  have hb (i : Fin 3) (hi : i ≠ 0) : reached G I (b,i) :=
    reached_of_neighbors G a₀ c₀ ⟨hab.symm, hi⟩ ⟨hbc, hi⟩ (by simp [hac])
  have hd (i : Fin 3) (hi : i ≠ 0) : reached G I (d,i) :=
    reached_of_neighbors G a₀ c₀ ⟨hda, hi⟩ ⟨hcd.symm, hi⟩ (by simp [hac])
  have a₁ : reached G I (a,1) :=
    reached_of_neighbors G (hb 2 (by decide)) (hd 2 (by decide))
      ⟨hab, by change (1 : Fin 3) ≠ 2; decide⟩ ⟨hda.symm, by change (1 : Fin 3) ≠ 2; decide⟩ (by simp [hbd])
  have a₂ : reached G I (a,2) :=
    reached_of_neighbors G (hb 1 (by decide)) (hd 1 (by decide))
      ⟨hab, by change (2 : Fin 3) ≠ 1; decide⟩ ⟨hda.symm, by change (2 : Fin 3) ≠ 1; decide⟩ (by simp [hbd])
  apply spread G hG (u := a)
  intro i
  fin_cases i
  · exact a₀
  · exact a₁
  · exact a₂

private theorem Bootstrap.common_unique {V : Type} (G : SimpleGraph V) (h : ¬ square G)
    {a b u v : V} (hab : a ≠ b) (hau : G.Adj a u) (hbu : G.Adj b u)
    (hav : G.Adj a v) (hbv : G.Adj b v) : u = v := by
  by_contra hne
  exact h ⟨a, u, b, v, hab, hne, hau, hbu.symm, hbv, hav.symm⟩

private theorem Bootstrap.no_common {V : Type} (G : SimpleGraph V) (h : ¬ triangle G)
    {a b v : V} (hab : G.Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b) : False :=
  h ⟨v, a, b, hva, hab, hvb.symm⟩

private theorem Bootstrap.remaining_color (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, (∀ d, d ≠ a ∧ d ≠ b ↔ d = c) ∧ c ≠ a ∧ c ≠ b := by
  decide +revert

private theorem Bootstrap.color_eq (a b c : Fin 3) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (d : Fin 3) (hda : d ≠ a) (hdb : d ≠ b) :
    d = c := by
  decide +revert

private theorem Bootstrap.pair_closed {V : Type} (G : SimpleGraph V)
    {p q : Site V} (h : ∀ v, G.Adj v p.1 → G.Adj v q.1 → False) :
    closes G ({p, q} : Set (Site V)) := by
  intro v w₁ w₂ hw₁ hw₂ h₁ h₂ hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
  · exact (hne rfl).elim
  · exact (h v.1 h₁.1 h₂.1).elim
  · exact (h v.1 h₂.1 h₁.1).elim
  · exact (hne rfl).elim

private def Bootstrap.star {V : Type} (G : SimpleGraph V) (u : V) (c : Fin 3) :
    Set (Site V) :=
  {v | (v.1 = u ∧ v.2 ≠ c) ∨ (G.Adj v.1 u ∧ v.2 = c)}

private theorem Bootstrap.star_closed {V : Type} (G : SimpleGraph V)
    (h₃ : ¬ triangle G) (h₄ : ¬ square G) (u : V) (c : Fin 3) :
    closes G (star G u c) := by
  intro v p q hp hq hvp hvq hpq
  rcases hp with ⟨hpu, hpc⟩ | ⟨hpu, hpc⟩ <;> rcases hq with ⟨hqu, hqc⟩ | ⟨hqu, hqc⟩
  · have hcolors : p.2 ≠ q.2 := fun h => hpq (Prod.ext (hpu.trans hqu.symm) h)
    exact Or.inr ⟨hpu ▸ hvp.1, color_eq _ _ _ hcolors hpc hqc _ hvp.2 hvq.2⟩
  · exact (no_common G h₃ hqu.symm (hpu ▸ hvp.1) hvq.1).elim
  · exact (no_common G h₃ hpu.symm (hqu ▸ hvq.1) hvp.1).elim
  · have hbases : p.1 ≠ q.1 := fun h => hpq (Prod.ext h (hpc.trans hqc.symm))
    exact Or.inl ⟨common_unique G h₄ hbases hvp.1.symm hvq.1.symm hpu hqu, hpc ▸ hvp.2⟩

private theorem Bootstrap.star_proper {V : Type} (G : SimpleGraph V) (u : V) (c : Fin 3) :
    (u,c) ∉ star G u c := by
  simp [star]

private theorem Bootstrap.three_path_closed {V : Type} (G : SimpleGraph V)
    (h₃ : ¬ triangle G) (h₄ : ¬ square G)
    (a b u : V) (cₐ cᵦ cᵤ : Fin 3) (hab : a ≠ b) (hau : G.Adj a u) (hbu : G.Adj b u)
    (hcolor : ∀ d : Fin 3, d ≠ cₐ ∧ d ≠ cᵦ ↔ d = cᵤ) :
    closes G ({(a,cₐ), (b,cᵦ), (u,cᵤ)} : Set (Site V)) := by
  have opposite (v : Site V) (hvₐ : adj G v (a,cₐ)) (hvᵦ : adj G v (b,cᵦ)) :
      v = (u,cᵤ) :=
    Prod.ext (common_unique G h₄ hab hvₐ.1.symm hvᵦ.1.symm hau hbu)
      ((hcolor v.2).mp ⟨hvₐ.2, hvᵦ.2⟩)
  intro v p q hp hq hvp hvq hpq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq ⊢
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact (hpq rfl).elim
  · exact Or.inr (Or.inr (opposite v hvp hvq))
  · exact (no_common G h₃ hau hvp.1 hvq.1).elim
  · exact Or.inr (Or.inr (opposite v hvq hvp))
  · exact (hpq rfl).elim
  · exact (no_common G h₃ hbu hvp.1 hvq.1).elim
  · exact (no_common G h₃ hau hvq.1 hvp.1).elim
  · exact (no_common G h₃ hbu hvq.1 hvp.1).elim
  · exact (hpq rfl).elim

private theorem Bootstrap.stops {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset (Site V)} {S : Set (Site V)} (hS : closes G S)
    (hI : ∀ v ∈ I, v ∈ S) (v : Site V) (hv : v ∉ S) :
    ¬ ∃ t, round G I t = Finset.univ := by
  rintro ⟨t, ht⟩
  exact hv (reached_subset G hS hI v ⟨t, by simp [ht]⟩)

private theorem Bootstrap.other_color (c : Fin 3) : ∃ d : Fin 3, d ≠ c := by
  decide +revert

private theorem Bootstrap.not_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ¬ percolating G 1 := by
  classical
  rintro ⟨I, _, hcard, ht⟩
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨c, hc⟩ := other_color p.2
  have hS : closes G ({p} : Set (Site V)) := by
    intro v a b ha hb _ _ hne
    have ha' : a = p := by simpa using ha
    have hb' : b = p := by simpa using hb
    exact (hne (ha'.trans hb'.symm)).elim
  apply stops G hS (I := {p}) (by simp) (p.1,c) _ ht
  intro hp
  have hp' : (p.1,c) = p := by simpa using hp
  exact hc (congrArg Prod.snd hp')

private theorem Bootstrap.not_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h₃ : ¬ triangle G) (h₄ : ¬ square G) : ¬ percolating G 2 := by
  classical
  rintro ⟨I, _, hcard, ht⟩
  obtain ⟨⟨a, cₐ⟩, ⟨b, cᵦ⟩, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  have pair_subset {S : Set (Site V)} (ha : (a,cₐ) ∈ S) (hb : (b,cᵦ) ∈ S) :
      ∀ v ∈ ({(a,cₐ),(b,cᵦ)} : Finset (Site V)), v ∈ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  by_cases hab : a = b
  · subst b
    have hc : cₐ ≠ cᵦ := by simpa using hpq
    obtain ⟨c, _, hca, hcb⟩ := remaining_color cₐ cᵦ hc
    exact stops G (star_closed G h₃ h₄ a c)
      (pair_subset (Or.inl ⟨rfl, hca.symm⟩) (Or.inl ⟨rfl, hcb.symm⟩))
      (a,c) (star_proper G a c) ht
  · by_cases hcommon : ∃ u, G.Adj a u ∧ G.Adj b u
    · obtain ⟨u, hau, hbu⟩ := hcommon
      by_cases hc : cₐ = cᵦ
      · subst cᵦ
        exact stops G (star_closed G h₃ h₄ u cₐ)
          (pair_subset (Or.inr ⟨hau, rfl⟩) (Or.inr ⟨hbu, rfl⟩))
          (u,cₐ) (star_proper G u cₐ) ht
      · obtain ⟨c, hcolor, hca, _⟩ := remaining_color cₐ cᵦ hc
        have hS := three_path_closed G h₃ h₄ a b u cₐ cᵦ c hab hau hbu hcolor
        have hv : (a,c) ∉ ({(a,cₐ),(b,cᵦ),(u,c)} : Set (Site V)) := by
          simp [hca, hab, hau.ne]
        exact stops G hS (pair_subset (by simp) (by simp)) (a,c) hv ht
    · have hn (v : V) (ha : G.Adj v a) (hb : G.Adj v b) : False :=
        hcommon ⟨v, ha.symm, hb.symm⟩
      obtain ⟨c, hc⟩ := other_color cₐ
      have hv : (a,c) ∉ ({(a,cₐ),(b,cᵦ)} : Set (Site V)) := by simp [hc, hab]
      exact stops G (pair_closed G hn) (pair_subset (by simp) (by simp)) (a,c) hv ht

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G hn hG
  let hnfin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  suffices hc : sInf {k : ℕ | Bootstrap.percolating G k} =
      if Bootstrap.triangle G ∨ Bootstrap.square G then 2 else 3 by
    dsimp only
    convert hc using 1
    · congr 1
      ext k
      simp only [Set.mem_ofPred_eq, Bootstrap.percolating, Bootstrap.round]
      have hstep (I : Finset (Bootstrap.Site (Fin n))) :
          I ∪ Finset.univ.filter (fun v =>
              2 ≤ (I.filter (fun w => G.Adj v.1 w.1 ∧ v.2 ≠ w.2)).card) =
            Bootstrap.step G I := by
        ext v
        simp only [Bootstrap.step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hf : I.filter (fun w => G.Adj v.1 w.1 ∧ v.2 ≠ w.2) =
            I.filter (Bootstrap.adj G v) := by
          ext w
          simp only [Finset.mem_filter, Bootstrap.adj]
        rw [hf]
      simp_rw [hstep]
    · unfold Bootstrap.triangle Bootstrap.square
      split_ifs <;> rfl
  have hthree := Bootstrap.at_most_three G hG
  have hne : ({k : ℕ | Bootstrap.percolating G k} : Set ℕ).Nonempty := ⟨3, hthree⟩
  have hmin : ∀ k, Bootstrap.percolating G k → 2 ≤ k := by
    intro k hk
    by_contra! h
    have hpos : 0 < k := by
      obtain ⟨I, hI, hcard, _⟩ := hk
      rw [← hcard]
      exact Finset.card_pos.mpr hI
    have he : k = 1 := by omega
    exact Bootstrap.not_one G (he ▸ hk)
  split_ifs with h
  · apply le_antisymm
    · apply csInf_le'
      rcases h with ht | hs
      · exact Bootstrap.two_triangle G hG ht
      · exact Bootstrap.two_square G hG hs
    · exact le_csInf hne hmin
  · have hthree' : (3 : ℕ) ∈ {k | Bootstrap.percolating G k} := hthree
    apply le_antisymm (csInf_le' hthree')
    apply le_csInf hne
    intro k hk
    by_contra! hlt
    have hEq : k = 2 := by have := hmin k hk; omega
    exact Bootstrap.not_two G (fun ht => h (Or.inl ht)) (fun hs => h (Or.inr hs)) (hEq ▸ hk)

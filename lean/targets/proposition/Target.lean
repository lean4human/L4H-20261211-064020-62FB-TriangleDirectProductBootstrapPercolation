import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.Connected →
      let step : Finset (Fin n × Fin 3) → Finset (Fin n × Fin 3) := fun infected =>
        infected ∪ ((Finset.univ : Finset (Fin n × Fin 3)).filter fun v =>
          2 ≤ (infected.filter fun w => G.Adj v.1 w.1 ∧ v.2 ≠ w.2).card)
      let minimum := sInf {k : ℕ | ∃ initial : Finset (Fin n × Fin 3),
        initial.Nonempty ∧ initial.card = k ∧
          ∃ t : ℕ,
            Nat.rec (motive := fun _ => Finset (Fin n × Fin 3))
              initial (fun _ infected => step infected) t = Finset.univ}
      let hasTriangle :=
        ∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
      let hasFourCycle :=
        ∃ a b c d : Fin n,
          a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
      minimum = (if hasTriangle ∨ hasFourCycle then 2 else 3)

import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Lemmas.Soergel.TwoStrandTower
import Canon.Lemmas.Soergel.MellitHomology

/-!
# The powers of the crossing on two strands

The Rouquier complex of the braid word `σ_1^(m+1)` on two strands is homotopy equivalent to the
minimal complex `B → ⋯ → B → R`, whose triply graded homology is computed in
`Canon.Lemmas.Soergel.TwoStrandTower`.  This file transports the result to the Rouquier complex
and gives Mellit's triply graded homology of the odd powers, whose closures are the torus
knots `T(2, 2r + 1)`, in closed form.
-/

namespace Soergel

namespace TwoStrand

open BimoduleComplex

/-- The triply graded homology of the braid word `σ_1^(m+1)` on two strands is that of the
minimal complex `B → ⋯ → B → R`. -/
theorem nonempty_linearEquiv_HHH_rouquierHM_replicate (k : Type) [CommRing k] (m : ℕ)
    (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k 2 (List.replicate (m + 1) (0, true))) a j b ≃ₗ[k]
      HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m).total a j b) :=
  (rouquierHM_replicate_htpyEquiv k 2 0 m).homotopyEquivalent.nonempty_linearEquiv_HHH a j b

/-- Mellit's triply graded homology of the braid word `σ_1^(m+1)` on two strands is finitely
generated in every tridegree, over any commutative ring. -/
theorem finite_mellitHHH_rouquierHM_replicate (k : Type) [CommRing k] (m : ℕ) (a j b : ℤ) :
    Module.Finite k
      (mellitHHH (rouquierHM k 2 (List.replicate (m + 1) (0, true))) a j b) := by
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨e1⟩ := nonempty_linearEquiv_mellitHHH_zero_rouquierHM k 2
      (List.replicate (m + 1) ((0 : Fin (2 - 1)), true)) a b
    obtain ⟨e2⟩ := nonempty_linearEquiv_HHH_rouquierHM_replicate k m a 0 b
    have := finite_HHH_minimalTower k m a 0 b
    exact Module.Finite.equiv (e1.trans e2).symm
  · by_cases hj1 : j = 1
    · subst hj1
      obtain ⟨e1⟩ := nonempty_linearEquiv_mellitHHH_one_rouquierHM (k := k)
        (List.replicate (m + 1) ((0 : Fin (2 - 1)), true)) a b
      obtain ⟨e2⟩ := nonempty_linearEquiv_HHH_rouquierHM_replicate k m (a - 2) 2 b
      have := finite_HHH_minimalTower k m (a - 2) 2 b
      exact Module.Finite.equiv (e1.trans e2).symm
    · have : Subsingleton
          (mellitHHH (rouquierHM k 2 (List.replicate (m + 1) (0, true))) a j b) := by
        rcases lt_or_gt_of_ne hj0 with hj | hj
        · exact mellitHHH_subsingleton_of_neg _ a hj b
        · exact mellitHHH_subsingleton_of_gt _ a (by norm_num; omega) b
      infer_instance

/-- Mellit's triply graded homology of the braid word `σ_1^(2r+1)` on two strands, whose
closure is the torus knot `T(2, 2r + 1)`: its rank is one in the tridegrees
`Q^a A^j T^b` with `a`, `b` even, `-2r ≤ b ≤ 0` and either `j = 0`, `0 ≤ a + 2b`, or `j = 1`,
`b < 0`, `0 ≤ a + 2b + 4`, and zero elsewhere.  In the variables `q = Q²`, `a = A Q⁻²`,
`t = T² Q⁻²` this is the series `(1 + (q + a) (t⁻¹ + t⁻² q + ⋯ + t⁻ʳ qʳ⁻¹)) / (1 - q)`. -/
theorem finrank_mellitHHH_rouquierHM_replicate_odd (k : Type) [CommRing k] [Nontrivial k]
    (r : ℕ) (a j b : ℤ) :
    Module.finrank k
        (mellitHHH (rouquierHM k 2 (List.replicate (2 * r + 1) (0, true))) a j b) =
      if Even a ∧ Even b ∧ -(2 * (r : ℤ)) ≤ b ∧ b ≤ 0 ∧
          ((j = 0 ∧ 0 ≤ a + 2 * b) ∨ (j = 1 ∧ b < 0 ∧ 0 ≤ a + 2 * b + 4)) then 1
      else 0 := by
  have hodd : ∀ b : ℤ, Even b → b ≠ -((2 * r + 1 : ℕ) : ℤ) := by
    rintro b ⟨c, rfl⟩ h
    push_cast at h
    omega
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨e1⟩ := nonempty_linearEquiv_mellitHHH_zero_rouquierHM k 2
      (List.replicate (2 * r + 1) ((0 : Fin (2 - 1)), true)) a b
    obtain ⟨e2⟩ := nonempty_linearEquiv_HHH_rouquierHM_replicate k (2 * r) a 0 b
    rw [e1.finrank_eq, e2.finrank_eq, finrank_HHH_minimalTower, Crossing.finrank_HHH_positiveHM,
      Crossing.finrank_HHH_positiveHM, Crossing.finrank_HHH_negativeHM]
    have hodd' := hodd b
    push_cast at hodd' ⊢
    simp only [Int.even_iff, true_and, or_self, false_and, and_false, or_false, if_false,
      add_zero] at hodd' ⊢
    split_ifs <;> first | rfl | omega
  · by_cases hj1 : j = 1
    · subst hj1
      obtain ⟨e1⟩ := nonempty_linearEquiv_mellitHHH_one_rouquierHM (k := k)
        (List.replicate (2 * r + 1) ((0 : Fin (2 - 1)), true)) a b
      obtain ⟨e2⟩ := nonempty_linearEquiv_HHH_rouquierHM_replicate k (2 * r) (a - 2) 2 b
      rw [e1.finrank_eq, e2.finrank_eq, finrank_HHH_minimalTower,
        Crossing.finrank_HHH_positiveHM, Crossing.finrank_HHH_positiveHM,
        Crossing.finrank_HHH_negativeHM]
      have hodd' := hodd b
      push_cast at hodd' ⊢
      simp only [Int.even_iff, true_and, or_self, false_and, and_false, false_or, if_false,
        zero_add] at hodd' ⊢
      split_ifs <;> first | rfl | omega
    · have : Subsingleton
          (mellitHHH (rouquierHM k 2 (List.replicate (2 * r + 1) (0, true))) a j b) := by
        rcases lt_or_gt_of_ne hj0 with hj | hj
        · exact mellitHHH_subsingleton_of_neg _ a hj b
        · exact mellitHHH_subsingleton_of_gt _ a (by norm_num; omega) b
      rw [Module.finrank_zero_of_subsingleton, if_neg]
      rintro ⟨-, -, -, -, h | h⟩
      · exact hj0 h.1
      · exact hj1 h.1

end TwoStrand

end Soergel

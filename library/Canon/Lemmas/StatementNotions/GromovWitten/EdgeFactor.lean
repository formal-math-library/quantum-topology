/-
The factor of an edge in torus localisation from the weights on the cohomology of line bundles.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Canon.Lemmas.StatementNotions.GromovWitten.EdgeWeights

/-!
# The factor of an edge in torus localisation

The factor of an edge in a threefold is a ratio of products of weights.  These are the weights of the
torus on the cohomology of the tangent bundle, pulled back to the cover of the edge.

## Main results

* `FurtherNotions.EdgeWeights.lineBundleFactor_eq_det`: one line bundle.
* `FurtherNotions.EdgeWeights.edgeContribution_eq_det`: the edge.
-/

open Finset

namespace FurtherNotions.EdgeWeights

variable {K : Type*} [Field K]

/-- The factor of a line bundle in torus localisation is the Euler class of `H¹` over that of `H⁰`,
for the pull back along the cover of degree `d`. -/
theorem lineBundleFactor_eq_det (t a : K) (l : ℤ) {d : ℕ} (hd : d ≠ 0) :
    GromovWitten.lineBundleFactor t a l d =
      LinearMap.det (obstructionAction (t / d) a (l * d)) /
        LinearMap.det (globalAction (t / d) a (l * d)) := by
  rw [det_obstructionAction, det_globalAction, GromovWitten.lineBundleFactor]
  split_ifs with hl
  · lift l to ℕ using hl
    rw [← Nat.cast_mul, Ioo_eq_empty (by omega), prod_empty, one_div, prod_Icc_int]
    refine congrArg _ (prod_congr rfl fun j _ => ?_)
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = -m := ⟨l.natAbs, by omega⟩
    have h : 0 < m * d := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hd)
    rw [neg_mul, ← Nat.cast_mul, Icc_eq_empty (show ¬(0 : ℤ) ≤ -(m * d : ℕ) by omega), prod_empty,
      div_one, prod_Ioo_int, neg_neg, Int.toNat_natCast,
      show Icc 1 (m * d - 1) = Ico 1 (m * d) by ext; simp only [mem_Icc, mem_Ico]; omega]
    refine prod_congr rfl fun j _ => ?_
    push_cast
    ring

/-- The factor of an edge in torus localisation on a threefold is the Euler class of the moving part
of `H¹` over that of `H⁰`, for the pull back of the tangent bundle along the cover of degree `d`,
divided by the number of automorphisms of the cover. -/
theorem edgeContribution_eq_det [Algebra ℚ K] {t : K} (ht : t ≠ 0) (a₁ a₂ : K) (l₁ l₂ : ℤ) {d : ℕ}
    (hd : d ≠ 0) :
    GromovWitten.edgeContribution t a₁ a₂ l₁ l₂ d =
      LinearMap.det (obstructionAction (t / d) a₁ (l₁ * d)) *
        LinearMap.det (obstructionAction (t / d) a₂ (l₂ * d)) /
      (d * (movingDet (globalAction (t / d) t (2 * d)) *
        LinearMap.det (globalAction (t / d) a₁ (l₁ * d)) *
          LinearMap.det (globalAction (t / d) a₂ (l₂ * d)))) := by
  have := algebraRat.charZero K
  rw [GromovWitten.edgeContribution, lineBundleFactor_eq_det t a₁ l₁ hd,
    lineBundleFactor_eq_det t a₂ l₂ hd, movingDet_tangent ht hd]
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd
  obtain h | h := neg_one_pow_eq_or K d <;> rw [h] <;> field_simp

end FurtherNotions.EdgeWeights

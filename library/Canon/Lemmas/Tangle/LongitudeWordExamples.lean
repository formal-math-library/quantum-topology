/-
Two string links with known longitude words, and the Magnus coefficients of these words.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Tangle.TwoHelixWord

/-!
# Longitude words of the trivial string link and of the full twist

## Main results

* `TangleB.IsStringLink.of_verticalStrands`, `TangleB.IsStringLink.of_twoHelix`: the vertical
  strands and the full twist are string links.
* `TangleB.IsStringLink.isZeroFramedLongitudeWord_one_verticalStrands`: the trivial word is a
  longitude word of every vertical strand.
* `FreeGroup.wordCoeff_magnus_twistWord_*`: coefficients of length one and two of
  `x_j (x_0 x_1)⁻¹`, the longitude words of the full twist.
-/

open FreeAlgebra

noncomputable section

namespace FreeGroup

variable {X : Type*}

/-- The empty word has coefficient one in the expansion of the inverse of a generator. -/
theorem wordCoeff_magnus_of_inv_nil (x : X) :
    wordCoeff ℤ [] (magnus ℤ X (of x)⁻¹ : GradedCompletion (gradedPart ℤ X)) = 1 := by
  rw [wordCoeff, List.length_nil, component_magnus_of_inv, pow_zero]
  exact repr_one_nil ℤ

/-- The word `X_x` has coefficient `-1` in the expansion of `x⁻¹`. -/
theorem wordCoeff_magnus_of_inv_self (x : X) :
    wordCoeff ℤ [x] (magnus ℤ X (of x)⁻¹ : GradedCompletion (gradedPart ℤ X)) = -1 := by
  rw [wordCoeff, List.length_singleton, component_magnus_of_inv, pow_one, map_neg,
    Finsupp.neg_apply, ← mul_one (ι ℤ x), repr_ι_mul_cons]
  exact congrArg Neg.neg (repr_one_nil ℤ)

/-- The word `X_x X_x` has coefficient `1` in the expansion of `x⁻¹`. -/
theorem wordCoeff_magnus_of_inv_self_self (x : X) :
    wordCoeff ℤ [x, x] (magnus ℤ X (of x)⁻¹ : GradedCompletion (gradedPart ℤ X)) = 1 := by
  rw [wordCoeff]
  change (basisFreeMonoid ℤ X).repr (GradedCompletion.component _ 2 _) _ = 1
  rw [component_magnus_of_inv, neg_sq, pow_two, repr_ι_mul_cons, ← mul_one (ι ℤ x),
    repr_ι_mul_cons]
  exact repr_one_nil ℤ

/-- A word with a letter other than `X_x` has coefficient zero in the expansion of `x⁻¹`, if
that letter comes first. -/
theorem wordCoeff_magnus_of_inv_of_ne {x y : X} (h : y ≠ x) (v : List X) :
    wordCoeff ℤ (y :: v) (magnus ℤ X (of x)⁻¹ : GradedCompletion (gradedPart ℤ X)) = 0 := by
  rw [wordCoeff, List.length_cons, component_magnus_of_inv, pow_succ', neg_mul, map_neg,
    Finsupp.neg_apply,
    repr_ι_mul_of_ne ℤ x (y :: v) (fun u hu => h (List.cons.inj hu).1), neg_zero]

/-- The Magnus expansion of `x_0 (x_0 x_1)⁻¹` has coefficient `-1` at `X_1`. -/
theorem wordCoeff_magnus_twistWord_one :
    wordCoeff ℤ [(1 : Fin 2)] (magnus ℤ (Fin 2) (of 0 * (of 0 * of 1)⁻¹) :
      GradedCompletion (gradedPart ℤ (Fin 2))) = -1 := by
  have e : (of 0 * (of 0 * of 1)⁻¹ : FreeGroup (Fin 2)) =
      of 0 ^ (1 : ℤ) * (of 1 ^ (-1 : ℤ) * (of 0)⁻¹) := by simp
  rw [e, _root_.map_mul, Units.val_mul, wordCoeff_magnus_zpow_mul_of_ne _ _ (by simp),
    _root_.map_mul, Units.val_mul, wordCoeff_magnus_zpow_mul_cons _ _ (by simp),
    wordCoeff_magnus_of_inv_of_ne (by decide), wordCoeff_magnus_of_inv_nil]
  simp

/-- The Magnus expansion of `x_0 (x_0 x_1)⁻¹` has coefficient `-1` at `X_0 X_1`. -/
theorem wordCoeff_magnus_twistWord_zero_one :
    wordCoeff ℤ [(0 : Fin 2), 1] (magnus ℤ (Fin 2) (of 0 * (of 0 * of 1)⁻¹) :
      GradedCompletion (gradedPart ℤ (Fin 2))) = -1 := by
  have e : (of 0 * (of 0 * of 1)⁻¹ : FreeGroup (Fin 2)) =
      of 0 ^ (1 : ℤ) * (of 1 ^ (-1 : ℤ) * (of 0)⁻¹) := by simp
  rw [e, _root_.map_mul, Units.val_mul, wordCoeff_magnus_zpow_mul_cons _ _ (by simp),
    _root_.map_mul, Units.val_mul, wordCoeff_magnus_zpow_mul_of_ne _ _ (by simp),
    wordCoeff_magnus_zpow_mul_cons _ _ (by simp)]
  have h0 : wordCoeff ℤ [(0 : Fin 2), 1]
      (magnus ℤ (Fin 2) (of 0)⁻¹ : GradedCompletion (gradedPart ℤ (Fin 2))) = 0 := by
    rw [wordCoeff]
    change (basisFreeMonoid ℤ (Fin 2)).repr (GradedCompletion.component _ 2 _) _ = 0
    rw [component_magnus_of_inv, neg_sq, pow_two, repr_ι_mul_cons, ← mul_one (ι ℤ (0 : Fin 2)),
      repr_ι_mul_of_ne ℤ 0 [1] (by simp)]
  rw [h0, wordCoeff_magnus_of_inv_of_ne (by decide : (1 : Fin 2) ≠ 0),
    wordCoeff_magnus_of_inv_nil]
  simp

/-- The Magnus expansion of `x_0 (x_0 x_1)⁻¹` has coefficient `1` at `X_1 X_0`. -/
theorem wordCoeff_magnus_twistWord_one_zero :
    wordCoeff ℤ [(1 : Fin 2), 0] (magnus ℤ (Fin 2) (of 0 * (of 0 * of 1)⁻¹) :
      GradedCompletion (gradedPart ℤ (Fin 2))) = 1 := by
  have e : (of 0 * (of 0 * of 1)⁻¹ : FreeGroup (Fin 2)) =
      of 0 ^ (1 : ℤ) * (of 1 ^ (-1 : ℤ) * (of 0)⁻¹) := by simp
  rw [e, _root_.map_mul, Units.val_mul, wordCoeff_magnus_zpow_mul_of_ne _ _ (by simp),
    _root_.map_mul, Units.val_mul, wordCoeff_magnus_zpow_mul_cons _ _ (by simp),
    wordCoeff_magnus_of_inv_of_ne (by decide), wordCoeff_magnus_of_inv_self]
  simp

/-- The word `x_1 (x_0 x_1)⁻¹` is `x_0⁻¹`. -/
theorem twistWord_one_eq :
    (of 1 * (of 0 * of 1)⁻¹ : FreeGroup (Fin 2)) = (of 0)⁻¹ := by simp

end FreeGroup

namespace TangleB

namespace IsStringLink

/-- The vertical strands over distinct points of the open unit interval are a string link. -/
theorem of_verticalStrands {n : ℕ} {h : ℝ} {hh : 0 < h} {p : Fin n → ℝ}
    {hp : Function.Injective p} {hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1} :
    (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p :=
  ⟨rfl, fun i => ⟨by simp [verticalStrands_arc], by simp [verticalStrands_arc]⟩⟩

/-- The full twist is a string link over the points `1/4` and `3/4`. -/
theorem of_twoHelix {h : ℝ} {hh : 0 < h} :
    (twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4] := by
  refine ⟨rfl, fun i => ⟨?_, ?_⟩⟩
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num

/-- The trivial word is a word for the longitude of every vertical strand, modulo every term of
the lower central series. -/
theorem isZeroFramedLongitudeWord_one_verticalStrands {n : ℕ} {h : ℝ} {hh : 0 < h}
    {p : Fin n → ℝ} {hp : Function.Injective p} {hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1}
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (k : ℕ) (j : Fin n) :
    hL.IsZeroFramedLongitudeWord k j 1 := by
  refine ⟨_root_.map_one _, 1, _, isParallel_verticalStrands h hh p hp hpw j one_pos le_rfl, ?_⟩
  rw [_root_.map_one, inv_one, one_mul, hL.fromPath_longitudeLoop_eq_one _
    (fun _ => neg_neg_of_pos one_pos)
    fun _ hq => (verticalStrands_carrier_snd h hh p hp hpw hq).ge, MulOpposite.op_one]
  exact Subgroup.one_mem _

end IsStringLink

end TangleB

end

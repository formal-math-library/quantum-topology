/-
The second handlebody of a splitting with standard slopes, in the frame over all characters.
-/
import Canon.Lemmas.Walker.Frames.Handlebody
import Canon.Lemmas.Walker.Turning.Formula
import Canon.Lemmas.Walker.Turning.Lines
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The normal vectors of a standard handlebody

In the standard handlebody of the slopes `s i = (pᵢ, qᵢ)` the generators `a i` and `b i` of the
surface become the powers `x i ^ pᵢ` and `x i ^ (-qᵢ)` of free generators. We compute the argument
of its normal vectors in the frame over all characters, when all slopes are `(1, 0)`, `(0, 1)` or
`(1, 1)`. This gives its contribution to the correction term by
`ComparisonTheorems.Walker.IsCorrectionTerm.two_mul_eq`: only the handles of slope `(1, 0)` contribute.

## Main results

* `ComparisonTheorems.Walker.hasMatrix_side`: the matrix of the normal vectors.
* `ComparisonTheorems.Walker.exists_isArgument_side`: the argument of its determinant.
-/

open Complex Set Matrix SU2Rep
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- The argument, in turns, of the line of the normal vectors of the standard handlebody of slope
`s`, one of `(1, 0)`, `(0, 1)`, `(1, 1)`, at the logarithm `u`. -/
def sideArgument (s : ℤ × ℤ) (u : ℝ) : ℝ :=
  if s = (1, 0) then (2 * u - round (2 * u)) ^ 2 - (2 * u) ^ 2 + 1 / 2
    else if s = (0, 1) then 0 else 1 / 4

/-- The square of the distance to the nearest integer is continuous. -/
lemma continuous_sub_round_sq : Continuous fun u : ℝ => (u - round u) ^ 2 := by
  have h (u : ℝ) : (u - round u) ^ 2 = ‖(u : UnitAddCircle)‖ ^ 2 := by
    rw [UnitAddCircle.norm_eq, sq_abs]
  simp only [h]
  exact ((AddCircle.continuous_mk' 1).norm).pow 2

/-- The entry of the matrix of a standard handlebody for one handle. -/
lemma handleForm_side {s : ℤ × ℤ} (hs : s = (1, 0) ∨ s = (0, 1) ∨ s = (1, 1)) {u x y : ℝ}
    (hx : x = s.1 * u) (hy : y = -(s.2 * u)) :
    handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) (angleVector x y s.1 (-s.2))
        (frameVector 1 x y) ≠ 0 ∧
      handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) (angleVector x y s.1 (-s.2))
          (frameVector (-1) x y) = exp (2 * π * sideArgument s u * I) *
        handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) (angleVector x y s.1 (-s.2))
          (frameVector 1 x y) := by
  have h1 : (s.1 : ℝ) * Real.sin (2 * π * y) = -s.2 * Real.sin (2 * π * x) := by
    rcases hs with rfl | rfl | rfl <;> simp [hx, hy]
  have h2 : (s.1 : ℝ) ≠ 0 ∨ (-s.2 : ℝ) ≠ 0 := by
    rcases hs with rfl | rfl | rfl <;> simp
  refine (handleForm_angleVector h1 h2).imp_right fun h => h.trans (congrArg (· * _) ?_)
  rcases hs with rfl | rfl | rfl
  · have h3 : y = 0 := by simp [hy]
    have h4 : x = u := by simp [hx]
    have h5 : (-1 : ℂ) ^ round (2 * u) ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp only [h3, h4, sideArgument, if_true, add_zero, Int.cast_one, Int.cast_zero, neg_zero,
      ofReal_zero, ofReal_one, zero_mul, sub_zero, mul_one, div_self h5]
    rw [← neg_one_mul, ← exp_pi_mul_I, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-round (2 * u) ^ 2, ?_⟩
    push_cast
    ring
  · have h3 : x = 0 := by simp [hx]
    simp [h3, sideArgument]
  · have h3 : y = -x := by simp [hx, hy]
    have h4 : exp (2 * π * (1 / 4) * I) = I :=
      (congrArg exp (by ring)).trans exp_pi_div_two_mul_I
    have h5 : (1 + I : ℂ) ≠ 0 := fun h6 => by simpa using congrArg re h6
    have h6 : -((1 + -I) / (1 + I)) = I := by
      rw [← neg_div, div_eq_iff h5]
      linear_combination -I_sq
    simpa [h3, sideArgument, h6] using h4.symm

section Side

variable {g : ℕ} {F Γ G : Type*} [Group F] [Group Γ] [Group G]

variable {a b : Fin g → F} {p : F →* Γ} {j : Γ →* G}
  {x : FreeGroupBasis (Fin g) G} {s : Fin g → ℤ × ℤ}
  (hs : ∀ i, s i = (1, 0) ∨ s i = (0, 1) ∨ s i = (1, 1))
  (ha : ∀ i, j (p (a i)) = x i ^ (s i).1) (hb : ∀ i, j (p (b i)) = x i ^ (-(s i).2))
include hs ha hb

/-- The values at the handles of a crossed homomorphism that extends to the handlebody. -/
lemma handleValue_side {w : Additive G →+ ℝ} {z : G → ℂ} (hz : IsCrossed (character w) z)
    (i : Fin g) :
    handleValue a b ((character w).comp (j.comp p)) (z ∘ j.comp p) i =
      (z (x i) * exp (-(2 * π * w (.ofMul (x i)) * I))) •
        angleVector (w (.ofMul (j (p (a i))))) (w (.ofMul (j (p (b i))))) (s i).1 (-(s i).2) := by
  have h1 : z (j (p (commutatorProd a b i))) = 0 := by
    rw [map_commutatorProd, map_commutatorProd, commutatorProd_eq_one_of_commute, hz.apply_one]
    intro k
    rw [ha, hb]
    exact zpow_mul_comm _ _ _
  have h2 : z (x i)⁻¹ = -(exp (-(2 * π * w (.ofMul (x i)) * I))) ^ 2 * z (x i) := by
    have h3 := hz (x i) (x i)⁻¹
    have h4 := squareCharacter_character w (x i)
    have h5 := exp_ne_zero (2 * π * w (.ofMul (x i)) * I)
    have h6 : exp (4 * π * w (.ofMul (x i)) * I) = exp (2 * π * w (.ofMul (x i)) * I) ^ 2 := by
      rw [← exp_nat_mul]
      ring_nf
    rw [squareCharacter_apply, h6] at h4
    rw [mul_inv_cancel, hz.apply_one, h4] at h3
    rw [Complex.exp_neg]
    field_simp
    linear_combination -h3
  have h7 := exp_ne_zero (2 * π * w (.ofMul (x i)) * I)
  rw [handleValue]
  simp only [Function.comp_apply, MonoidHom.comp_apply, h1, ha, hb, zero_div, zero_mul, sub_zero]
  rcases hs i with h | h | h <;> rw [h]
  · simp [angleVector, hz.apply_one, Complex.exp_neg, h7]
  · simp [angleVector, hz.apply_one, h2, Complex.exp_neg]
    ring
  · simp [angleVector, h2, Complex.exp_neg, h7]
    ring

/-- The normal vectors of the standard handlebody are the graph of a diagonal matrix in the frame
over all characters. -/
theorem hasMatrix_side (hp : Function.Surjective p) (hj : Function.Surjective j)
    (w : Additive G →+ ℝ) :
    HasMatrix a b (w.comp (j.comp p).toAdditive)
      (diagonal fun i => exp (2 * π * sideArgument (s i) (w (.ofMul (x i))) * I))
      (normalVectors (movedRestrictions p j id)
        (character (w.comp (j.comp p).toAdditive))) := by
  have h1 (i : Fin g) := handleForm_side (hs i) (u := w (.ofMul (x i)))
    (x := w (.ofMul (j (p (a i))))) (y := w (.ofMul (j (p (b i)))))
    (by rw [ha, ofMul_zpow, map_zsmul, zsmul_eq_mul])
    (by rw [hb, ofMul_zpow, map_zsmul, zsmul_eq_mul, Int.cast_neg, neg_mul])
  have h2 (r : ℤ) {z : G → ℂ} (hz : IsCrossed (character w) z) (i : Fin g) :
      coordinate a b (w.comp (j.comp p).toAdditive) r (z ∘ j.comp p) i =
        z (x i) * exp (-(2 * π * w (.ofMul (x i)) * I)) *
          handleForm (exp (4 * π * w (.ofMul (j (p (a i)))) * I))
            (exp (4 * π * w (.ofMul (j (p (b i)))) * I))
            (angleVector (w (.ofMul (j (p (a i))))) (w (.ofMul (j (p (b i))))) (s i).1 (-(s i).2))
            (frameVector r (w (.ofMul (j (p (a i))))) (w (.ofMul (j (p (b i)))))) := by
    have h3 (c : ℂ) (u u' : ℂ × ℂ) (α β : ℂ) :
        handleForm α β (c • u) u' = c * handleForm α β u u' := by
      simpa using handleForm_smul_smul α β c 1 u u'
    rw [← h3, ← handleValue_side hs ha hb hz]
    simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk, squareCharacter_character]
    rfl
  rw [show character (w.comp (j.comp p).toAdditive) = (character w).comp (j.comp p) from rfl,
    normalVectors_movedRestrictions_id hp hj x]
  constructor
  · refine eq_univ_of_forall fun y => ?_
    refine ⟨_, ⟨crossedHom x (character w) fun i => y i / (exp (-(2 * π * w (.ofMul (x i)) * I)) *
      handleForm (exp (4 * π * w (.ofMul (j (p (a i)))) * I))
        (exp (4 * π * w (.ofMul (j (p (b i)))) * I))
        (angleVector (w (.ofMul (j (p (a i))))) (w (.ofMul (j (p (b i))))) (s i).1 (-(s i).2))
        (frameVector 1 (w (.ofMul (j (p (a i))))) (w (.ofMul (j (p (b i))))))),
      isCrossed_crossedHom x _ _, rfl⟩, funext fun i => ?_⟩
    rw [h2 1 (isCrossed_crossedHom x _ _), crossedHom_basis, mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (exp_ne_zero _) (h1 i).1)
  · rintro _ ⟨z, hz, rfl⟩
    funext i
    rw [mulVec_diagonal, h2 1 hz, h2 (-1) hz, (h1 i).2]
    ring

/-- **The contribution of a standard handlebody.**  The argument of its normal vectors is, up to a
constant and the quadratic form of the logarithm, the sum of the squares of the distances to the
nearest integers over the handles of slope `(1, 0)`. -/
theorem exists_isArgument_side (hp : Function.Surjective p) (hj : Function.Surjective j)
    {S : Type*} [TopologicalSpace S] {w : S → Additive G →+ ℝ}
    (hw : ∀ i, Continuous fun t => w t (.ofMul (x i))) :
    ∃ C : ℝ, IsArgument a b (fun t => (w t).comp (j.comp p).toAdditive)
      (fun t => normalVectors (movedRestrictions p j id)
        (character ((w t).comp (j.comp p).toAdditive)))
      fun t => C + ∑ i with s i = (1, 0),
          (2 * w t (.ofMul (x i)) - round (2 * w t (.ofMul (x i)))) ^ 2 -
        logarithmForm a b ((w t).comp (j.comp p).toAdditive) := by
  have h1 (i : Fin g) : ∃ C, ∀ t, sideArgument (s i) (w t (.ofMul (x i))) = C +
      (if s i = (1, 0) then (2 * w t (.ofMul (x i)) - round (2 * w t (.ofMul (x i)))) ^ 2 else 0) -
        4 * w t (.ofMul (j (p (a i)))) *
          (w t (.ofMul (j (p (a i)))) + w t (.ofMul (j (p (b i))))) := by
    simp only [ha, hb, ofMul_zpow, map_zsmul]
    rcases hs i with h | h | h <;> simp only [h, sideArgument]
    · exact ⟨1 / 2, fun t => by simp; ring⟩
    · exact ⟨0, fun t => by simp⟩
    · exact ⟨1 / 4, fun t => by simp⟩
  choose C hC using h1
  refine ⟨∑ i, C i, ?_, fun t => ⟨_, hasMatrix_side hs ha hb hp hj (w t), ?_⟩⟩
  · have h2 (i : Fin g) : Continuous fun t => w t (.ofMul (j (p (a i)))) := by
      simp only [ha, ofMul_zpow, map_zsmul, zsmul_eq_mul]
      exact continuous_const.mul (hw i)
    have h3 (i : Fin g) : Continuous fun t => w t (.ofMul (j (p (b i)))) := by
      simp only [hb, ofMul_zpow, map_zsmul, zsmul_eq_mul]
      exact continuous_const.mul (hw i)
    refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).sub ?_
    · exact continuous_sub_round_sq.comp (continuous_const.mul (hw i))
    · exact continuous_finsetSum _ fun i _ => (continuous_const.mul (h2 i)).mul ((h2 i).add (h3 i))
  · simp only [det_diagonal, ← exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← ofReal_sum, hC,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_filter]
    rfl

end Side

end ComparisonTheorems.Walker

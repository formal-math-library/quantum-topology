/-
The space halfway between two Banach spaces.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The space halfway between two Banach spaces

Let `ι : E → F` be a bounded operator, for instance the inclusion of one Sobolev space in another.
The real interpolation space halfway between `E` and `F` is the completion of `E` for the norm with
the square `∫ (K(t, x) / t)² dt` over `t > 0`, where `K(t, x)` is the least value of
`‖ι y‖ + t ‖x - y‖`.

## Main definitions

* `RefinedNotions.Halfway ι`: the interpolation space.
* `RefinedNotions.Halfway.map`: the operator between two of them.

## Main results

* `RefinedNotions.Halfway.map_bijective`: invertible operators.
* `RefinedNotions.Halfway.apply_eq_zero`: the kernel of `E → Halfway ι`.
-/

open MeasureTheory Set UniformSpace
open scoped NNReal

noncomputable section

namespace RefinedNotions

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] (ι : E →L[ℝ] F) {ι' : E' →L[ℝ] F'}

/-- The least value of `‖ι y‖ + t ‖x - y‖`. -/
def splitNorm (t : ℝ≥0) : Seminorm ℝ E :=
  (normSeminorm ℝ F).comp ι.toLinearMap ⊓ t • normSeminorm ℝ E

/-- The values of the terms are bounds. -/
theorem splitNorm_le (t : ℝ≥0) (x y : E) : splitNorm ι t x ≤ ‖ι y‖ + t * ‖x - y‖ :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩ y

/-- A common bound for the terms. -/
theorem le_mul_splitNorm {t : ℝ≥0} {x : E} {a C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, a ≤ C * (‖ι y‖ + t * ‖x - y‖)) : a ≤ C * splitNorm ι t x := by
  rw [splitNorm, Seminorm.inf_apply, Real.mul_iInf_of_nonneg hC]
  exact le_ciInf h

/-- The function whose norm in `L²` is the norm halfway between `E` and `F`. -/
def splitQuotient (x : E) (t : ℝ) : ℝ := t⁻¹ * splitNorm ι t.toNNReal x

theorem memLp_splitQuotient (x : E) : MemLp (splitQuotient ι x) 2 (volume.restrict (Ioi 0)) := by
  have hm : Measurable (splitQuotient ι x) := measurable_inv.mul (Monotone.measurable fun s t h =>
    (inf_le_inf_left _ (IsOrderedSMul.smul_le_smul (Real.toNNReal_mono h) le_rfl) :
      splitNorm ι s.toNNReal ≤ splitNorm ι t.toNNReal) x)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (‖x‖ ^ 2 + ‖ι x‖ ^ 2)).restrict
      (hm.pow_const 2).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t (ht : 0 < t) => ?_))
  have h0 : 0 ≤ splitNorm ι t.toNNReal x := apply_nonneg _ _
  have h1 := splitNorm_le ι t.toNNReal x x
  have h2 := splitNorm_le ι t.toNNReal x 0
  simp only [Real.coe_toNNReal t ht.le, sub_self, norm_zero, mul_zero, add_zero, map_zero, sub_zero,
    zero_add] at h1 h2
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    splitQuotient]
  have h3 : (t⁻¹ * splitNorm ι t.toNNReal x) ^ 2 ≤ ‖x‖ ^ 2 := by
    gcongr
    rwa [inv_mul_le_iff₀ ht]
  calc (t⁻¹ * splitNorm ι t.toNNReal x) ^ 2 * (1 + t ^ 2)
      = (t⁻¹ * splitNorm ι t.toNNReal x) ^ 2 + splitNorm ι t.toNNReal x ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- The norm halfway between `E` and `F`. -/
def halfwayNorm (x : E) : ℝ := (eLpNorm (splitQuotient ι x) 2 (volume.restrict (Ioi 0))).toReal

theorem halfwayNorm_add_le (x y : E) :
    halfwayNorm ι (x + y) ≤ halfwayNorm ι x + halfwayNorm ι y := by
  have hx := memLp_splitQuotient ι x
  have hy := memLp_splitQuotient ι y
  have h : eLpNorm (splitQuotient ι (x + y)) 2 (volume.restrict (Ioi 0)) ≤
      eLpNorm (splitQuotient ι x + splitQuotient ι y) 2 (volume.restrict (Ioi 0)) :=
    eLpNorm_mono fun t => by
      simp only [splitQuotient, Pi.add_apply, ← mul_add, norm_mul]
      gcongr
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (by positivity)]
      exact map_add_le_add _ x y
  rw [halfwayNorm, halfwayNorm, halfwayNorm, ← ENNReal.toReal_add hx.2.ne hy.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx.2.ne, hy.2.ne⟩)
    (h.trans (eLpNorm_add_le hx.1 hy.1 one_le_two))

theorem halfwayNorm_smul (r : ℝ) (x : E) : halfwayNorm ι (r • x) = ‖r‖ * halfwayNorm ι x := by
  have h : splitQuotient ι (r • x) = ‖r‖ • splitQuotient ι x := funext fun t => by
    simp only [splitQuotient, map_smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [halfwayNorm, h, eLpNorm_const_smul, ENNReal.toReal_mul]
  simp [halfwayNorm]

variable {ι} {A : E →L[ℝ] E'} {B : F →L[ℝ] F'} (h : ∀ x, ι' (A x) = B (ι x))

include h in
/-- Pairs of operators are bounded halfway. -/
theorem halfwayNorm_apply_le (x : E) :
    halfwayNorm ι' (A x) ≤ max ‖A‖ ‖B‖ * halfwayNorm ι x := by
  have hC : 0 ≤ max ‖A‖ ‖B‖ := le_max_of_le_left (norm_nonneg _)
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict (Ioi 0))
    (f := splitQuotient ι' (A x)) (g := splitQuotient ι x) (c := max ‖A‖ ‖B‖)
    (.of_forall fun t => by
      rw [splitQuotient, splitQuotient, norm_mul, norm_mul, mul_left_comm]
      gcongr
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (apply_nonneg _ _)]
      refine le_mul_splitNorm ι hC fun y => (splitNorm_le ι' _ _ (A y)).trans ?_
      rw [h, ← map_sub, mul_add, mul_left_comm]
      gcongr
      · exact (B.le_opNorm _).trans (by gcongr; exact le_max_right _ _)
      · exact (A.le_opNorm _).trans (by gcongr; exact le_max_left _ _)) 2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_splitQuotient ι x).2.ne) h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, halfwayNorm]

/-- Points of norm zero. -/
theorem apply_eq_zero_of_halfwayNorm {x : E} (hx : halfwayNorm ι x = 0) : ι x = 0 := by
  have h1 := memLp_splitQuotient ι x
  rw [halfwayNorm, ENNReal.toReal_eq_zero_iff, or_iff_left h1.2.ne,
    eLpNorm_eq_zero_iff h1.1 two_ne_zero] at hx
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨t, (ht : 0 < t), h2⟩ := ((ae_restrict_mem measurableSet_Ioi).and hx).exists
  have h3 : splitNorm ι t.toNNReal x = 0 := (mul_eq_zero.1 h2).resolve_left (inv_ne_zero ht.ne')
  have h4 := le_mul_splitNorm ι (t := t.toNNReal) (x := x) (a := ‖ι x‖) (C := 1 + t⁻¹ * ‖ι‖)
    (by positivity) fun y => by
      have h5 := norm_add_le (ι y) (ι (x - y))
      rw [← map_add, add_sub_cancel] at h5
      have h6 : (1 + t⁻¹ * ‖ι‖) * (‖ι y‖ + t * ‖x - y‖) =
          ‖ι y‖ + ‖ι‖ * ‖x - y‖ + (t * ‖x - y‖ + t⁻¹ * ‖ι‖ * ‖ι y‖) := by field_simp; ring
      rw [Real.coe_toNNReal t ht.le, h6]
      have h7 := ι.le_opNorm (x - y)
      have h8 : 0 ≤ t * ‖x - y‖ + t⁻¹ * ‖ι‖ * ‖ι y‖ := by positivity
      linarith
  rw [h3, mul_zero] at h4
  exact norm_le_zero_iff.1 h4

variable (ι) in
/-- The space `E` with the norm halfway between `E` and `F`. -/
def HalfwayNormed (_ι : E →L[ℝ] F) : Type _ := E

instance : AddCommGroup (HalfwayNormed ι) := inferInstanceAs (AddCommGroup E)

instance : Module ℝ (HalfwayNormed ι) := inferInstanceAs (Module ℝ E)

instance : Norm (HalfwayNormed ι) := ⟨fun x : E => halfwayNorm ι x⟩

theorem HalfwayNormed.core : SeminormedSpace.Core ℝ (HalfwayNormed ι) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul := halfwayNorm_smul ι
  norm_triangle := halfwayNorm_add_le ι

instance : SeminormedAddCommGroup (HalfwayNormed ι) := .ofCore HalfwayNormed.core

instance : NormedSpace ℝ (HalfwayNormed ι) where
  norm_smul_le r v := (halfwayNorm_smul ι r v).le

variable (ι) in
/-- The points of `E` with the norm halfway between `E` and `F`. -/
def HalfwayNormed.equiv : E ≃ₗ[ℝ] HalfwayNormed ι := LinearEquiv.refl ℝ E

variable (ι) in
/-- The real interpolation space halfway between `E` and `F`. -/
abbrev Halfway : Type _ := Completion (HalfwayNormed ι)

namespace Halfway

variable (ι) in
/-- The point of the interpolation space given by a point of `E`. -/
def mk : E →ₗ[ℝ] Halfway ι :=
  (Completion.toComplL : HalfwayNormed ι →L[ℝ] Halfway ι).toLinearMap ∘ₗ
    (HalfwayNormed.equiv ι).toLinearMap

/-- The points which are zero in the interpolation space are zero in `F`. -/
theorem apply_eq_zero {x : E} (hx : mk ι x = 0) : ι x = 0 :=
  apply_eq_zero_of_halfwayNorm ((Completion.norm_coe (HalfwayNormed.equiv ι x)).symm.trans
    (norm_eq_zero.2 hx))

/-- The operator between interpolation spaces given by two operators which agree. -/
def map : Halfway ι →L[ℝ] Halfway ι' :=
  (((HalfwayNormed.equiv ι').toLinearMap ∘ₗ A.toLinearMap ∘ₗ
    (HalfwayNormed.equiv ι).symm.toLinearMap).mkContinuous (max ‖A‖ ‖B‖)
      fun x => halfwayNorm_apply_le h ((HalfwayNormed.equiv ι).symm x)).completion

/-- The operator on the points of `E`. -/
theorem map_mk (x : E) : map h (mk ι x) = mk ι' (A x) :=
  ContinuousLinearMap.completion_apply_coe _ _

/-- **Invertible operators**: if both operators are invertible, so is the one halfway. -/
theorem map_bijective [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
    (hA : Function.Bijective A) (hB : Function.Bijective B) : Function.Bijective (map h) := by
  obtain ⟨A, rfl⟩ : ∃ A' : E ≃L[ℝ] E', A = A' := ⟨.ofBijective A (LinearMap.ker_eq_bot.2 hA.1)
    (LinearMap.range_eq_top.2 hA.2), rfl⟩
  obtain ⟨B, rfl⟩ : ∃ B' : F ≃L[ℝ] F', B = B' := ⟨.ofBijective B (LinearMap.ker_eq_bot.2 hB.1)
    (LinearMap.range_eq_top.2 hB.2), rfl⟩
  have h' (x : E') : ι ((A.symm : E' →L[ℝ] E) x) = (B.symm : F' →L[ℝ] F) (ι' x) :=
    (B.symm_apply_eq.2 ((h (A.symm x)).symm.trans (by simp)).symm).symm
  refine Function.bijective_iff_has_inverse.2 ⟨map h', fun x => ?_, fun x => ?_⟩
  · refine Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id) fun x => ?_
    exact (congrArg _ (map_mk h x)).trans ((map_mk h' _).trans (congrArg _ (A.symm_apply_apply x)))
  · refine Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id) fun x => ?_
    exact (congrArg _ (map_mk h' x)).trans ((map_mk h _).trans (congrArg _ (A.apply_symm_apply x)))

end Halfway

end RefinedNotions

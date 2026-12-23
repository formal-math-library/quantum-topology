/-
Functions of two points of the unit interval, and the zero-sphere.
-/
import Canon.Lemmas.Manifold.IntervalForms
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.Manifold.LocalCohomology.Duality
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Pairs of points of the segment

The function `H (x - y) + a x + b y + c` of two points of `[0, 1]` is smooth off the diagonal, with
differential `a dx + b dy` there.  The integral over the zero-sphere is the difference of the
values at `1` and `-1`.

## Main results

* `Manifold.IntervalForms.contDiffOn_formInChart_pairFun`
* `Manifold.IntervalForms.extDeriv_pairFun_stepAffine`
* `Manifold.IntervalForms.integral_sphereZero`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.IntervalForms

/-- A function of two points of the segment as a form of degree zero. -/
def pairFun (f : unitInterval × unitInterval → ℝ) :
    (x : unitInterval × unitInterval) →
      TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x [⋀^Fin 0]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x)
    (Fin 0) (f x)

/-- The value of a function of two points as a form. -/
@[simp]
theorem pairFun_apply (f : unitInterval × unitInterval → ℝ) (x : unitInterval × unitInterval)
    (v : Fin 0 → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x) : pairFun f x v = f x := rfl

/-- The step at the diagonal plus an affine function. -/
def stepAffine (a b c : ℝ) (x : unitInterval × unitInterval) : ℝ :=
  (if (x.2 : ℝ) < x.1 then 1 else 0) + (a * x.1 + b * x.2 + c)

/-- A function smooth off the diagonal gives a form smooth off the diagonal in every chart. -/
theorem contDiffOn_formInChart_pairFun {f : unitInterval × unitInterval → ℝ}
    (hf : ∀ x : unitInterval × unitInterval, x.1 ≠ x.2 →
      ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f x) (x₀ : unitInterval × unitInterval) :
    ContDiffOn ℝ ∞ (formInChartB ((𝓡∂ 1).prod (𝓡∂ 1)) x₀ (pairFun f))
      ((extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) x₀).target ∩
        (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) x₀).symm ⁻¹' {x | x.1 ≠ x.2}) := by
  rw [show formInChartB ((𝓡∂ 1).prod (𝓡∂ 1)) x₀ (pairFun f) = _ from
    formInChart_constOfIsEmpty x₀ f]
  refine (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ (Fin 0)).contDiff.comp_contDiffOn ?_
  refine contMDiffOn_iff_contDiffOn.1 ?_
  have hon : ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f {x | x.1 ≠ x.2} :=
    fun x hx => (hf x hx).contMDiffWithinAt
  exact hon.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun z hz => hz.2

/-- Near a pair of distinct points the step function is affine. -/
theorem stepAffine_eventuallyEq (a b c : ℝ) {x : unitInterval × unitInterval} (hx : x.1 ≠ x.2) :
    stepAffine a b c =ᶠ[𝓝 x] fun y =>
      (if (x.2 : ℝ) < x.1 then 1 else 0) + (a * (y.1 : ℝ) + b * (y.2 : ℝ) + c) := by
  have hne : (x.1 : ℝ) ≠ x.2 := fun h => hx (Subtype.ext h)
  have h1 : Continuous fun y : unitInterval × unitInterval => (y.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun y : unitInterval × unitInterval => (y.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [(isOpen_lt h1 h2).mem_nhds h] with y hy
    rw [stepAffine, if_neg (not_lt.2 hy.le), if_neg (not_lt.2 h.le)]
  · filter_upwards [(isOpen_lt h2 h1).mem_nhds h] with y hy
    rw [stepAffine, if_pos hy, if_pos h]

/-- The step plus an affine function is smooth at pairs of distinct points. -/
theorem contMDiffAt_stepAffine (a b c : ℝ) {x : unitInterval × unitInterval} (hx : x.1 ≠ x.2) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (stepAffine a b c) x := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (stepAffine_eventuallyEq a b c hx)
  exact (contMDiff_const.add (((contMDiff_const.mul
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).add (contMDiff_const.mul
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).add contMDiff_const)).contMDiffAt

/-- **Off the diagonal the differential of the step plus `a x + b y + c` is `a dx + b dy`.** -/
theorem extDeriv_pairFun_stepAffine (a b c : ℝ) {x : unitInterval × unitInterval}
    (hx : x.1 ≠ x.2) (v : Fin 1 → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x) :
    extDeriv ((𝓡∂ 1).prod (𝓡∂ 1)) (pairFun (stepAffine a b c)) x v =
      a * dt x.1 ![(v 0).1] + b * dt x.2 ![(v 0).2] := by
  have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hval : ∀ z : unitInterval, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun w : unitInterval => (w : ℝ)) z := fun z =>
    contMDiff_subtypeVal_Icc.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := (hval x.1).hasMFDerivAt.comp x
    (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := x))
  have h2 := (hval x.2).hasMFDerivAt.comp x
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := x))
  have hsum := (hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ, ℝ))
    (if (x.2 : ℝ) < x.1 then (1 : ℝ) else 0) x).add
      (((h1.const_smul a).add (h2.const_smul b)).add
        (hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ, ℝ)) c x))
  have hd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (stepAffine a b c) x _ :=
    hsum.congr_of_eventuallyEq (stepAffine_eventuallyEq a b c hx)
  rw [hv]
  refine (extDeriv_constOfIsEmpty_apply _ x hd.mdifferentiableAt (v 0)).trans ?_
  refine (congrArg (fun L => L (v 0)) hd.mfderiv).trans ?_
  have e1 : dt x.1 ![(v 0).1] = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => (w : ℝ)) x.1
      (v 0).1 := extDeriv_constOfIsEmpty_apply _ x.1 (hval x.1) _
  have e2 : dt x.2 ![(v 0).2] = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => (w : ℝ)) x.2
      (v 0).2 := extDeriv_constOfIsEmpty_apply _ x.2 (hval x.2) _
  show (0 : ℝ) + (a * (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => (w : ℝ)) x.1
    (v 0).1) + b * (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => (w : ℝ)) x.2
    (v 0).2) + 0) = _
  rw [show ![v 0] 0 = v 0 from rfl, e1, e2, zero_add, add_zero]

/-- The positive point of the zero-sphere. -/
def northPoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The negative point of the zero-sphere. -/
def southPoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
  ⟨-EuclideanSpace.single 0 1, by simp⟩

/-- The zero-sphere has these two points only. -/
theorem eq_northPoint_or_southPoint
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    u = northPoint ∨ u = southPoint := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] at hu
  rcases (abs_eq zero_le_one).1 hu with h | h
  · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
    rw [Subsingleton.elim (α := Fin 1) i 0, h]
    simp [northPoint]
  · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
    rw [Subsingleton.elim (α := Fin 1) i 0, h]
    simp [southPoint]

/-- The two points differ. -/
theorem northPoint_ne_southPoint : northPoint ≠ southPoint := fun h => by
  have := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
    (u : EuclideanSpace ℝ (Fin (0 + 1))) 0) h
  norm_num [northPoint, southPoint] at this

/-- The sign of the empty frame at a point of the zero-sphere is that of its coordinate. -/
theorem frameSign_sphereZero (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))) → EuclideanSpace ℝ (Fin 0)) :
    frameSign ((sphereOrientation 0).toFun u) v =
      if 0 < (u : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 1 else -1 := by
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  have hdet : ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) u),
      b.orientation = (sphereOrientation 0).toFun u ↔
        0 < (u : EuclideanSpace ℝ (Fin (0 + 1))) 0 := fun b => by
    rw [basis_orientation_eq_sphereOrientation_iff 0 u b, Basis.det_apply, Matrix.det_fin_one,
      Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, Fin.cons_zero,
      EuclideanSpace.basisFun_repr]
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)) :=
    finBasis ℝ _
  by_cases h : 0 < (u : EuclideanSpace ℝ (Fin (0 + 1))) 0
  · exact (if_pos ⟨b₀, funext fun i => isEmptyElim i, (hdet b₀).2 h⟩).trans (if_pos h).symm
  · refine (if_neg ?_).trans (if_neg h).symm
    rintro ⟨b, -, hb⟩
    exact h ((hdet b).1 hb)

/-- **The integral over the zero-sphere.** -/
theorem integral_sphereZero
    (α : (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) →
      TangentSpace (𝓡 0) u [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) (sphereOrientation 0) α =
      α northPoint (fun i => i.elim0) - α southPoint (fun i => i.elim0) := by
  classical
  let F : Fintype (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    ⟨{northPoint, southPoint}, fun u => by
      simpa [Finset.mem_insert] using eq_northPoint_or_southPoint u⟩
  rw [integral_eq_sum_of_zero_dim]
  show Finset.sum {northPoint, southPoint} _ = _
  rw [Finset.sum_pair northPoint_ne_southPoint, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show frameSign _ (chartFrame (𝓡 0) northPoint northPoint) = (1 : ℝ) from
      (frameSign_sphereZero northPoint _).trans (if_pos (by simp [northPoint])), one_mul]
  · rw [show frameSign _ (chartFrame (𝓡 0) southPoint southPoint) = (-1 : ℝ) from
      (frameSign_sphereZero southPoint _).trans (if_neg (by simp [southPoint])), neg_one_mul]

/-- The standard vector is positive for the orientation of the line. -/
theorem frameSign_line :
    frameSign Orientation.line (fun i => (EuclideanSpace.single
      (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) = 1 :=
  if_pos ⟨(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm),
    funext fun i => by simp [EuclideanSpace.basisFun_apply], rfl⟩

end Manifold.IntervalForms

namespace BVBFV

open Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A product with one argument in all is the product of the values. -/
theorem wedgeAt_one_zero_apply (a : V [⋀^Fin 1]→L[ℝ] ℝ) (b : V [⋀^Fin 0]→L[ℝ] ℝ)
    (v : Fin (1 + 0) → V) : wedgeAt a b v = a v * b ![] := by
  have : Subsingleton (Fin (1 + 0)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum, Fintype.sum_subsingleton _ 1]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.mul_one, Nat.cast_one, inv_one, one_smul,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
    Function.comp_id]
  exact congrArg₂ (· * ·) (congrArg a (funext fun i => congrArg v (Subsingleton.elim _ _)))
    (congrArg b (Subsingleton.elim _ _))

/-- The product of a form of degree one and one of degree zero. -/
theorem wedgeValue_one_zero (a : V [⋀^Fin 1]→L[ℝ] ℝ) (b : V [⋀^Fin 0]→L[ℝ] ℝ)
    (w : Fin 1 → V) : wedgeValue [⟨1, a⟩, ⟨0, b⟩] w = a w * b ![] := by
  rw [wedgeValue, dif_pos (show degreeSum [(⟨1, a⟩ : HomForm V), ⟨0, b⟩] = 1 from rfl)]
  refine (wedgeAt_one_zero_apply a _ _).trans ?_
  refine congrArg₂ (· * ·) (congrArg a (funext fun i => congrArg w (Subsingleton.elim _ _))) ?_
  refine (LocalCohomology.wedgeAt_degree_zero b _ _).trans ?_
  exact mul_one _

/-- The product of a form of degree zero and one of degree one. -/
theorem wedgeValue_zero_one (a : V [⋀^Fin 0]→L[ℝ] ℝ) (b : V [⋀^Fin 1]→L[ℝ] ℝ)
    (w : Fin 1 → V) : wedgeValue [⟨0, a⟩, ⟨1, b⟩] w = a ![] * b w := by
  rw [wedgeValue, dif_pos (show degreeSum [(⟨0, a⟩ : HomForm V), ⟨1, b⟩] = 1 from rfl)]
  refine (LocalCohomology.wedgeAt_degree_zero a _ _).trans (congrArg (a ![] * ·) ?_)
  refine (wedgeAt_one_zero_apply b _ _).trans ?_
  exact (mul_one _).trans (congrArg b (funext fun i => congrArg w (Subsingleton.elim _ _)))

end BVBFV

end

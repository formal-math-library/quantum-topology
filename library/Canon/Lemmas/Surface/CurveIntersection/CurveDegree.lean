/-
The value on a closed curve of the cocycle of a map to the circle.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.Links2.AttachingCircles.ClassRank
import Canon.Lemmas.Surface.CurveIntersection.CircleCocycle

/-!
# Cocycles of maps to the circle on closed curves

The integral cocycle of a map to the circle takes on the class of a closed curve the degree of the
map along the curve.

## Main results

* `Surface.CurveIntersection.singularCocycleEval_circleCocycle`: the value is the degree.
-/

open AlgebraicTopology
open StandardForms.Blanchfield (curveClass)

noncomputable section

namespace Surface.CurveIntersection

variable {X : Type} [TopologicalSpace X]

/-- A homomorphism on the first homology of the circle is determined by its value on the class of
the circle. -/
theorem apply_curveClass_circle (φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle) →ₗ[ℤ] ℤ) (a : C(Circle, Circle)) :
    φ (curveClass a) = Circle.degree a * φ (curveClass (ContinuousMap.id Circle)) := by
  have h : curveClass a = Circle.degree a • curveClass (ContinuousMap.id Circle) := by
    refine (Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv).injective ?_
    rw [map_zsmul, Published2.Links.AttachingCircles.circleHomologyOneEquiv_curveClass,
      Published2.Links.AttachingCircles.circleHomologyOneEquiv_curveClass, Circle.degree_id]
    simp
  rw [h, map_zsmul, smul_eq_mul]

/-- The first circle of the torus. -/
private def firstCircle : C(Circle, TorusCup.Torus) :=
  ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm : C(Circle, UnitAddCircle)).prodMk
    (ContinuousMap.const Circle (0 : UnitAddCircle))

private theorem firstCircle_exp (t : ℝ) :
    firstCircle (Circle.exp (2 * Real.pi * t)) = TorusCup.cover (t, 0) := by
  refine Prod.ext ?_ rfl
  refine (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm_apply_eq.2 ?_
  rw [AddCircle.homeomorphCircle_apply]
  show _ = AddCircle.toCircle ((t : ℝ) : UnitAddCircle)
  rw [AddCircle.toCircle_apply_mk, div_one]

private theorem singularCocycleEval_firstCircle :
    singularCocycleEval ℤ 1 (TorusCup.windCocycleOne ℤ) (curveClass firstCircle) = 1 := by
  have h0 : firstCircle 1 = TorusCup.base := by
    have h := firstCircle_exp 0
    rwa [mul_zero, Circle.exp_zero, TorusCup.cover_zero] at h
  have h1 : curveClass firstCircle = Hurewicz.loopClass (coeffEquiv.{0} ℤ) TorusCup.base
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (TorusCup.segLoop (0, 0) (1, 0) TorusCup.cover_zero TorusCup.cover_one_zero)))) := by
    have h : curveClass firstCircle = Published2.Homology.curveClass firstCircle := rfl
    rw [h, Published2.Homology.curveClass_eq_loopClass
      (FundamentalGroup.representsLoop_circleClass firstCircle)]
    refine Knot.CassonGordon.loopClass_eq_of_apply_eq h0 _ _ fun t => ?_
    refine (firstCircle_exp t).trans ?_
    simp [TorusCup.segLoop]
  rw [h1, Knot.CassonGordon.singularCocycleEval_loopClass, ← TorusCup.seg_cover_eq]
  exact congrArg Int.cast (TorusCup.windCochainOne_seg (0, 0) (1, 0) TorusCup.cover_zero
    TorusCup.cover_one_zero 1 (by simp))

/-- **The value on a closed curve** of the cocycle of a map to the circle is the degree of the map
along the curve. -/
theorem singularCocycleEval_circleCocycle (f : C(X, UnitAddCircle)) (c : C(Circle, X)) :
    singularCocycleEval ℤ 1 (circleCocycle f) (curveClass c) =
      Circle.degree (((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
        C(UnitAddCircle, Circle)).comp f).comp c) := by
  set a := ((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
        C(UnitAddCircle, Circle)).comp f).comp c
  have h2 : (f.prodMk (ContinuousMap.const X (0 : UnitAddCircle))).comp c =
      firstCircle.comp a := by
    refine ContinuousMap.ext fun s => Prod.ext ?_ rfl
    refine ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm_apply_eq.2 ?_).symm
    exact (AddCircle.homeomorphCircle_apply _ _).symm
  refine (singularCohomologyB.kronecker_map (R := ℤ)
    (f.prodMk (ContinuousMap.const X (0 : UnitAddCircle)))
    (Submodule.Quotient.mk (TorusCup.windCocycleOne ℤ)) (curveClass c)).trans ?_
  have h3 : ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, TorusCup.Torus)) (d : C(Circle, Y)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom g)).hom (curveClass d) = curveClass (g.comp d) := fun g d =>
    Published2.Homology.map_curveClass g d
  rw [h3, h2, ← h3]
  refine (apply_curveClass_circle ((singularCocycleEval ℤ 1 (TorusCup.windCocycleOne ℤ)).comp
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom firstCircle)).hom) a).trans ?_
  rw [LinearMap.comp_apply, h3, ContinuousMap.comp_id, singularCocycleEval_firstCircle, mul_one]

end Surface.CurveIntersection

end

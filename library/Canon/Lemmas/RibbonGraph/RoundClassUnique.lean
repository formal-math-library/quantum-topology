/-
A class of the complement of the round annulus is determined by its value on one meridian.
-/
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# Classes of the complement of the unknot

* `RibbonGraphB.eq_of_evalLoop_meridian_eq`: two classes of the first cohomology of the complement
  of the round annulus in the 3-sphere that take the same value on a meridian are equal: the
  meridian generates the fundamental group of the complement.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

universe v u

namespace RibbonGraphB

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The meridian determines the class.**  Two classes of the first cohomology of the complement
of the round annulus that take the same value on a meridian are equal. -/
theorem eq_of_evalLoop_meridian_eq (X : C) (d : Bool) {A : Type*} [AddCommGroup A]
    {e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {μ : C(Circle, ↥((roundGraph X d).support)ᶜ)} (hμ : (roundGraph X d).IsMeridian e μ)
    (c c' : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ A 1)
    (h : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) c =
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) c') : c = c' := by
  rw [singularCohomologyB.evalLoop_eq_equivHom (μ 1) c (FundamentalGroup.circleLoop μ)
      (Path.refl (μ 1)),
    singularCohomologyB.evalLoop_eq_equivHom (μ 1) c' (FundamentalGroup.circleLoop μ)
      (Path.refl (μ 1))] at h
  refine (singularCohomologyOneEquivHom ℤ ↥((roundGraph X d).support)ᶜ A (μ 1)).injective
    (AddMonoidHom.ext fun g => ?_)
  have hs : Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (μ 1))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ)))) =
      Multiplicative.ofAdd (roundSign d) := by
    rw [Sphere3.groupEquivOfEq_transport, groupEquivOfEq_circleLoop_of_isMeridian X d e μ hμ]
  generalize hg₀ : FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (μ 1))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) = g₀
    at h hs
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = k • Additive.ofMul g₀ := by
    refine ⟨roundSign d * Multiplicative.toAdd
      (Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1) (Additive.toMul g)), ?_⟩
    apply Additive.toMul.injective
    rw [toMul_zsmul, toMul_ofMul]
    apply (Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)).injective
    rw [map_zpow, hs]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    cases d <;> simp [roundSign]
  rw [hk, map_zsmul, map_zsmul, h]

end RibbonGraphB

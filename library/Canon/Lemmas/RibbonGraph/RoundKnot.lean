/-
The round annulus of the 3-sphere and the great circle as a knot.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# The round annulus of the 3-sphere and the great circle knot

The core of the round annulus `RibbonGraphB.roundGraph X d` of the 3-sphere is the great circle
`Knot.SphereTube.greatCircle`, and the annulus directed counterclockwise runs in the direction of
this knot.  This file compares the meridians of the annulus, which are closed curves in its
complement (`RibbonGraphB.InManifold.IsMeridian`), with the meridians of the knot, which are
elements of its group (`Knot.Link.IsMeridian`).

* `RibbonGraphB.roundChart_roundStrand_eq_greatCircle`: the point of parameter `s` of the round
  circle of the cube goes to the point of parameter `2π s` of the great circle.
* `RibbonGraphB.isMeridian_greatCircle_iff_groupEquiv`: the meridians of the great circle are the
  elements of its group whose integer is `1`.
* `RibbonGraphB.isMeridian_greatCircle_iff_of_isMeridian`: a loop that runs along a meridian of the
  round annulus is a meridian of the great circle exactly when the annulus is directed as the
  great circle.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

open Knot.SphereTube

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The point of parameter `s` of the round circle of the cube goes to the point of parameter
`2π s` of the great circle `t ↦ (cos t, sin t, 0, 0)`: the round annulus directed counterclockwise
runs in the direction of the great circle. -/
theorem roundChart_roundStrand_eq_greatCircle (s : ℝ) :
    roundChart (roundStrand s) = greatCircle 0 (2 * Real.pi * s) := by
  rw [roundChart_roundStrand]
  apply Subtype.ext
  rw [coe_greatCircle]
  exact Knot.Link.coe_unknot_toSphere_apply 0 (2 * Real.pi * s)

/-- The meridians of the great circle of the 3-sphere, at any base point, are the elements of its
group whose integer is `1`. -/
theorem isMeridian_greatCircle_iff_groupEquiv {x : greatCircle.complement}
    (g : FundamentalGroup greatCircle.complement x) :
    greatCircle.IsMeridian 0 g ↔ groupEquiv x g = Multiplicative.ofAdd 1 := by
  constructor
  · rintro ⟨T, hT, γ, rfl⟩
    rw [groupEquiv_transport]
    refine groupEquiv_meridian_of_preservesOrientation T hT (T.torusLoop 0 1 0) fun s => ?_
    show T 0 (_, _) = T 0 (_, _)
    congr 2
    · simp
    · simp
  · intro hg
    refine ⟨tube 0, preservesOrientation_tube 0, PathConnectedSpace.somePath _ x, ?_⟩
    apply (groupEquiv x).injective
    rw [groupEquiv_transport, hg]
    have h : groupEquiv ((tube 0).basePoint 0) ((tube 0).meridianClass 0) =
        Multiplicative.ofAdd (1 + 0 * 0) :=
      groupEquiv_tubeLoop 0 1 0 ((tube 0).torusLoop 0 1 0) fun _ => rfl
    simpa using h

/-- **Meridians of ribbon graphs and meridians of knots.**  A loop in the complement of the great
circle that runs along a meridian of the round annulus of the 3-sphere is a meridian of the great
circle, in the sense of knot theory, exactly when the annulus is directed counterclockwise, that
is, in the direction of the great circle. -/
theorem isMeridian_greatCircle_iff_of_isMeridian (X : C) (d : Bool)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ)
    {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      FundamentalGroup.circleLoop μ s) :
    greatCircle.IsMeridian 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ↔
      d = true := by
  have h1 := groupEquivOfEq_circleLoop_of_isMeridian X d e μ hμ
  have h2 : groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (roundSign d) := by
    rw [← h1]
    exact Sphere3.groupEquivOfEq_congr carrier_greatCircle (roundGraph_support X d) γ
      (FundamentalGroup.circleLoop μ) hγ
  rw [isMeridian_greatCircle_iff_groupEquiv, h2, Multiplicative.ofAdd.injective.eq_iff]
  cases d <;> simp [roundSign]

end RibbonGraphB

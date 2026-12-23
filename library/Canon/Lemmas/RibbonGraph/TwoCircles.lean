/-
Two parallel circles in the 3-sphere: a ribbon graph with two edges.
-/
import Canon.Lemmas.RibbonGraph.MeridianEdges
import Canon.Lemmas.RibbonGraph.RoundPair
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# A ribbon graph with two edges of the same colour

The diagram of two horizontal circles of radius `1/4` around the axis of the cube, at the
heights `1/2` and `3/4`, with the same colour and direction, drawn in the 3-sphere by
`RibbonGraphB.roundChart`: the first edge is the great circle, the two edges form an unlink.

* `RibbonGraphB.roundPairDrawing_edge_zero`: the first edge is the great circle.
* `RibbonGraphB.isMeridian_roundGraph_of_roundPair`: a meridian of the first edge is a meridian
  of the round annulus, once the second circle is forgotten.
* `RibbonGraphB.not_isMeridian_other_edge_roundPair`: it is no meridian of the second edge.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The first edge of the two circles is the great circle. -/
theorem roundPairDrawing_edge_zero (X : C) (d : Bool) :
    (roundPairDrawing X d).edge (0 : Fin 2) = Sphere3.greatCircle := by
  show roundChart '' (pairStrand 0 '' Icc 0 1) = _
  rw [pairStrand_zero, ← range_roundStrand_eq_image, roundChart_image_range_roundStrand]

/-- The complement of the two circles lies in the complement of the great circle. -/
theorem compl_support_roundPair_subset (X : C) (d : Bool) :
    (((roundPairDrawing X d).graph).support)ᶜ ⊆ ((roundGraph X d).support)ᶜ := by
  refine compl_subset_compl.2 ?_
  rw [roundGraph_support, ← roundPairDrawing_edge_zero X d]
  exact ((roundPairDrawing X d).isEdge (0 : Fin 2)).subset_support

/-- A meridian of the first of the two circles is a meridian of the round annulus, in the
complement of the great circle alone. -/
theorem isMeridian_roundGraph_of_roundPair (X : C) (d : Bool)
    {μ : C(Circle, ↥(((roundPairDrawing X d).graph).support)ᶜ)}
    (h : (roundPairDrawing X d).graph.IsMeridian ((roundPairDrawing X d).edge (0 : Fin 2)) μ) :
    (roundGraph X d).IsMeridian Sphere3.greatCircle
      ((⟨Set.inclusion (compl_support_roundPair_subset X d),
        continuous_inclusion (compl_support_roundPair_subset X d)⟩ :
          C(↥(((roundPairDrawing X d).graph).support)ᶜ, ↥((roundGraph X d).support)ᶜ)).comp μ) := by
  obtain ⟨N, β, hN, hdisc, hsm, hinj, hpres, hmeet, ⟨Y, a, ν, -, hx, ha, hmem⟩, hμ⟩ := h
  refine ⟨N, β, hN, hdisc, hsm, hinj, hpres,
    fun w hw hm => hmeet w hw (not_not.1 fun hn => compl_support_roundPair_subset X d hn hm),
    ⟨X, a, ν, isEdge_roundGraph X d, roundPairDrawing_edge_zero X d ▸ hx, ha, ?_⟩, hμ⟩
  obtain ⟨z, ⟨r, s, hs, k, hk, b, hb, c, rfl⟩, hz⟩ := hmem
  have hr : r = (0 : Fin 2) :=
    (roundPairDrawing X d).eq_of_mem_edge (ρ := r) ⟨_, ⟨s, hs, rfl⟩, congrArg Sigma.fst hz⟩ hx
  subst hr
  have hY : X = Y := congrArg (fun z => z.2.2.2) hz
  subst hY
  refine ⟨_, ⟨(0 : Fin 1), s, hs, k, hk, b, hb, c, rfl⟩, ?_⟩
  have e : (roundPairDrawing X d).diagram.strand (0 : Fin 2) = roundStrand := pairStrand_zero
  rw [e] at hz
  exact hz

/-- **A meridian of one edge is no meridian of another edge of the same colour.**  No closed
curve is a meridian of both of the two circles. -/
theorem not_isMeridian_other_edge_roundPair (X : C) (d : Bool)
    {μ : C(Circle, ↥(((roundPairDrawing X d).graph).support)ᶜ)}
    (h : (roundPairDrawing X d).graph.IsMeridian ((roundPairDrawing X d).edge (0 : Fin 2)) μ) :
    ¬ (roundPairDrawing X d).graph.IsMeridian ((roundPairDrawing X d).edge (1 : Fin 2)) μ := by
  intro h'
  have hnull := (roundPairDrawing X d).nullhomotopic_of_isMeridian
    (ρ := (0 : Fin 2)) (show (0 : Fin 2) ≠ 1 by decide) h'
  have hwind := groupEquivOfEq_circleLoop_of_isMeridian X d _ _
    (isMeridian_roundGraph_of_roundPair X d h)
  have hsub : ((roundPairDrawing X d).edge (0 : Fin 2))ᶜ ⊆ ((roundGraph X d).support)ᶜ := by
    rw [roundPairDrawing_edge_zero, roundGraph_support]
  have hnull' := hnull.comp_right (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
    C(↥((roundPairDrawing X d).edge (0 : Fin 2))ᶜ, ↥((roundGraph X d).support)ᶜ))
  have h1 := (FundamentalGroup.representsLoop_circleClass
    ((⟨Set.inclusion (compl_support_roundPair_subset X d),
        continuous_inclusion (compl_support_roundPair_subset X d)⟩ :
      C(↥(((roundPairDrawing X d).graph).support)ᶜ,
        ↥((roundGraph X d).support)ᶜ)).comp μ)).eq_one_iff_nullhomotopic.2 hnull'
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (FundamentalGroup.circleLoop _)) = 1 from h1, map_one] at hwind
  have h3 : (0 : ℤ) = roundSign d := congrArg Multiplicative.toAdd hwind
  cases d <;> simp [roundSign] at h3

end RibbonGraphB

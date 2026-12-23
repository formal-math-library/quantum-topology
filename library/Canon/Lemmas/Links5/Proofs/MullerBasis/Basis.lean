/-
The two versions of Müller's basis.
-/
import Canon.Lemmas.Links5.Proofs.MullerBasis.CornerCurve
import Canon.Lemmas.Links5.Proofs.MullerBasis.ParallelArc
import Canon.Lemmas.Links5.Proofs.MullerBasis.PlusBasis
import Canon.Other.Proofs.Skein.Stated.Reduced.Proofs

/-!
# Müller's basis of the reduced stated skein algebra

* `Links5.isMullerDiagram_of_isDiagramLift`: the bands over a simple diagram with the states of
  Müller.
* `Links5.image_mullerBasis`: the isomorphism of the two reduced stated skein algebras carries the
  one version of Müller's basis to the other. One inclusion is the lift; as both are bases, they are
  equal.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface}

/-- The vertical lift of a simple diagram whose states satisfy Müller's conditions. -/
theorem isMullerDiagram_of_isDiagramLift (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : α.IsMullerDiagram)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Export.IsDiagramLift α T) :
    T.IsMullerDiagram (puncturedOrientation S) := by
  obtain ⟨hsimple, hpos, hplus, hcorner⟩ := hα
  have := secondCountableTopology_punctured S
  have himg := image_fst_of_isDiagramLift hT
  have hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x := by
    rcases hS with hS | hS
    · exact hS.2
    · simp [hS]
  have hdiag := isSimpleDiagram_of_isSimple hsimple
  -- the component of an end is the arc that ends there
  have hend : ∀ (x : S.punctured) (l : ℤˣ), ∀ p ∈ T.1.2 l,
      p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x → ∃ (j : Fin α.numArcs) (b : Bool),
        α.state (j, b) = l ∧ connectedComponentIn (Prod.fst '' T.1.1) x =
          Export.arcShadow α.toTangle j '' Icc 0 1 := by
    intro x l p hp hpx
    obtain ⟨⟨j, b⟩, he, hpe⟩ := exists_end_of_isDiagramLift hT hp
    refine ⟨j, b, he, ?_⟩
    rw [connectedComponentIn_eq hpx, himg]
    exact connectedComponentIn_arcShadow hsimple.1
      ⟨Canon.Skein.endTime b, by cases b <;> simp [Canon.Skein.endTime], hpe.symm⟩
  refine ⟨himg ▸ hdiag, ordConnected_of_isDiagramLift hsimple.1 hT,
    Export.isPositivelyOrdered_of_isDiagramLift hM _ (preserves_subtypeVal S) hpos hT,
    fun x hx l p hp hpx => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨j, b, rfl, hj⟩ := hend x l p hp hpx
    refine hplus j (fun q hq => ?_) b
    have hS' : S.IsPuncturedBordered := hS.resolve_right fun e => e.subset
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary j b))
    rcases exists_isCornerCurveAt hS' hsimple.1 hq with h | h
    · exact hx (hj ▸ h)
    · exact hdiag.2 x (by rw [← himg, hj]; exact h)
  · obtain ⟨q, -, hq⟩ := exists_forall_isParallelToCorner hψ
    obtain ⟨ε, hε⟩ := hcorner q
    refine ⟨ε, fun x hx l p hp hpx => ?_⟩
    obtain ⟨j, b, rfl, hj⟩ := hend x l p hp hpx
    exact hε j (hq _ j hsimple.1 (hj ▸ hx)) b

/-- The empty diagram satisfies Müller's conditions. -/
theorem isMullerDiagram_empty (S : Canon.MarkedSurface) :
    (Canon.Skein.StatedTangle.empty S.punctured).IsMullerDiagram :=
  ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun i => i.elim0, fun i => i.elim0⟩, fun p => p.1.elim0, fun i => i.elim0,
    fun _ => ⟨1, fun i => i.elim0⟩⟩

variable {R : Type*} [CommRing R] {r : Rˣ} (h : HasSameRelations (puncturedOrientation S) r)
  (hb : statedSkeinEquiv h '' Skein.StatedSkein.badArcs (puncturedOrientation S) R r =
    {x | ∃ α, Canon.Skein.IsBadArc S α ∧
      x = Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α})

/-- **The two versions of Müller's basis agree.** -/
theorem image_mullerBasis (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    reducedSkeinEquiv h hb '' ReducedStatedSkein.mullerBasis (puncturedOrientation S) R r =
      Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis S r := by
  have hsub : Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis S r ⊆
      reducedSkeinEquiv h hb '' ReducedStatedSkein.mullerBasis (puncturedOrientation S) R r := by
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨T, hT⟩ := Export.exists_diagramLift hα.1.1
    exact ⟨_, ⟨T, isMullerDiagram_of_isDiagramLift hS hα hT, rfl⟩,
      reducedSkeinEquiv_mk h hb (thickens_of_isDiagramLift hα.1.1 hT)⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (Canon.Skein.ReducedStatedSkeinAlgebra S r)
    refine Subset.antisymm (fun x _ => ⟨.empty S.punctured, isMullerDiagram_empty S, ?_⟩) hsub
    exact Subsingleton.elim _ _
  · have hli : LinearIndepOn R (reducedSkeinEquiv h hb)
        (ReducedStatedSkein.mullerBasis (puncturedOrientation S) R r) :=
      (Skein.mullerBasis_linearIndependent_and_span_proved _
        (isPuncturedBordered_or_closed hS) R r).1.map' (reducedSkeinEquiv h hb).toLinearMap
          (LinearMap.ker_eq_bot.2 (reducedSkeinEquiv h hb).injective)
    refine eq_of_linearIndepOn_id_of_span_subtype hli.id_image hsub ?_
    rw [(Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis_linearIndependent_and_span_proved
      S hS R r).2]
    exact fun x _ => Submodule.mem_top

end Links5

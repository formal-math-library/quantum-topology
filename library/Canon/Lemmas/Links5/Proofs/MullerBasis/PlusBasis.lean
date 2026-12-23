/-
The two versions of the standard basis of Muller's skein algebra.
-/
import Canon.Bridge.Proofs.Export.Skein.BoundaryOrder
import Canon.Lemmas.Links5.Proofs.MullerBasis.Diagram
import Canon.Lemmas.Links5.Proofs.MullerBasis.Plus
import Canon.Lemmas.Links5.Proofs.MullerBasis.Punctured
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Spanning
import Canon.Skein.MullerBasis.Proofs

/-!
# The standard basis of Muller's skein algebra

* `Links5.isPlusDiagram_of_isDiagramLift`: the bands over a simple diagram with positive states.
* `Links5.image_reducedPlusBasis`: the isomorphism of the two reduced stated skein algebras carries
  the one version of the standard basis to the other. One inclusion is the lift; as the first is
  linearly independent and the second spans, they are equal.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface}

/-- The vertical lift of a simple diagram with positive states. -/
theorem isPlusDiagram_of_isDiagramLift
    (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : α.toTangle.IsSimple)
    (hpos : α.toTangle.IsPositivelyOrdered) (hplus : α.IsPlus)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Export.IsDiagramLift α T) :
    Published5.IsPlusDiagram (puncturedOrientation S) T := by
  have := secondCountableTopology_punctured S
  exact ⟨image_fst_of_isDiagramLift hT ▸ isSimpleDiagram_of_isSimple hα,
    ordConnected_of_isDiagramLift hα.1 hT,
    Export.isPositivelyOrdered_of_isDiagramLift hM _ (preserves_subtypeVal S) hpos hT,
    (thickens_of_isDiagramLift hα.1 hT).isPlus_iff.1 hplus⟩

variable {R : Type*} [CommRing R] (r : Rˣ)

/-- The simple diagrams with positive states span Muller's skein algebra. -/
theorem plusSubalgebra_le_span
    (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    (Canon.Skein.ReducedStatedSkeinAlgebra.plusSubalgebra S r).toSubmodule ≤
      Submodule.span R (Canon.Skein.ReducedStatedSkeinAlgebra.mullerBasis S r) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨α₁, hiso, -, -, hmem⟩ :=
    Canon.Skein.StatedSkeinAlgebra.exists_positioned_mem_span_simpleClasses r hM α
  have h₁ := (hiso.isPlus).1 hα
  have h := Submodule.mem_map_of_mem
    (f := (Canon.Skein.ReducedStatedSkeinAlgebra.quotientMap S r).toLinearMap) hmem
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨β, hβ, hp, hE, rfl⟩, rfl⟩
  refine ⟨β, hβ, hp, fun p => ?_, rfl⟩
  obtain ⟨q, hq⟩ := hE ⟨p, rfl⟩
  exact (congrArg Prod.snd hq).symm.trans (h₁ q)

/-- The simple diagrams with positive states are among those of Müller's basis. -/
theorem reducedPlusBasis_subset {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) :
    Published5.reducedPlusBasis o R r ⊆ ReducedStatedSkein.mullerBasis o R r := by
  rintro _ ⟨T, ⟨hD, hord, hpos, hplus⟩, rfl⟩
  have h1 : ∀ l, ∀ p ∈ T.1.2 l, l = 1 := fun l p hp =>
    (Int.units_eq_one_or l).resolve_right fun e => hplus.subset (e ▸ hp)
  exact ⟨T, ⟨hD, hord, hpos, fun x _ l p hp _ => h1 l p hp,
    fun ψ _ => ⟨1, fun x _ l p hp _ => h1 l p hp⟩⟩, rfl⟩

variable {r} (h : HasSameRelations (puncturedOrientation S) r)
  (hb : statedSkeinEquiv h '' Skein.StatedSkein.badArcs (puncturedOrientation S) R r =
    {x | ∃ α, Canon.Skein.IsBadArc S α ∧
      x = Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α})

/-- **The two versions of the standard basis of Muller's skein algebra agree.** -/
theorem image_reducedPlusBasis (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    reducedSkeinEquiv h hb '' Published5.reducedPlusBasis (puncturedOrientation S) R r =
      Canon.Skein.ReducedStatedSkeinAlgebra.mullerBasis S r := by
  have hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x :=
    hS.elim (fun h => h.2) fun h => by simp [h]
  have hsub : Canon.Skein.ReducedStatedSkeinAlgebra.mullerBasis S r ⊆
      reducedSkeinEquiv h hb '' Published5.reducedPlusBasis (puncturedOrientation S) R r := by
    rintro _ ⟨α, hα, hpos, hplus, rfl⟩
    obtain ⟨T, hT⟩ := Export.exists_diagramLift hα.1
    exact ⟨_, ⟨T, isPlusDiagram_of_isDiagramLift hM hα hpos hplus hT, rfl⟩,
      reducedSkeinEquiv_mk h hb (thickens_of_isDiagramLift hα.1 hT)⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (Canon.Skein.ReducedStatedSkeinAlgebra S r)
    refine Subset.antisymm (fun x _ => ⟨.empty S.punctured, ?_, ?_, fun p => p.1.elim0, ?_⟩) hsub
    · exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
    · exact fun p => p.1.elim0
    · exact Subsingleton.elim _ _
  · have hli : LinearIndepOn R (reducedSkeinEquiv h hb)
        (Published5.reducedPlusBasis (puncturedOrientation S) R r) :=
      (LinearIndepOn.mono (v := id) (Skein.mullerBasis_linearIndependent_and_span_proved _
        (isPuncturedBordered_or_closed hS) R r).1 (reducedPlusBasis_subset r _)).map'
          (reducedSkeinEquiv h hb).toLinearMap
          (LinearMap.ker_eq_bot.2 (reducedSkeinEquiv h hb).injective)
    refine eq_of_linearIndepOn_id_of_span_subtype hli.id_image hsub ?_
    rintro _ ⟨x, ⟨T, hT, rfl⟩, rfl⟩
    refine plusSubalgebra_le_span r hM ?_
    rw [← map_reducedPlusSubalgebra h hb]
    exact ⟨_, ⟨_, Submodule.subset_span ⟨T, hT.2.2.2, rfl⟩, rfl⟩, rfl⟩

end Links5

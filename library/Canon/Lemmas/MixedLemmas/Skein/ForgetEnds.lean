/-
Link diagrams with fixed ends, read as link diagrams whose ends may slide.
-/
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.SmoothDisc

/-!
# Forgetting that the ends are fixed

A link diagram whose ends are kept at given points of the boundary is a diagram of the surface
marked at all other boundary points.  With fewer marked points the ends may slide along the
boundary.  The skein relations are the same, so this gives a linear map of skein modules.

## Main definitions and results

* `MixedLemmas.Skein.SpanEnds B M`: the boundary points which are not in `M` may carry ends of
  diagrams for the marked points `B`.
* `MixedLemmas.Skein.SpanEnds.diagram`, `MixedLemmas.Skein.SpanEnds.skeinMap`: diagrams and their
  classes with fewer marked points.
-/

open scoped Manifold ContDiff
open _root_.Skein _root_.Skein.SurfaceDiagram

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B M : Set F}

/-- The marked points `B` are among those of `M`, and every boundary point which is not in `M`
lies on a boundary component with a point of `B`. -/
structure SpanEnds (B M : Set F) : Prop where
  subset : B ⊆ M
  exists_mem : ∀ p ∈ (𝓡∂ 2).boundary F, p ∉ M →
    ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) p

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- A link diagram with the marked points `M`, read with the marked points `B`. -/
def SpanEnds.diagram (h : SpanEnds B M) (D : SurfaceDiagram M) : SurfaceDiagram B where
  carrier := D.carrier
  mark := D.mark
  isCompact_carrier := D.isCompact_carrier
  local_model := D.local_model
  mark_eq := D.mark_eq
  end_mem p hp hb :=
    ⟨fun hpB => (D.end_mem p hp hb).1 (h.subset hpB), h.exists_mem p hb (D.end_mem p hp hb).1⟩

/-- Isotopies which fix more marked points fix fewer of them. -/
theorem SpanEnds.isotopicB (h : SpanEnds B M) {D D' : SurfaceDiagram M} (hD : D.IsotopicB D') :
    (h.diagram D).IsotopicB (h.diagram D') := by
  obtain ⟨Φ, h1, h0, hb, hc, hm⟩ := hD
  exact ⟨Φ, h1, h0, fun t b hbB => hb t b (h.subset hbB), hc, hm⟩

/-- The isotopy class of a diagram with fewer marked points. -/
def SpanEnds.diagramClass (h : SpanEnds B M) : DiagramClass M → DiagramClass B :=
  Quot.map h.diagram fun _ _ => h.isotopicB

variable (R : Type*) [CommRing R]

/-- The generator of a diagram goes to the generator of the same diagram. -/
private theorem SpanEnds.lmapDomain_single (h : SpanEnds B M) (D : SurfaceDiagram M) :
    Finsupp.lmapDomain R R h.diagramClass (Finsupp.single (Quot.mk IsotopicB D) 1) =
      Finsupp.single (Quot.mk IsotopicB (h.diagram D)) 1 :=
  Finsupp.mapDomain_single

variable [T2Space F] (A : Rˣ)

/-- The classes of diagrams with the marked points `M` go to their classes with the marked points
`B`; a loop which bounds a smooth disc is contractible. -/
def SpanEnds.skeinMap (h : SpanEnds B M) :
    LoopSkein Surface.BoundsSmoothDisk R A M →ₗ[R] DiagramSkeinModule R A B :=
  Submodule.mapQ _ (Submodule.span R (relators R A B)) (Finsupp.lmapDomain R R h.diagramClass) <| by
    rw [Submodule.span_le]
    rintro _ (⟨D, DA, DB, hT, rfl⟩ | ⟨D, D', ⟨p, hp, hd, hl⟩, rfl⟩)
    · have e (D) (c : R) := (map_smul (Finsupp.lmapDomain R R h.diagramClass) c _).trans
        (congrArg (c • ·) (h.lmapDomain_single R D))
      exact Submodule.subset_span (.inl ⟨h.diagram D, h.diagram DA, h.diagram DB, hT,
        (map_sub _ _ _).trans (congrArg₂ _ ((map_sub _ _ _).trans
          (congrArg₂ _ (h.lmapDomain_single R D) (e DA _))) (e DB _))⟩)
    · exact Submodule.subset_span (.inr ⟨h.diagram D, h.diagram D',
        ⟨p, hp, hd.isContractibleCurve, hl⟩, (map_add _ _ _).trans (congrArg₂ _
          (h.lmapDomain_single R D) ((map_smul _ _ _).trans
            (congrArg _ (h.lmapDomain_single R D'))))⟩)

/-- The class of a diagram goes to the class of the same diagram. -/
theorem SpanEnds.skeinMap_mk (h : SpanEnds B M) (D : SurfaceDiagram M) :
    h.skeinMap R A (LoopSkein.mk Surface.BoundsSmoothDisk R A D) =
      DiagramSkeinModule.mk R A (h.diagram D) :=
  congrArg Submodule.Quotient.mk (h.lmapDomain_single R D)

end MixedLemmas.Skein

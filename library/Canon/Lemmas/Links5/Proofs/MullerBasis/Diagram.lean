/-
The bands over an embedded diagram.
-/
import Canon.Lemmas.Links5.Proofs.MullerBasis.DiagramLift
import Canon.Lemmas.Links5.Proofs.MullerBasis.Simple
import Canon.Lemmas.Skein.MullerBasisProof.Corners.PlusSystem

/-!
# The bands over an embedded diagram

Let the tangle of bands `T` stand vertically over the shadow of a tangle `α` of framed curves, with
its states and heights (`Export.IsDiagramLift`).

* `Links5.image_fst_of_isDiagramLift`: the shadows are the same.
* `Links5.connectedComponentIn_arcShadow`: the arcs are components of the shadow.
* `Links5.ordConnected_of_isDiagramLift`: the bands have no crossings.
* `Links5.exists_end_of_isDiagramLift`: the ends and their states.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

open Export (loopShadow arcShadow)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The shadow of a vertical lift. -/
theorem image_fst_of_isDiagramLift {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Export.IsDiagramLift α T) :
    Prod.fst '' T.1.1 = Prod.fst '' α.image := by
  obtain ⟨ρ, -, h, rfl⟩ := hT
  exact image_fst_bandSystemSet_verticalBand.trans (image_fst_image α.toTangle).symm

/-- The component of the shadow of an embedded diagram at a point of an arc. -/
theorem connectedComponentIn_arcShadow [T2Space F] {T : Canon.Skein.Tangle F}
    (hT : T.IsEmbeddedDiagram) {j : Fin T.numArcs} {x : F} (hx : x ∈ arcShadow T j '' Icc 0 1) :
    connectedComponentIn (Prod.fst '' T.image) x = arcShadow T j '' Icc 0 1 := by
  have hS := Export.isLoopArcSystem_shadow hT
  let A : Fin T.numLoops ⊕ Fin T.numArcs → Set F :=
    Sum.elim (fun i => range (loopShadow T i)) fun j => arcShadow T j '' Icc 0 1
  have hA : Prod.fst '' T.image = ⋃ κ, A κ := (image_fst_image T).trans (iUnion_sum (s := A)).symm
  have hloop : ∀ i, IsCompact (range (loopShadow T i)) := fun i =>
    (hS.isCurveSystem.periodic i).compact_of_continuous one_ne_zero
      (hS.isCurveSystem.contMDiff i).continuous
  rw [hA]
  refine connectedComponentIn_iUnion_eq (A := A) ?_ ?_ ?_ (i := .inr j) hx
  · rintro (i | j)
    exacts [(hloop i).isClosed,
      (isCompact_Icc.image_of_continuousOn (hS.contMDiffOn j).continuousOn).isClosed]
  · rintro (i | j)
    exacts [isPreconnected_range (hS.isCurveSystem.contMDiff i).continuous,
      isPreconnected_Icc.image _ (hS.contMDiffOn j).continuousOn]
  · rintro (i | j) (i' | j')
    · rcases eq_or_ne i i' with rfl | h
      · exact .inl rfl
      · exact .inr (disjoint_left.2 fun z ⟨t, ht⟩ ⟨t', ht'⟩ =>
          h (hS.isCurveSystem.eq_imp i i' t t' (ht.trans ht'.symm)).1)
    · exact .inr (disjoint_left.2 fun z ⟨t, ht⟩ ⟨t', ht', e⟩ =>
        hS.ne_curve j' i t t' ht' (e.trans ht.symm))
    · exact .inr (disjoint_left.2 fun z ⟨t', ht', e⟩ ⟨t, ht⟩ =>
        hS.ne_curve j i' t t' ht' (e.trans ht.symm))
    · rcases eq_or_ne j j' with rfl | h
      · exact .inl rfl
      · exact .inr (disjoint_left.2 fun z ⟨t, ht, e⟩ ⟨t', ht', e'⟩ =>
          h (hS.eq_imp j j' t ht t' ht' (e.trans e'.symm)).1)

/-- A vertical lift has one interval over every point. -/
theorem ordConnected_of_isDiagramLift {α : Canon.Skein.StatedTangle F} (hα : α.IsEmbeddedDiagram)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Export.IsDiagramLift α T) (z : F) :
    {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected := by
  obtain ⟨ρ, hρ, h, rfl⟩ := hT
  exact (Export.isLoopArcSystem_shadow hα).ordConnected_fibre_bandSystemSet hρ
    (fun i t => congrArg Canon.Skein.FramedPoint.height (α.isTangleBand.loops.periodic i t)) z

/-- The stated ends of a vertical lift. -/
theorem exists_end_of_isDiagramLift {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Export.IsDiagramLift α T) {l : ℤˣ} {p : F × ℝ}
    (hp : p ∈ T.1.2 l) : ∃ e : α.End, α.state e = l ∧ p.1 = (α.endPoint e).proj.1 := by
  obtain ⟨ρ, -, h, rfl⟩ := hT
  obtain ⟨j, s, -, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩ := hp
  exacts [⟨(j, false), e, rfl⟩, ⟨(j, true), e, rfl⟩]

end Links5

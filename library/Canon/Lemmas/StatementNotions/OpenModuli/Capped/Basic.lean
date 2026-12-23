/-
Compact surfaces with half plane charts around caps at the boundary.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.Surface
import Canon.Lemmas.OpenClosedTFT.Smoothing.Classification

/-!
# Capped surfaces

A capped surface is a compact oriented surface with disjoint half plane charts at its boundary. The
segments `[-1, 1]` of the edges of the charts cut the boundary into free arcs and free circles, the
windows. Two connected capped surfaces with the same successor of the charts along the boundary,
equally many windows and the same Euler characteristic are diffeomorphic rel the charts, near the
segments.

## Main definitions

* `StatementNotions.OpenModuli.CappedSurface`: the structure.
* `StatementNotions.OpenModuli.CappedSurface.arcs`: the free arcs.
* `StatementNotions.OpenModuli.CappedSurface.opened`: the surface without half discs.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.exists_diffeomorph`: the classification.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT

/-- A compact oriented surface with disjoint half plane charts, inward coordinate first, which
preserve orientation. -/
structure CappedSurface (ι : Type) where
  /-- The points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier
  /-- The half plane charts. -/
  cap : ι → EuclideanHalfSpace 2 → carrier
  isLocalDiffeomorph_cap : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (cap i)
  injective_cap : ∀ i, Injective (cap i)
  preserves_cap : ∀ i, planeOrientation.Preserves orientation (cap i)
  disjoint_cap : Pairwise fun i j => Disjoint (range (cap i)) (range (cap j))

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : T2Space M.carrier := M.t2Space

instance : CompactSpace M.carrier := M.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) M.carrier := M.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ M.carrier := M.isManifold

/-- The boundary off the open segments. -/
abbrev free : Set M.carrier := freeBoundary M.cap

/-- The surface without the closed half discs of radius `1`. -/
def opened : Set M.carrier := (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ 1})ᶜ

variable [Finite ι]

/-- A collar of the boundary which extends the charts near the segments. -/
theorem nonempty_collar :
    Nonempty (AdaptedCollar M.orientation M.cap
      (fun k : Empty => (k.elim : EuclideanHalfSpace 1 × Circle → M.carrier))) :=
  nonempty_adaptedCollar M.orientation M.isLocalDiffeomorph_cap M.injective_cap M.preserves_cap
    M.disjoint_cap (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun _ k => k.elim)

/-- The free arcs, read in an adapted collar. -/
theorem exists_arcs_of_collar (C : AdaptedCollar M.orientation M.cap
      (fun k : Empty => (k.elim : EuclideanHalfSpace 1 × Circle → M.carrier))) :
    ∃ A : BoundaryArcs M.free ι, (∀ i, (A.start i : M.carrier) = M.cap i (edgePoint 1)) ∧
      (∀ i, (A.finish i : M.carrier) = M.cap i (edgePoint (-1))) ∧
      A.succ = C.arcs.circleArcs.boundaryArcs.succ ∧
      Nonempty (A.Window ≃ {c : ConnectedComponents C.base.carrier //
        ∀ i, C.arcs.comp i ≠ c}) := by
  have hz : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1) = ⟨0, le_rfl⟩ :=
    Manifold.halfLine_ext (by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      rfl)
  obtain ⟨φ, hφ⟩ := exists_freeBoundary_homeomorph C.isLocalDiffeomorph_collar C.injective_collar
    C.boundary_eq C.arcs fun i t => hz ▸ C.collar_arc i t
  refine ⟨C.arcs.boundaryArcs.map φ (Equiv.refl ι), fun i => ?_, fun i => ?_, ?_, ?_⟩
  · show (φ (C.arcs.boundaryArcs.start i) : M.carrier) = _
    rw [hφ, C.arcs.boundaryArcs_start, ← hz, C.collar_arc, neg_neg]
  · show (φ (C.arcs.boundaryArcs.finish i) : M.carrier) = _
    rw [hφ, C.arcs.boundaryArcs_finish, ← hz, C.collar_arc]
  · rw [BoundaryArcs.map_succ, C.arcs.boundaryArcs_succ]
    rfl
  · exact ⟨(C.arcs.windowEquiv.trans
      (C.arcs.boundaryArcs.windowCongr _ φ (Equiv.refl ι) fun _ => rfl)).symm⟩

/-- The free boundary is an arc system. -/
theorem exists_arcs : ∃ A : BoundaryArcs M.free ι,
    (∀ i, (A.start i : M.carrier) = M.cap i (edgePoint 1)) ∧
      ∀ i, (A.finish i : M.carrier) = M.cap i (edgePoint (-1)) := by
  obtain ⟨C⟩ := M.nonempty_collar
  obtain ⟨A, hs, hf, -⟩ := M.exists_arcs_of_collar C
  exact ⟨A, hs, hf⟩

/-- The free arcs: from the point `-1` of a chart to the point `1` of its successor. -/
def arcs : BoundaryArcs M.free ι := M.exists_arcs.choose

/-- The first point of a segment. -/
theorem arcs_start (i : ι) : (M.arcs.start i : M.carrier) = M.cap i (edgePoint 1) :=
  M.exists_arcs.choose_spec.1 i

/-- The last point of a segment. -/
theorem arcs_finish (i : ι) : (M.arcs.finish i : M.carrier) = M.cap i (edgePoint (-1)) :=
  M.exists_arcs.choose_spec.2 i

variable {M} in
/-- The end points determine the arc system. -/
theorem eq_arcs {A : BoundaryArcs M.free ι}
    (hs : ∀ i, (A.start i : M.carrier) = M.cap i (edgePoint 1))
    (hf : ∀ i, (A.finish i : M.carrier) = M.cap i (edgePoint (-1))) : A = M.arcs := by
  obtain ⟨s, f, h₁, h₂⟩ := A
  obtain rfl : s = M.arcs.start := funext fun i => Subtype.ext ((hs i).trans (M.arcs_start i).symm)
  obtain rfl : f = M.arcs.finish :=
    funext fun i => Subtype.ext ((hf i).trans (M.arcs_finish i).symm)
  rfl

/-- **The classification of connected capped surfaces.** -/
theorem exists_diffeomorph (M M' : CappedSurface ι) [ConnectedSpace M.carrier]
    [ConnectedSpace M'.carrier] (hs : M.arcs.succ = M'.arcs.succ)
    (hw : Nat.card M.arcs.Window = Nat.card M'.arcs.Window)
    (hχ : AlgebraicTopology.eulerCharacteristic M.carrier =
      AlgebraicTopology.eulerCharacteristic M'.carrier) :
    ∃ Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M'.carrier, M.orientation.Preserves M'.orientation Φ ∧
      ∀ i, ∀ᶠ y in 𝓝ˢ planeSegment, Φ (M.cap i y) = M'.cap i y := by
  obtain ⟨C⟩ := M.nonempty_collar
  obtain ⟨C'⟩ := M'.nonempty_collar
  obtain ⟨A, h₁, h₂, h₃, ⟨h₄⟩⟩ := M.exists_arcs_of_collar C
  obtain ⟨A', h₁', h₂', h₃', ⟨h₄'⟩⟩ := M'.exists_arcs_of_collar C'
  obtain rfl := eq_arcs h₁ h₂
  obtain rfl := eq_arcs h₁' h₂'
  have hsucc : C.arcs.circleArcs.boundaryArcs.succ = C'.arcs.circleArcs.boundaryArcs.succ :=
    h₃.symm.trans (hs.trans h₃')
  obtain ⟨Φ, hΦ, h, -⟩ := C.exists_diffeomorph C' (fun k => k.elim) (fun _ k => k.elim)
    (fun k => k.elim) (fun _ k => k.elim) hsucc (by
      rw [← C.card_noArc_add, ← C'.card_noArc_add, hsucc, ← Nat.card_congr h₄,
        ← Nat.card_congr h₄', hw]) hχ
  exact ⟨Φ, hΦ, h⟩

end CappedSurface

end StatementNotions.OpenModuli

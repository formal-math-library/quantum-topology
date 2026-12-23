/-
Marked surfaces glued from copies of an ideal triangle, one for each face.
-/
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FacePiece

/-!
# Surfaces glued from copies of an ideal triangle

A triangulated marked surface is glued from copies of an ideal triangle, one for each face, when
every copy is mapped onto its face.

## Main definitions

* `Links5.IsFaceCover T U p`: the maps `p f` project copies of a triangle onto the faces.
* `Links5.sideIndex U e`: the number of the side of a triangle on the edge `e`.
* `Links5.IsFaceCover.gluing`: the surface as glued from these copies.

## Main results

* `Links5.IsFaceCover.isCompatible_gluing`: the triangulations match.
-/

open Set Canon
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {S P : MarkedSurface} {T : IdealTriangulation S} {U : IdealTriangulation P}
  {p : Fin T.numFaces → P.punctured → S.punctured}

variable (T U p) in
/-- The maps `p f` project copies of the triangle `P` onto the faces of the triangulation `T`: they
are smooth and preserve orientations, together they form a quotient map which identifies nothing but
boundary points, and each carries the sides of `P` to the sides of its face. -/
structure IsFaceCover : Prop where
  /-- The surface `P` is an ideal triangle. -/
  isIdealTriangle : P.IsIdealTriangle
  /-- The projections are smooth. -/
  contMDiff : ∀ f, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (p f)
  /-- The projections preserve orientations. -/
  orientation : ∀ f, IsOrientationPreserving P.puncturedOrientation S.puncturedOrientation (p f)
  /-- The surface has the quotient topology. -/
  isQuotientMap : Topology.IsQuotientMap fun z : (_ : Fin T.numFaces) × P.punctured => p z.1 z.2
  /-- Only boundary points are identified. -/
  eq_or_mem_boundary : ∀ f g x y, p f x = p g y →
    (f = g ∧ x = y) ∨ ((x : P.carrier) ∈ P.boundary ∧ (y : P.carrier) ∈ P.boundary)
  /-- The sides of the triangle are carried to the sides of the face. -/
  bijOn : ∀ f j k, BijOn (p f) {x | (x : P.carrier) ∈ (U.edge (U.side j k)).inner}
    {y | (y : S.carrier) ∈ (T.edge (T.side f k)).inner}

variable (U) in
/-- The number of a side of a triangle on the edge `e`. -/
def sideIndex (e : Fin U.numEdges) : Fin 3 := (U.exists_side_eq e).choose.2

/-- In a triangle the side with the number of an edge is on this edge. -/
theorem side_sideIndex (hP : P.IsIdealTriangle) (j : Fin U.numFaces) (e : Fin U.numEdges) :
    U.side j (sideIndex U e) = e := by
  have hF := (hP.numFaces_eq_one_and_side_injective U).1
  obtain rfl : j = (U.exists_side_eq e).choose.1 := Fin.ext (by omega)
  exact (U.exists_side_eq e).choose_spec

namespace IsFaceCover

/-- A boundary point of a triangle is on a side. -/
theorem exists_mem_side (hP : P.IsIdealTriangle) (j : Fin U.numFaces) {x : P.punctured}
    (hx : (x : P.carrier) ∈ P.boundary) : ∃ k, (x : P.carrier) ∈ (U.edge (U.side j k)).inner := by
  obtain ⟨i, hi, -⟩ := U.exists_inner_subset_of_isPreconnected (singleton_nonempty (x : P.carrier))
    isPreconnected_singleton (singleton_subset_iff.2 hx) fun y hy => hy ▸ x.2
  exact ⟨sideIndex U i, (side_sideIndex hP j i).symm ▸ hi rfl⟩

/-- The points of a triangle over an edge are on the sides over this edge. -/
theorem exists_mem_side_of_mem_edge (h : IsFaceCover T U p) (j : Fin U.numFaces)
    {f : Fin T.numFaces} {x : P.punctured} {i : Fin T.numEdges}
    (hx : (p f x : S.carrier) ∈ (T.edge i).inner) :
    ∃ k, (x : P.carrier) ∈ (U.edge (U.side j k)).inner ∧ T.side f k = i := by
  have hb : (x : P.carrier) ∈ P.boundary := by
    obtain ⟨⟨g, k⟩, rfl⟩ := T.exists_side_eq i
    obtain ⟨y, hy, hyx⟩ := (h.bijOn g j k).surjOn hx
    have hyb := h.isIdealTriangle.edge_isBoundary U _ hy
    rcases h.eq_or_mem_boundary g f y x hyx with ⟨-, rfl⟩ | ⟨-, hxb⟩
    · exact hyb
    · exact hxb
  obtain ⟨k, hk⟩ := exists_mem_side h.isIdealTriangle j hb
  exact ⟨k, hk, by_contra fun hne => disjoint_left.1 (T.edge_disjoint hne)
    ((h.bijOn f j k).mapsTo hk) hx⟩

/-- Over an interior edge lie exactly two points of the triangles. -/
theorem ncard_fibre (h : IsFaceCover T U p) (j : Fin U.numFaces) {i : Fin T.numEdges}
    (hi : (T.edge i).IsInterior) {y : S.punctured} (hy : (y : S.carrier) ∈ (T.edge i).inner) :
    {x : (_ : Fin T.numFaces) × P.punctured | p x.1 x.2 = y}.ncard = 2 := by
  have hx : ∀ q : {q : Fin T.numFaces × Fin 3 // T.side q.1 q.2 = i}, ∃ x : P.punctured,
      (x : P.carrier) ∈ (U.edge (U.side j q.1.2)).inner ∧ p q.1.1 x = y := fun q =>
    (h.bijOn q.1.1 j q.1.2).surjOn (q.2.symm ▸ hy)
  choose x hx using hx
  rw [← T.ncard_interior i hi, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun q => ⟨⟨q.1.1, x q⟩, (hx q).2⟩) ⟨fun q r hqr => ?_,
    fun z => ?_⟩)).symm
  · have hqr' := congrArg Subtype.val hqr
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hqr'
    refine Subtype.ext (Prod.ext h1 ((h.isIdealTriangle.numFaces_eq_one_and_side_injective U).2 j
      (by_contra fun hne => disjoint_left.1 (U.edge_disjoint hne) (hx q).1
        (eq_of_heq h2 ▸ (hx r).1))))
  · obtain ⟨⟨f, w⟩, hw⟩ := z
    obtain ⟨k, hk, hki⟩ := h.exists_mem_side_of_mem_edge j (f := f) (x := w)
      (show (p f w : S.carrier) ∈ _ from hw.symm ▸ hy)
    refine ⟨⟨(f, k), hki⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))⟩
    exact (h.bijOn f j k).injOn (hx ⟨(f, k), hki⟩).1 hk ((hx ⟨(f, k), hki⟩).2.trans hw.symm)

/-- The surface as glued from copies of a triangle, one for each face. -/
def gluing (h : IsFaceCover T U p) : SurfaceGluing S where
  numPieces := T.numFaces
  piece _ := P
  numCuts := Nat.card {i : Fin T.numEdges // (T.edge i).IsInterior}
  cutArc c := T.edge (T.interiorEdge c)
  cutArc_isInterior c := (T.interiorEdge c).2
  cutArc_disjoint _ _ h := T.edge_disjoint fun e => h (T.interiorEdge.injective (Subtype.ext e))
  proj := p
  proj_contMDiff := h.contMDiff
  proj_orientation := h.orientation
  isQuotientMap := h.isQuotientMap
  injective_off_cut := by
    rintro ⟨f, x⟩ ⟨g, y⟩ e hc
    have hF := (h.isIdealTriangle.numFaces_eq_one_and_side_injective U).1
    let j : Fin U.numFaces := ⟨0, by omega⟩
    rcases h.eq_or_mem_boundary f g x y e with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rfl
    obtain ⟨k, hk⟩ := exists_mem_side (U := U) h.isIdealTriangle j hx
    have hxe := (h.bijOn f j k).mapsTo hk
    obtain ⟨l, hl, hlk⟩ := h.exists_mem_side_of_mem_edge j (f := g) (x := y)
      (show (p g y : S.carrier) ∈ _ from e ▸ hxe)
    have hb : (T.edge (T.side f k)).IsBoundary := by
      refine (T.edge _).isInterior_or_isBoundary.resolve_left fun hi => ?_
      refine hc (T.interiorEdge.symm ⟨_, hi⟩) ?_
      rw [Equiv.apply_symm_apply]
      exact hxe
    obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 (T.ncard_boundary _ hb)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
      ((hr.subset (show (g, l) ∈ _ from hlk)).trans (hr.subset (show (f, k) ∈ _ from rfl)).symm :
        (g, l) = (f, k))
    exact congrArg _ ((h.bijOn g j l).injOn hk hl e)
  fibre_cut := by
    rintro y ⟨c, hy⟩
    have hF := (h.isIdealTriangle.numFaces_eq_one_and_side_injective U).1
    let j : Fin U.numFaces := ⟨0, by omega⟩
    refine ⟨h.ncard_fibre j (T.interiorEdge c).2 hy, ?_⟩
    rintro ⟨f, x⟩ hx
    obtain ⟨k, hk, -⟩ := h.exists_mem_side_of_mem_edge j (f := f) (x := x)
      (show (p f x : S.carrier) ∈ _ from hx.symm ▸ hy)
    exact h.isIdealTriangle.edge_isBoundary U _ hk

/-- The triangulation of the triangle and that of the surface match. -/
theorem isCompatible_gluing (h : IsFaceCover T U p) :
    h.gluing.IsCompatible T (fun _ => U) fun f e => T.side f (sideIndex U e) := by
  obtain ⟨hF, hinj⟩ := h.isIdealTriangle.numFaces_eq_one_and_side_injective U
  let j : Fin U.numFaces := ⟨0, by omega⟩
  refine ⟨fun f e => ?_, fun i => ?_, fun c => ⟨_, rfl⟩⟩
  · have hb := (h.bijOn f j (sideIndex U e)).image_eq
    rw [side_sideIndex h.isIdealTriangle] at hb
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hb.subset (mem_image_of_mem _ hx)
    · intro hy
      have hm : y ∉ S.marked := by
        obtain ⟨t, ht, rfl⟩ := hy
        exact (T.edge _).notMem_marked t ht
      obtain ⟨x, hx, hxy⟩ := hb.superset (show (⟨y, hm⟩ : S.punctured) ∈ _ from hy)
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
  · obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
    exact ⟨f, U.side j k, congrArg _ (hinj j (side_sideIndex h.isIdealTriangle j _))⟩

end IsFaceCover

end Links5

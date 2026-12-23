import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FacePiece
import Canon.Other.Proofs.Manifold.Surface.Cutting

/-!
# A triangulated surface as glued from its faces

An ideally triangulated surface is obtained from one disc with three marked points for each face
by gluing in pairs the sides that lie over interior edges.

## Main declarations

* `Canon.IdealTriangulation.faceGluing`
* `Canon.IdealTriangulation.isCompatible_faceGluing`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon

open SmoothDisc

/-- The disc with three marked points is an ideal triangle. -/
lemma isIdealTriangle_trianglePoints : (discSurface trianglePoints).IsIdealTriangle := by
  classical
  refine ⟨⟨toClosedBall⟩,
    fun z hz => discSurface.mem_boundary_iff.2 ((norm_eq_one_iff _).2 ?_), ?_⟩
  · rcases mem_trianglePoints.1 hz with h | h | h <;> simp [h]
  · show trianglePoints.card = 3
    rw [trianglePoints, Finset.card_eq_three]
    refine ⟨point (-1) 0, point 1 0, point 0 1, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩ <;>
      have := congrArg (fun w : SmoothDisc => w.val 0) h <;> norm_num at this

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A chosen projection of the disc with three marked points onto a face. -/
def facePiece (f : Fin T.numFaces) : (discSurface trianglePoints).carrier → S.carrier :=
  (T.exists_facePiece f fun m => (T.exists_halfBand (f, m)).some).choose

/-- The defining properties of the chosen projection. -/
lemma facePiece_spec (f : Fin T.numFaces) :
    Continuous (T.facePiece f) ∧ range (T.facePiece f) = T.face f '' stdTriangle ∧
      (∀ z, T.facePiece f z ∈ S.marked ↔ z ∈ (discSurface trianglePoints).marked) ∧
      (∀ z, z ∉ (discSurface trianglePoints).marked →
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (T.facePiece f) z ∧
        PreservesOrientationAt (discSurface trianglePoints).orientation S.orientation
          (T.facePiece f) z) ∧
      BijOn (T.facePiece f) (discSurface trianglePoints).interior (T.openFace f) ∧
      ∀ k, BijOn (T.facePiece f) (triangleEdge k).inner (T.edge (T.side f k)).inner :=
  (T.exists_facePiece f fun m => (T.exists_halfBand (f, m)).some).choose_spec

/-- An unmarked point of the triangle is inside or on a side. -/
lemma mem_interior_or_mem_triangleEdge {z : (discSurface trianglePoints).carrier}
    (hz : z ∉ (discSurface trianglePoints).marked) :
    z ∈ (discSurface trianglePoints).interior ∨ ∃ k, z ∈ (triangleEdge k).inner := by
  refine or_iff_not_imp_left.2 fun hi => ?_
  obtain ⟨k, hk⟩ := exists_mem_triangleSide
    ((SmoothDisc.norm_val_le z).eq_of_not_lt (discSurface.mem_interior_iff.not.1 hi)) hz
  exact ⟨k, (inner_triangleEdge k).symm ▸ hk⟩

/-- A point of the triangle over a point of an edge is on a side over that edge. -/
lemma exists_mem_triangleEdge_of_facePiece_mem_inner {f : Fin T.numFaces} {i : Fin T.numEdges}
    {z : (discSurface trianglePoints).carrier} (h : T.facePiece f z ∈ (T.edge i).inner) :
    ∃ k, z ∈ (triangleEdge k).inner ∧ T.side f k = i := by
  obtain ⟨-, -, hmk, -, hin, hed⟩ := T.facePiece_spec f
  have hm : z ∉ (discSurface trianglePoints).marked := fun hz => by
    obtain ⟨t, ht, e⟩ := h
    exact (T.edge i).notMem_marked t ht (e ▸ (hmk z).2 hz)
  rcases mem_interior_or_mem_triangleEdge hm with hi | ⟨k, hk⟩
  · exact (disjoint_left.1 (T.edge_face_disjoint i f) h (hin.mapsTo hi)).elim
  · exact ⟨k, hk, by_contra fun hne => disjoint_left.1 (T.edge_disjoint hne)
      ((hed k).mapsTo hk) h⟩

/-- Over an interior edge lie exactly two points of the triangles, both on sides. -/
lemma ncard_fibre_facePiece {i : Fin T.numEdges} (hi : (T.edge i).IsInterior) {y : S.punctured}
    (hy : (y : S.carrier) ∈ (T.edge i).inner) :
    {x : (Σ _ : Fin T.numFaces, (discSurface trianglePoints).punctured) |
      T.facePiece x.1 x.2 = (y : S.carrier)}.ncard = 2 := by
  have hpre : ∀ p : Fin T.numFaces × Fin 3, ∃ z : (discSurface trianglePoints).punctured,
      T.side p.1 p.2 = i → (z : (discSurface trianglePoints).carrier) ∈ (triangleEdge p.2).inner ∧
        T.facePiece p.1 z = (y : S.carrier) := fun p => by
    by_cases hp : T.side p.1 p.2 = i
    · obtain ⟨-, -, hmk, -, -, hed⟩ := T.facePiece_spec p.1
      obtain ⟨z, hz, e⟩ := (hed p.2).surjOn (hp.symm ▸ hy)
      exact ⟨⟨z, fun hm => y.2 (e ▸ (hmk z).2 hm)⟩, fun _ => ⟨hz, e⟩⟩
    · exact ⟨⟨triangleEdge 0 (1 / 2), (triangleEdge 0).notMem_marked _ (by norm_num)⟩,
        fun h => (hp h).elim⟩
  choose z hz using hpre
  set A := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i}
  set φ : Fin T.numFaces × Fin 3 → (Σ _ : Fin T.numFaces, (discSurface trianglePoints).punctured) :=
    fun p => ⟨p.1, z p⟩
  have hφ : InjOn φ A := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    refine Prod.ext h1 (by_contra fun hne => ?_)
    exact (triangleTriangulation.edge_disjoint hne).notMem_of_mem_left (hz p hp).1
      (eq_of_heq h2 ▸ (hz q hq).1)
  rw [← T.ncard_interior i hi, ← hφ.ncard_image]
  congr 1
  ext ⟨f, w⟩
  constructor
  · intro hw
    obtain ⟨k, hk, hki⟩ := T.exists_mem_triangleEdge_of_facePiece_mem_inner (z := w.1)
      (show T.facePiece f w ∈ (T.edge i).inner from hw.symm ▸ hy)
    refine ⟨(f, k), hki, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    exact ((T.facePiece_spec f).2.2.2.2.2 k).injOn (hz (f, k) hki).1 hk
      ((hz (f, k) hki).2.trans hw.symm)
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hpe
    exact eq_of_heq h2 ▸ (hz p hp).2

/-- The interior edges, numbered. -/
def interiorEdge : Fin (Nat.card {i : Fin T.numEdges // (T.edge i).IsInterior}) ≃
    {i : Fin T.numEdges // (T.edge i).IsInterior} :=
  (Finite.equivFin _).symm

/-- The surface glued from one triangle for each face along its interior edges. -/
def faceGluing : SurfaceGluing S where
  numPieces := T.numFaces
  piece _ := discSurface trianglePoints
  numCuts := Nat.card {i : Fin T.numEdges // (T.edge i).IsInterior}
  cutArc c := T.edge (T.interiorEdge c)
  cutArc_isInterior c := (T.interiorEdge c).2
  cutArc_disjoint _ _ h := T.edge_disjoint fun e => h (T.interiorEdge.injective (Subtype.ext e))
  proj f := MarkedSurface.puncturedMap (f := T.facePiece f) (T.facePiece_spec f).2.2.1
  proj_contMDiff f := MarkedSurface.contMDiff_puncturedMap _
    fun z hz => ((T.facePiece_spec f).2.2.2.1 z hz).1
  proj_orientation f := MarkedSurface.isOrientationPreserving_puncturedMap _
    (fun z hz => ((T.facePiece_spec f).2.2.2.1 z hz).1)
    fun z hz => ((T.facePiece_spec f).2.2.2.1 z hz).2
  isQuotientMap := by
    set P := fun f => MarkedSurface.puncturedMap (f := T.facePiece f) (T.facePiece_spec f).2.2.1
    have hclosed : IsClosedMap
        fun z : (Σ _ : Fin T.numFaces, (discSurface trianglePoints).punctured) => P z.1 z.2 :=
      fun C hC => by
        rw [show (fun z : (Σ _ : Fin T.numFaces, (discSurface trianglePoints).punctured) =>
            P z.1 z.2) '' C = ⋃ k, P k '' ((fun z => ⟨k, z⟩) ⁻¹' C) by
          ext y; simp [Sigma.exists]]
        exact isClosed_iUnion_of_finite fun k => MarkedSurface.isClosedMap_puncturedMap _
          (T.facePiece_spec k).1 _ (hC.preimage continuous_sigmaMk)
    refine hclosed.isQuotientMap (continuous_sigma fun k => (MarkedSurface.contMDiff_puncturedMap
      (T.facePiece_spec k).2.2.1 fun z hz => ((T.facePiece_spec k).2.2.2.1 z hz).1).continuous)
      fun y => ?_
    obtain ⟨f, u, hu, hue⟩ := (T.mem_marked_or_exists_face y).resolve_left y.2
    obtain ⟨z, hz⟩ := (T.facePiece_spec f).2.1.superset ⟨u, hu, hue⟩
    exact ⟨⟨f, z, fun h => y.2 (hz ▸ ((T.facePiece_spec f).2.2.1 z).2 h)⟩, Subtype.ext hz⟩
  injective_off_cut := by
    rintro ⟨f, z⟩ ⟨g, w⟩ h hc
    have e : T.facePiece f z = T.facePiece g w := congrArg Subtype.val h
    obtain ⟨-, -, -, -, hinf, hedf⟩ := T.facePiece_spec f
    obtain ⟨-, -, -, -, hing, hedg⟩ := T.facePiece_spec g
    rcases mem_interior_or_mem_triangleEdge z.2 with hz | ⟨k, hk⟩
    · rcases mem_interior_or_mem_triangleEdge w.2 with hw | ⟨j, hj⟩
      · obtain rfl : f = g := by_contra fun hne => disjoint_left.1 (T.face_disjoint hne)
          (hinf.mapsTo hz) (e ▸ hing.mapsTo hw)
        exact congrArg _ (Subtype.ext (hinf.injOn hz hw e))
      · exact (disjoint_left.1 (T.edge_face_disjoint _ f) ((hedg j).mapsTo hj)
          (e ▸ hinf.mapsTo hz)).elim
    · obtain ⟨j, hj, hji⟩ := T.exists_mem_triangleEdge_of_facePiece_mem_inner (z := w.1)
        (e ▸ (hedf k).mapsTo hk)
      have hb : (T.edge (T.side f k)).IsBoundary := by
        refine (T.edge _).isInterior_or_isBoundary.resolve_left fun hi => ?_
        refine hc (T.interiorEdge.symm ⟨_, hi⟩) ?_
        rw [Equiv.apply_symm_apply]
        exact (hedf k).mapsTo hk
      obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 (T.ncard_boundary _ hb)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
        ((hr.subset (show (g, j) ∈ _ from hji)).trans (hr.subset (show (f, k) ∈ _ from rfl)).symm :
          (g, j) = (f, k))
      exact congrArg _ (Subtype.ext ((hedf _).injOn hk hj e))
  fibre_cut := by
    rintro y ⟨c, hy⟩
    refine ⟨?_, fun x hx => ?_⟩
    · refine (congrArg Set.ncard (Set.ext fun x => ?_)).trans
        (T.ncard_fibre_facePiece (T.interiorEdge c).2 hy)
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · have e : T.facePiece x.1 x.2 = (y : S.carrier) := congrArg Subtype.val hx
      obtain ⟨k, hk, -⟩ := T.exists_mem_triangleEdge_of_facePiece_mem_inner (z := x.2.1)
        (show T.facePiece x.1 x.2 ∈ (T.edge (T.interiorEdge c)).inner from e.symm ▸ hy)
      exact triangleEdge_isBoundary k hk

/-- The edge of the surface under each side of each triangle of `faceGluing`. -/
def faceGluingEdge (f : Fin T.faceGluing.numPieces) :
    Fin triangleTriangulation.numEdges → Fin T.numEdges :=
  T.side f

/-- Each piece of `faceGluing` is an ideal triangle. -/
lemma isIdealTriangle_faceGluing (k : Fin T.faceGluing.numPieces) :
    (T.faceGluing.piece k).IsIdealTriangle :=
  isIdealTriangle_trianglePoints

/-- The standard triangulations of the pieces of `faceGluing` assemble to the triangulation. -/
theorem isCompatible_faceGluing :
    T.faceGluing.IsCompatible T (fun _ => triangleTriangulation) T.faceGluingEdge := by
  refine ⟨fun f k => ?_, fun i => ?_, fun c => ⟨_, rfl⟩⟩
  · have hed := (T.facePiece_spec f).2.2.2.2.2 k
    refine Eq.trans ?_ hed.image_eq
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, fun hm => ?_⟩, hz, rfl⟩
      obtain ⟨t, ht, e⟩ := hz
      exact (triangleEdge k).notMem_marked t ht (e ▸ hm)
  · obtain ⟨⟨f, k⟩, h⟩ := T.exists_side_eq i
    exact ⟨f, k, h⟩

end IdealTriangulation

end Canon

end

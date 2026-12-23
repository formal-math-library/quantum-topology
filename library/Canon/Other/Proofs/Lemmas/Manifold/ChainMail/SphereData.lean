import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.OrientationBridge
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.OrientedCells
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# The spheres along which the pieces of a chain mail surgery are glued

Three pieces are glued: the triangulated manifold, its reverse and the three-sphere into which the
dual handlebody is placed. The first two meet at the cells of the vertices, the last two at the
cells of the tetrahedra.

## Main definitions

* `Canon.ChainMail.Placement.cellMap`: a disc inside the dual handlebody, placed in space;
* `Canon.ChainMail.CellDiscs`: discs of the cells with the orientations that the gluing asks for;
* `Canon.ChainMail.CellDiscs.sphereData`: the data of the gluing.

## Main results

* `Canon.ChainMail.nonempty_cellDiscs`: an oriented triangulation has such discs;
* `Canon.ChainMail.CellDiscs.mem_exterior_zero`, `mem_exterior_one`, `mem_exterior_two`: the pieces
  without the open balls, read as complements of the open cells.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An open embedding carries the open ball to the interior of the image of the closed one. -/
theorem image_ball_eq_interior {X : Type*} [TopologicalSpace X] {d : E → X}
    (hd : IsOpenEmbedding d) : d '' ball 0 1 = interior (d '' closedBall 0 1) := by
  refine Subset.antisymm (interior_maximal (image_mono ball_subset_closedBall)
    (hd.isOpenMap _ isOpen_ball)) fun x hx => ?_
  obtain ⟨z, -, rfl⟩ := interior_subset hx
  refine mem_image_of_mem d ?_
  rw [← interior_closedBall (0 : E) one_ne_zero]
  refine interior_maximal (fun w hw => ?_) (isOpen_interior.preimage hd.continuous) hx
  obtain ⟨u, hu, e⟩ := interior_subset (show d w ∈ interior (d '' closedBall 0 1) from hw)
  exact hd.injective e ▸ hu

/-- Following a map reversing the orientation of space by the inverse stereographic projection
gives one reversing that of the three-sphere. -/
theorem isTopologicallyOrientationPreserving_toSphereThree_comp {f : E → E}
    (hf : IsTopologicallyOrientationPreserving (standardOrientation 3) (-standardOrientation 3) f)
    (hi : Injective f) :
    IsTopologicallyOrientationPreserving (standardOrientation 3) (-ManifoldOrientation.sphere 3)
      (toSphereThree ∘ f) := by
  have hs : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree
  exact isTopologicallyOrientationPreserving_iff_forall_at.2
    ⟨hs.1.comp hf.1, fun x => (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ
      (mem_univ x) hf.1.continuousOn hi.injOn isOpen_univ (mem_univ _) hs.1.continuousOn
      toSphereThree_injective.injOn (hf.at x)).2 (hs.at (f x)).neg⟩

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {L : SpatialFramedLink}

/-- A disc in the dual handlebody, placed in space. -/
def Placement.cellMap (P : Placement T L) (d : E → Space T)
    (hd : ∀ z, d z ∈ lowSet T (2 / 3)) (z : E) : E :=
  P.map ⟨d z, hd z⟩

theorem Placement.injective_cellMap (P : Placement T L) {d : E → Space T}
    (hd : ∀ z, d z ∈ lowSet T (2 / 3)) (hi : Injective d) : Injective (P.cellMap d hd) :=
  fun _ _ e => hi (congrArg Subtype.val (P.injective e))

theorem Placement.continuous_cellMap (P : Placement T L) {d : E → Space T}
    (hd : ∀ z, d z ∈ lowSet T (2 / 3)) (hc : Continuous d) : Continuous (P.cellMap d hd) :=
  P.map.continuous.comp (hc.subtype_mk _)

/-- A placed disc is an open embedding of space. -/
theorem Placement.isOpenEmbedding_cellMap (P : Placement T L) {d : E → Space T}
    (hd : ∀ z, d z ∈ lowSet T (2 / 3)) (he : IsOpenEmbedding d) :
    IsOpenEmbedding (P.cellMap d hd) := by
  obtain ⟨e, hes, hef⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (fun y : E => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y : E => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    isOpen_univ (P.continuous_cellMap hd he.continuous).continuousOn
    (P.injective_cellMap hd he.injective).injOn
  exact hef ▸ e.isOpenEmbedding hes

/-- A placed disc is an open embedding into the three-sphere. -/
theorem Placement.isOpenEmbedding_toSphereThree_cellMap (P : Placement T L) {d : E → Space T}
    (hd : ∀ z, d z ∈ lowSet T (2 / 3)) (he : IsOpenEmbedding d) :
    IsOpenEmbedding (toSphereThree ∘ P.cellMap d hd) := by
  obtain ⟨e, hes, hef⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (fun y : E => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y : SphereThree => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    isOpen_univ contMDiff_toSphereThree.continuous.continuousOn toSphereThree_injective.injOn
  exact (hef ▸ e.isOpenEmbedding hes).comp (P.isOpenEmbedding_cellMap hd he)

/-- The image of a placed disc is that of the disc. -/
theorem Placement.image_cellMap (P : Placement T L) {d : E → Space T}
    (hd : ∀ z, d z ∈ lowSet T (2 / 3)) (s : Set E) :
    P.cellMap d hd '' s = P.map '' {x | x.1 ∈ d '' s} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨d z, hd z⟩, mem_image_of_mem d hz, rfl⟩
  · rintro ⟨x, ⟨z, hz, e⟩, rfl⟩
    exact ⟨z, hz, congrArg P.map (Subtype.ext e)⟩

/-- Discs of the cells of a triangulated manifold, oriented for gluing the manifold to its reverse
along those of the vertices and the reverse to the sphere along those of the tetrahedra. -/
structure CellDiscs (P : Placement T L) (M : ClosedOrientedManifold 3)
    (h : Space T ≃ₜ M.carrier) where
  /-- The disc of a vertex. -/
  vertex : Fin n → E → Space T
  /-- The disc of a tetrahedron. -/
  tet : T.Simplex 3 → E → Space T
  isOpenEmbedding_vertex : ∀ v, IsOpenEmbedding (vertex v)
  isOpenEmbedding_tet : ∀ t, IsOpenEmbedding (tet t)
  image_vertex : ∀ v, vertex v '' closedBall 0 1 = vertexCell T v
  image_tet : ∀ t, tet t '' closedBall 0 1 = tetCell T t
  tet_mem : ∀ t z, tet t z ∈ lowSet T (2 / 3)
  vertex_preserving : ∀ v, IsTopologicallyOrientationPreserving (standardOrientation 3)
    M.orientation (h ∘ vertex v)
  tet_reversing : ∀ t, IsTopologicallyOrientationPreserving (standardOrientation 3)
    (-M.orientation) (h ∘ tet t)
  tet_reversing_space : ∀ t, IsTopologicallyOrientationPreserving (standardOrientation 3)
    (-standardOrientation 3) (P.cellMap (tet t) (tet_mem t))

/-- Where `0`-handles can be straightened, an oriented triangulation of a connected manifold has
discs of the cells with the orientations that the gluing asks for. -/
theorem nonempty_cellDiscs (H : Smoothing.HandleStraightens 0) (P : Placement T L)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (h : Space T ≃ₜ M.carrier)
    (hT : T.IsOrientedTriangulation h M.orientation) : Nonempty (CellDiscs P M h) := by
  choose dv hdv hv _ using exists_vertexDiscs H M.orientation h
  choose dt hdt _ ht using exists_tetDiscs H M.orientation h
  exact ⟨{
    vertex := fun v => dv v true
    tet := fun t => dt t false
    isOpenEmbedding_vertex := fun v => (hdv v true).1
    isOpenEmbedding_tet := fun t => (hdt t false).1
    image_vertex := fun v => (hdv v true).2.1
    image_tet := fun t => (hdt t false).2.1
    tet_mem := fun t z => ((hdt t false).2.2 z).1
    vertex_preserving := hv
    tet_reversing := ht
    tet_reversing_space := fun t => (P.isTopologicallyOrientationPreserving_disc H hT
      (hdt t false).1 (fun z => ((hdt t false).2.2 z).1)
      ((hdt t false).2.1.symm.subset.trans (image_subset_range _ _))).2 (ht t) }⟩

namespace CellDiscs

variable {P : Placement T L} {M : ClosedOrientedManifold 3} {h : Space T ≃ₜ M.carrier}
  (C : CellDiscs P M h)

/-- The disc of a tetrahedron in the sphere. -/
def sphereDisc (t : T.Simplex 3) : E → SphereThree :=
  toSphereThree ∘ P.cellMap (C.tet t) (C.tet_mem t)

theorem isOpenEmbedding_sphereDisc (t : T.Simplex 3) : IsOpenEmbedding (C.sphereDisc t) :=
  P.isOpenEmbedding_toSphereThree_cellMap (C.tet_mem t) (C.isOpenEmbedding_tet t)

theorem sphereDisc_reversing (t : T.Simplex 3) :
    IsTopologicallyOrientationPreserving (standardOrientation 3)
      (-ManifoldOrientation.sphere 3) (C.sphereDisc t) :=
  isTopologicallyOrientationPreserving_toSphereThree_comp (C.tet_reversing_space t)
    (P.injective_cellMap _ (C.isOpenEmbedding_tet t).injective)

/-- The data of the gluing: the manifold, its reverse and the sphere. -/
@[simps piece]
def sphereData : SphereGluingData (Fin 3) (Fin n ⊕ T.Simplex 3) where
  part := ![M, M.reverse, orientedSphereThree]
  piece s b := match s, b with
    | .inl _, true => 0
    | .inl _, false => 1
    | .inr _, true => 1
    | .inr _, false => 2
  disc
    | .inl v, true => h ∘ C.vertex v
    | .inl v, false => h ∘ C.vertex v
    | .inr t, true => h ∘ C.tet t
    | .inr t, false => C.sphereDisc t
  isOpenEmbedding
    | .inl v, true => h.isOpenEmbedding.comp (C.isOpenEmbedding_vertex v)
    | .inl v, false => h.isOpenEmbedding.comp (C.isOpenEmbedding_vertex v)
    | .inr t, true => h.isOpenEmbedding.comp (C.isOpenEmbedding_tet t)
    | .inr t, false => C.isOpenEmbedding_sphereDisc t
  orientation_true
    | .inl v => C.vertex_preserving v
    | .inr t => C.tet_reversing t
  orientation_false
    | .inl v => (neg_neg M.orientation).symm ▸ C.vertex_preserving v
    | .inr t => C.sphereDisc_reversing t
  disjoint := by
    have hM : ∀ {d d' : E → Space T},
        Disjoint (d '' closedBall 0 1) (d' '' closedBall 0 1) →
        Disjoint (h ∘ d '' closedBall 0 1) (h ∘ d' '' closedBall 0 1) := fun hd => by
      rw [image_comp, image_comp]
      exact (disjoint_image_iff h.injective).2 hd
    have hS : ∀ {t t' : T.Simplex 3}, t ≠ t' →
        Disjoint (C.sphereDisc t '' closedBall 0 1) (C.sphereDisc t' '' closedBall 0 1) := by
      intro t t' ht
      rw [sphereDisc, sphereDisc, image_comp, image_comp,
        disjoint_image_iff toSphereThree_injective, P.image_cellMap, P.image_cellMap,
        disjoint_image_iff P.injective, C.image_tet, C.image_tet]
      exact (disjoint_tetCell ht).preimage Subtype.val
    rintro ⟨s, b⟩ ⟨s', b'⟩ hne
    rcases s with v | t <;> rcases b <;> rcases s' with v' | t' <;> rcases b' <;>
      dsimp only <;>
      first
      | (refine disjoint_left.2 fun z hz hz' => ?_
         obtain ⟨x, -, rfl⟩ := hz
         obtain ⟨y, -, hy⟩ := hz'
         replace hy := congrArg Sigma.fst hy
         simp at hy
         done)
      | (refine (disjoint_image_iff sigma_mk_injective).2 ?_
         first
         | exact hS fun e => hne (by rw [e])
         | (refine hM ?_
            simp only [C.image_vertex, C.image_tet]
            first
            | exact disjoint_vertexCell fun e => hne (by rw [e])
            | exact disjoint_vertexCell_tetCell _ _
            | exact (disjoint_vertexCell_tetCell _ _).symm
            | exact disjoint_tetCell fun e => hne (by rw [e])))

/-- The first piece without the open balls lacks the open cells of the vertices. -/
theorem mem_exterior_zero (x : M.carrier) :
    (⟨0, x⟩ : C.sphereData.Parts) ∈ C.sphereData.exterior ↔
      ∀ v, h.symm x ∉ interior (vertexCell T v) := by
  simp only [SphereGluingData.exterior, mem_compl_iff, mem_iUnion, not_exists, Sum.forall,
    Bool.forall_bool, ← C.image_vertex, ← image_ball_eq_interior (C.isOpenEmbedding_vertex _)]
  constructor
  · rintro ⟨hv, -⟩ v ⟨z, hz, e⟩
    exact (hv v).2 ⟨z, hz, congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 0)
      (show h (C.vertex v z) = x by rw [e, h.apply_symm_apply])⟩
  · intro hx
    refine ⟨fun v => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz, e⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])
    · have e' : h (C.vertex v z) = x := eq_of_heq (Sigma.mk.inj e).2
      exact hx v ⟨z, hz, by rw [← e', h.symm_apply_apply]⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])

/-- The second piece without the open balls lacks the open cells of the vertices and of the
tetrahedra. -/
theorem mem_exterior_one (x : M.carrier) :
    (⟨1, x⟩ : C.sphereData.Parts) ∈ C.sphereData.exterior ↔
      (∀ v, h.symm x ∉ interior (vertexCell T v)) ∧
        ∀ t, h.symm x ∉ interior (tetCell T t) := by
  simp only [SphereGluingData.exterior, mem_compl_iff, mem_iUnion, not_exists, Sum.forall,
    Bool.forall_bool, ← C.image_vertex, ← C.image_tet,
    ← image_ball_eq_interior (C.isOpenEmbedding_vertex _),
    ← image_ball_eq_interior (C.isOpenEmbedding_tet _)]
  constructor
  · rintro ⟨hv, ht⟩
    constructor
    · rintro v ⟨z, hz, e⟩
      exact (hv v).1 ⟨z, hz, congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 1)
        (show h (C.vertex v z) = x by rw [e, h.apply_symm_apply])⟩
    · rintro t ⟨z, hz, e⟩
      exact (ht t).2 ⟨z, hz, congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 1)
        (show h (C.tet t z) = x by rw [e, h.apply_symm_apply])⟩
  · rintro ⟨hxv, hxt⟩
    refine ⟨fun v => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz, e⟩
    · have e' : h (C.vertex v z) = x := eq_of_heq (Sigma.mk.inj e).2
      exact hxv v ⟨z, hz, by rw [← e', h.symm_apply_apply]⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])
    · have e' : h (C.tet t z) = x := eq_of_heq (Sigma.mk.inj e).2
      exact hxt t ⟨z, hz, by rw [← e', h.symm_apply_apply]⟩

/-- The sphere without the open balls lacks the placed open cells of the tetrahedra. -/
theorem mem_exterior_two (q : SphereThree) :
    (⟨2, q⟩ : C.sphereData.Parts) ∈ C.sphereData.exterior ↔
      ∀ t, q ∉ toSphereThree '' (P.map '' {x | x.1 ∈ interior (tetCell T t)}) := by
  simp only [SphereGluingData.exterior, mem_compl_iff, mem_iUnion, not_exists, Sum.forall,
    Bool.forall_bool, ← C.image_tet, ← image_ball_eq_interior (C.isOpenEmbedding_tet _),
    ← P.image_cellMap (C.tet_mem _), ← image_comp]
  constructor
  · rintro ⟨-, ht⟩ t ⟨z, hz, e⟩
    exact (ht t).1 ⟨z, hz,
      congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 2) e⟩
  · intro hx
    refine ⟨fun v => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz, e⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])
    · exact hx t ⟨z, hz, eq_of_heq (Sigma.mk.inj e).2⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn])

end CellDiscs

end Canon.ChainMail

end

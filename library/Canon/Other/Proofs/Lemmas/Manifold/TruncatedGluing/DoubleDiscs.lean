import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoublePieces

/-!
# The spheres along which a double and the sphere are glued

A double made of two copies of a cut-off complex and the three-sphere into which the dual
handlebody is placed are glued along spheres. The double meets itself at the cells of the vertices
that are not ideal, and its second copy meets the sphere at the cells of the tetrahedra.

## Main definitions

* `Canon.TruncatedGluing.DoubleDiscs`: discs of these cells with the orientations of the gluing;
* `Canon.TruncatedGluing.DoubleDiscs.sphereData`: the data of the gluing.

## Main results

* `Canon.TruncatedGluing.IsDoubleCopies.right_disc`: a disc has opposite senses in the two copies.
-/

open Set Metric Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TruncatedGluing

open ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace IsDoubleCopies

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} {I : Set V}
  {D : ClosedOrientedManifold 3} {h h' : ChainMail.Space T → D.carrier}

/-- A disc off the ideal cells is seen by the two copies with opposite senses. -/
theorem right_disc (hd : IsDoubleCopies T I D h h') {d : E → ChainMail.Space T}
    (hde : IsOpenEmbedding d) (hmem : ∀ z, d z ∈ offIdeal T I)
    {o : ManifoldOrientation (𝓡 3) D.carrier}
    (hor : IsTopologicallyOrientationPreserving (standardOrientation 3) o (h ∘ d))
    (ho : o = D.orientation ∨ o = -D.orientation) :
    IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (h' ∘ d) := by
  have : Nonempty (ChainMail.Space T) := ⟨d 0⟩
  set g := invFunOn h (offIdeal T I)
  have hsub := offIdeal_subset_cutSpace (T := T) (I := I)
  have hg : LeftInvOn g h (offIdeal T I) := (hd.injOn_left.mono hsub).leftInvOn_invFunOn
  have hU : IsOpen (h '' offIdeal T I) := hd.image_offIdeal ▸
    (isClosed_cutSpace.isCompact.image_of_continuousOn
      hd.continuousOn_right).isClosed.isOpen_compl
  have hgc : ContinuousOn g (h '' offIdeal T I) :=
    ((continuousOn_invFunOn isClosed_cutSpace.isCompact hd.continuousOn_left hd.injOn_left).mono
      (image_mono hsub)).congr (by
        rintro _ ⟨z, hz, rfl⟩
        rw [hg hz, hd.injOn_left.leftInvOn_invFunOn (hsub hz)])
  have hmap : MapsTo g (h '' offIdeal T I) (offIdeal T I) := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hg hz]
  have hc : ∀ {k : ChainMail.Space T → D.carrier}, ContinuousOn k (cutSpace T I) →
      Continuous (k ∘ d) := fun hk =>
    hk.comp_continuous hde.continuous fun z => hsub (hmem z)
  refine isTopologicallyOrientationPreserving_iff_forall_at.2
    ⟨hc hd.continuousOn_right, fun z => ?_⟩
  have hrev : IsTopologicallyOrientationPreservingAt o (-o) (h' ∘ g) (h (d z)) := by
    rcases ho with rfl | rfl
    · exact hd.reversing g hg _ (hmem z)
    · exact (hd.reversing g hg _ (hmem z)).neg
  refine ((isTopologicallyOrientationPreservingAt_comp_iff (g := h' ∘ g) isOpen_univ (mem_univ z)
    (hc hd.continuousOn_left).continuousOn
    (fun u _ v _ e => hde.injective (hd.injOn_left (hsub (hmem u)) (hsub (hmem v)) e))
    hU (mem_image_of_mem h (hmem z))
    ((hd.continuousOn_right.mono hsub).comp hgc hmap)
    ((hd.injOn_right.mono hsub).comp (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
      rw [hg hu, hg hv] at e
      rw [e]) hmap) (hor.at z)).2 hrev).congr (Eventually.of_forall fun w => ?_)
  show h' (g (h (d w))) = h' (d w)
  rw [hg (hmem w)]

end IsDoubleCopies

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {L : SpatialFramedLink}

/-- Discs of the cells of the vertices that are not ideal and of the tetrahedra, the first
preserving and the second reversing orientation in the first copy and in space. -/
structure DoubleDiscs (P : Placement T L) (I : Set (Fin n)) (D : ClosedOrientedManifold 3)
    (h : ChainMail.Space T → D.carrier) where
  /-- The disc of a vertex that is not ideal. -/
  vertex : {v : Fin n // v ∉ I} → E → ChainMail.Space T
  /-- The disc of a tetrahedron. -/
  tet : T.Simplex 3 → E → ChainMail.Space T
  isOpenEmbedding_vertex : ∀ v, IsOpenEmbedding (vertex v)
  isOpenEmbedding_tet : ∀ t, IsOpenEmbedding (tet t)
  image_vertex : ∀ v, vertex v '' closedBall 0 1 = vertexCell T v.1
  image_tet : ∀ t, tet t '' closedBall 0 1 = tetCell T t
  vertex_mem : ∀ v z, vertex v z ∈ offIdeal T I
  tet_mem : ∀ t z, tet t z ∈ lowSet T (2 / 3)
  tet_mem_offIdeal : ∀ t z, tet t z ∈ offIdeal T I
  vertex_preserving : ∀ v, IsTopologicallyOrientationPreserving (standardOrientation 3)
    D.orientation (h ∘ vertex v)
  tet_reversing : ∀ t, IsTopologicallyOrientationPreserving (standardOrientation 3)
    (-D.orientation) (h ∘ tet t)
  tet_reversing_space : ∀ t, IsTopologicallyOrientationPreserving (standardOrientation 3)
    (-standardOrientation 3) (P.cellMap (tet t) (tet_mem t))

namespace DoubleDiscs

variable {P : Placement T L} {I : Set (Fin n)} {D : ClosedOrientedManifold 3}
  {h h' : ChainMail.Space T → D.carrier} (C : DoubleDiscs P I D h)

/-- The disc of a tetrahedron in the sphere. -/
def sphereDisc (t : T.Simplex 3) : E → SphereThree :=
  toSphereThree ∘ P.cellMap (C.tet t) (C.tet_mem t)

/-- The disc of a tetrahedron in the sphere is an open embedding. -/
theorem isOpenEmbedding_sphereDisc (t : T.Simplex 3) : IsOpenEmbedding (C.sphereDisc t) :=
  P.isOpenEmbedding_toSphereThree_cellMap (C.tet_mem t) (C.isOpenEmbedding_tet t)

variable (hd : IsDoubleCopies T I D h h')
include hd

/-- A disc off the ideal cells is an open embedding in the first copy. -/
theorem isOpenEmbedding_left {d : E → ChainMail.Space T} (hde : IsOpenEmbedding d)
    (hmem : ∀ z, d z ∈ offIdeal T I) : IsOpenEmbedding (h ∘ d) :=
  have hr : range (fun z => (⟨d z, hmem z⟩ : offIdeal T I)) = Subtype.val ⁻¹' range d := by
    ext x
    exact ⟨fun ⟨z, e⟩ => ⟨z, congrArg Subtype.val e⟩, fun ⟨z, e⟩ => ⟨z, Subtype.ext e⟩⟩
  hd.isOpenEmbedding_left.comp (f := fun z => (⟨d z, hmem z⟩ : offIdeal T I))
    ⟨hde.isEmbedding.codRestrict _ hmem,
      hr ▸ hde.isOpen_range.preimage continuous_subtype_val⟩

/-- A disc off the ideal cells is an open embedding in the second copy. -/
theorem isOpenEmbedding_right {d : E → ChainMail.Space T} (hde : IsOpenEmbedding d)
    (hmem : ∀ z, d z ∈ offIdeal T I) : IsOpenEmbedding (h' ∘ d) := by
  have : Nonempty (ChainMail.Space T) := ⟨d 0⟩
  exact isOpenEmbedding_left hd.swap hde hmem

/-- The data of the gluing: the double and the sphere. -/
def sphereData : SphereGluingData (Fin 2) ({v : Fin n // v ∉ I} ⊕ T.Simplex 3) where
  part := ![D, orientedSphereThree]
  piece s b := match s, b with
    | .inl _, _ => 0
    | .inr _, true => 0
    | .inr _, false => 1
  disc
    | .inl v, true => h ∘ C.vertex v
    | .inl v, false => h' ∘ C.vertex v
    | .inr t, true => h' ∘ C.tet t
    | .inr t, false => C.sphereDisc t
  isOpenEmbedding
    | .inl v, true => isOpenEmbedding_left hd (C.isOpenEmbedding_vertex v) (C.vertex_mem v)
    | .inl v, false => isOpenEmbedding_right hd (C.isOpenEmbedding_vertex v) (C.vertex_mem v)
    | .inr t, true => isOpenEmbedding_right hd (C.isOpenEmbedding_tet t) (C.tet_mem_offIdeal t)
    | .inr t, false => C.isOpenEmbedding_sphereDisc t
  orientation_true
    | .inl v => C.vertex_preserving v
    | .inr t => neg_neg D.orientation ▸ hd.right_disc (C.isOpenEmbedding_tet t)
        (C.tet_mem_offIdeal t) (C.tet_reversing t) (Or.inr rfl)
  orientation_false
    | .inl v => hd.right_disc (C.isOpenEmbedding_vertex v) (C.vertex_mem v)
        (C.vertex_preserving v) (Or.inl rfl)
    | .inr t => isTopologicallyOrientationPreserving_toSphereThree_comp (C.tet_reversing_space t)
        (P.injective_cellMap _ (C.isOpenEmbedding_tet t).injective)
  disjoint := by
    have hsub := offIdeal_subset_cutSpace (T := T) (I := I)
    let ball' : Set E := closedBall 0 1
    have hsame : ∀ (k : ChainMail.Space T → D.carrier), InjOn k (cutSpace T I) →
        ∀ d d' : E → ChainMail.Space T, (∀ z, d z ∈ offIdeal T I) → (∀ z, d' z ∈ offIdeal T I) →
          Disjoint (d '' ball') (d' '' ball') → Disjoint (k ∘ d '' ball') (k ∘ d' '' ball') := by
      intro k hk d d' hA hB hAB
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      exact Set.disjoint_left.1 hAB (mem_image_of_mem d hx)
        (hk (hsub (hB y)) (hsub (hA x)) e ▸ mem_image_of_mem d' hy)
    have hcross : ∀ d d' : E → ChainMail.Space T, (∀ z, d z ∈ offIdeal T I) →
        (∀ z, d' z ∈ offIdeal T I) → Disjoint (h ∘ d '' ball') (h' ∘ d' '' ball') := by
      intro d d' hA hB
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
      obtain ⟨-, i, hi, hxi⟩ := (hd.eq_iff _ (hsub (hA x)) _ (hsub (hB y))).1 e.symm
      exact hA x i hi hxi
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
         | exact hcross _ _ (by first | exact C.vertex_mem _ | exact C.tet_mem_offIdeal _)
              (by first | exact C.vertex_mem _ | exact C.tet_mem_offIdeal _)
         | exact (hcross _ _ (by first | exact C.vertex_mem _ | exact C.tet_mem_offIdeal _)
              (by first | exact C.vertex_mem _ | exact C.tet_mem_offIdeal _)).symm
         | (refine hsame _ (by first | exact hd.injOn_left | exact hd.injOn_right) _ _
              (by first | exact C.vertex_mem _ | exact C.tet_mem_offIdeal _)
              (by first | exact C.vertex_mem _ | exact C.tet_mem_offIdeal _) ?_
            simp only [ball', C.image_vertex, C.image_tet]
            first
            | exact disjoint_vertexCell fun e => hne (by rw [Subtype.ext e])
            | exact disjoint_vertexCell_tetCell _ _
            | exact (disjoint_vertexCell_tetCell _ _).symm
            | exact disjoint_tetCell fun e => hne (by rw [e])))

end DoubleDiscs

end Canon.TruncatedGluing

end

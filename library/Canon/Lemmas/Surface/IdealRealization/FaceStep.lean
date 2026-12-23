/-
A homeomorphism of a tree of ideal triangles that keeps every side keeps every face.
-/
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Lemmas.Surface.IdealRealization.StraightenEdge

/-!
# The face step: a homeomorphism keeping the sides acts face by face

Let `side : F → Fin 3 → E` label the sides of a tree of ideal triangles
(`Surface.IsTreeLabelling side`), as in the universal cover of a triangulated surface, and let `K`
be a homeomorphism of the glued space `Surface.IdealRealization side` that maps every side onto
itself.  Then `K` maps every face onto itself, and on each face it is given by a homeomorphism of
the ideal triangle that keeps each of the three sides.

## Main statements

* `Surface.IdealRealization.iUnion_faceNhd_eq_compl`: the open faces fill the complement of the
  sides.
* `Surface.IdealRealization.closure_faceNhd`: a face is the closure of its interior.
* `Surface.IsTreeLabelling.isClosedEmbedding_mk`: in a tree of triangles every face is a closed
  embedded triangle.
* `Surface.IsTreeLabelling.image_range_mk_of_image_sideSet`: a homeomorphism keeping every side
  keeps every face.
* `Surface.IsTreeLabelling.exists_homeomorph_face_of_image_sideSet`: on each face it is a
  homeomorphism of the ideal triangle keeping the three sides.
-/

open Set Topology

namespace Surface

/-- The interior of the ideal triangle, where the three barycentric coordinates are positive, is
connected. -/
theorem isPreconnected_setOf_forall_pos :
    IsPreconnected {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} : Set (Fin 3 → ℝ))
      = idealTriangle ∩ {x | ∀ i, 0 < x i} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨⟨x, hx⟩, hx0, rfl⟩
  rw [h]
  refine (convex_idealTriangle.inter ?_).isPreconnected
  intro x hx y hy a b ha hb hab i
  have hx' : 0 < x i := hx i
  have hy' : 0 < y i := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    rw [hb']
    linarith
  · have : 0 < a * x i := mul_pos ha' hx'
    have : 0 ≤ b * y i := mul_nonneg hb hy'.le
    linarith

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The interior of a face is the image of the interior of its triangle. -/
theorem faceNhd_eq_image (side : F → Fin 3 → E) (f : F) :
    faceNhd side f = mk side f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  ext z
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, hx⟩

/-- The interior of a face is connected. -/
theorem isPreconnected_faceNhd (side : F → Fin 3 → E) (f : F) :
    IsPreconnected (faceNhd side f) := by
  rw [faceNhd_eq_image]
  exact isPreconnected_setOf_forall_pos.image _ (continuous_mk side f).continuousOn

/-- The centre of a face lies in its interior. -/
theorem mk_centre_mem_faceNhd (side : F → Fin 3 → E) (f : F) :
    mk side f centre ∈ faceNhd side f :=
  ⟨centre, rfl, fun _ => by
    show (0 : ℝ) < 1 / 3
    norm_num⟩

/-- **The open faces fill the complement of the sides.** -/
theorem iUnion_faceNhd_eq_compl (hs : SideLeTwo side) :
    ⋃ f, faceNhd side f = (⋃ c, ⋃ m, sideSet side c m)ᶜ := by
  ext z
  simp only [mem_iUnion, mem_compl_iff, not_exists]
  constructor
  · rintro ⟨f, hf⟩ c m hz
    exact disjoint_left.1 (disjoint_sideSet_faceNhd hs c m f) hz hf
  · intro hz
    obtain ⟨c, u, rfl⟩ := exists_rep z
    refine ⟨c, u, rfl, fun i => lt_of_le_of_ne (idealTriangle_nonneg u.2 i) fun h0 => ?_⟩
    obtain ⟨m, hm⟩ := exists_side_of_eq_zero h0.symm
    exact hz c m ⟨u, hm, rfl⟩

/-- **A face is the closure of its interior.** -/
theorem closure_faceNhd (hs : SideLeTwo side) (f : F) :
    closure (faceNhd side f) = range (mk side f) := by
  apply subset_antisymm
  · exact closure_minimal (faceNhd_subset_range_mk side f) (isClosed_range_mk hs f)
  · rintro _ ⟨x, rfl⟩
    rw [faceNhd_eq_image]
    exact image_closure_subset_closure_image (continuous_mk side f)
      ⟨x, IdealTriangulation.dense_setOf_forall_pos x, rfl⟩

/-- A homeomorphism of the glued space whose inverse maps sides into the union of the sides maps
the interior of every face into the interior of one face. -/
theorem exists_image_faceNhd_subset (hs : SideLeTwo side)
    (K : IdealRealization side ≃ₜ IdealRealization side)
    (hK : ∀ c m, K.symm '' sideSet side c m ⊆ ⋃ c', ⋃ m', sideSet side c' m') (q : F) :
    ∃ q' : F, K '' faceNhd side q ⊆ faceNhd side q' := by
  -- the image avoids the sides
  have hsub : K '' faceNhd side q ⊆ ⋃ f, faceNhd side f := by
    rw [iUnion_faceNhd_eq_compl hs]
    rintro _ ⟨z, hz, rfl⟩ hKz
    obtain ⟨c, hc⟩ := mem_iUnion.1 hKz
    obtain ⟨m, hm⟩ := mem_iUnion.1 hc
    have h1 : z ∈ ⋃ c', ⋃ m', sideSet side c' m' := hK c m ⟨K z, hm, K.symm_apply_apply z⟩
    obtain ⟨c', hc'⟩ := mem_iUnion.1 h1
    obtain ⟨m', hm'⟩ := mem_iUnion.1 hc'
    exact disjoint_left.1 (disjoint_sideSet_faceNhd hs c' m' q) hm' hz
  have hmem : K (mk side q centre) ∈ K '' faceNhd side q :=
    ⟨_, mk_centre_mem_faceNhd side q, rfl⟩
  obtain ⟨q', hq'⟩ := mem_iUnion.1 (hsub hmem)
  refine ⟨q', ?_⟩
  have hpre : IsPreconnected (K '' faceNhd side q) :=
    (isPreconnected_faceNhd side q).image _ K.continuous.continuousOn
  refine hpre.subset_left_of_subset_union (isOpen_faceNhd hs q')
    (isOpen_iUnion fun f : {f : F // f ≠ q'} => isOpen_faceNhd hs (f : F)) ?_ ?_ ⟨_, hmem, hq'⟩
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨f, hf⟩ := mem_iUnion.1 hz'
    obtain ⟨x, rfl, -⟩ := hz
    exact f.2 (eq_of_mk_mem_faceNhd hs hf).symm
  · intro z hz
    obtain ⟨f, hf⟩ := mem_iUnion.1 (hsub hz)
    by_cases hfq : f = q'
    · exact Or.inl (hfq ▸ hf)
    · exact Or.inr (mem_iUnion.2 ⟨⟨f, hfq⟩, hf⟩)

end IdealRealization

namespace IsTreeLabelling

open IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- In a tree of triangles the characteristic map of every face is injective. -/
theorem injective_mk (ht : IsTreeLabelling side) (q : F) :
    Function.Injective (IdealRealization.mk side q) := by
  intro x y hxy
  rcases (mk_eq_mk_iff ht.sideLeTwo).1 hxy with ⟨-, h⟩ | ⟨k, l, hne, hside, -⟩
  · exact h
  · exact absurd rfl (ht.ne_of_side_eq hne hside)

/-- **In a tree of triangles every face is a closed embedded triangle.** -/
theorem isClosedEmbedding_mk (ht : IsTreeLabelling side) (q : F) :
    IsClosedEmbedding (IdealRealization.mk side q) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_mk side q)
    (ht.injective_mk q) ?_
  exact (isClosedMap_sigma_mk ht.sideLeTwo).comp
    (isClosedMap_sigmaMk (i := q))

/-- In a tree of triangles a point of a face lies on a side of that face exactly when the
corresponding barycentric coordinate vanishes. -/
theorem mk_mem_sideSet_self_iff (ht : IsTreeLabelling side) {q : F} {m : Fin 3}
    {x : idealTriangle} :
    IdealRealization.mk side q x ∈ sideSet side q m ↔ (x : Fin 3 → ℝ) (m + 2) = 0 := by
  constructor
  · intro h
    obtain ⟨m', hside, hx⟩ := (mk_mem_sideSet_iff ht.sideLeTwo).1 h
    by_cases hm : m' = m
    · rw [← hm]
      exact hx
    · exact absurd rfl (ht.ne_of_side_eq (fun e => hm (congrArg Prod.snd e)) hside)
  · intro h
    exact ⟨x, h, rfl⟩

/-- **A homeomorphism of a tree of triangles that keeps every side keeps every face.** -/
theorem image_range_mk_of_image_sideSet (ht : IsTreeLabelling side)
    (K : IdealRealization side ≃ₜ IdealRealization side)
    (hK : ∀ c m, K '' sideSet side c m = sideSet side c m) (q : F) :
    K '' range (IdealRealization.mk side q) = range (IdealRealization.mk side q) := by
  have hs := ht.sideLeTwo
  have hK' : ∀ c m, K.symm '' sideSet side c m = sideSet side c m := by
    intro c m
    rw [K.symm.image_eq_preimage_symm, K.symm_symm, ← hK c m, K.preimage_image, hK c m]
  have hsub : ∀ (L : IdealRealization side ≃ₜ IdealRealization side),
      (∀ c m, L '' sideSet side c m = sideSet side c m) → ∀ c m,
        L '' sideSet side c m ⊆ ⋃ c', ⋃ m', sideSet side c' m' := fun L hL c m =>
    (hL c m).le.trans (subset_iUnion_of_subset c (subset_iUnion (sideSet side c) m))
  -- the open face goes into an open face, and back
  obtain ⟨q', hq'⟩ := exists_image_faceNhd_subset hs K (hsub _ hK') q
  obtain ⟨q'', hq''⟩ := exists_image_faceNhd_subset hs K.symm (by simpa using hsub K hK) q'
  have hqq : q = q'' := by
    have h1 : K.symm (K (IdealRealization.mk side q centre)) ∈ faceNhd side q'' :=
      hq'' ⟨_, hq' ⟨_, mk_centre_mem_faceNhd side q, rfl⟩, rfl⟩
    rw [K.symm_apply_apply] at h1
    exact eq_of_mk_mem_faceNhd hs h1
  subst hqq
  have himg : K '' faceNhd side q = faceNhd side q' := by
    refine subset_antisymm hq' fun z hz => ?_
    exact ⟨K.symm z, hq'' ⟨z, hz, rfl⟩, K.apply_symm_apply z⟩
  -- the closed face goes onto a closed face
  have hcl : K '' range (IdealRealization.mk side q) = range (IdealRealization.mk side q') := by
    rw [← closure_faceNhd hs q, K.image_closure, himg, closure_faceNhd hs q']
  -- which has the three sides of the first one
  have hside : ∀ m : Fin 3, ∃ n : Fin 3, side q' n = side q m := by
    intro m
    have hmid : sideAt m (1 / 2) ∈ idealTriangle := sideAt_mem m (by norm_num) (by norm_num)
    have hz : IdealRealization.mk side q ⟨_, hmid⟩ ∈ sideSet side q m :=
      ⟨_, sideAt_add_two m _, rfl⟩
    have hz' : IdealRealization.mk side q ⟨_, hmid⟩ ∈ range (IdealRealization.mk side q') := by
      obtain ⟨w, hw, hwz⟩ := (hK q m).ge hz
      rw [← hcl]
      exact ⟨w, sideSet_subset_range_mk side q m hw, hwz⟩
    exact exists_side_eq_of_mem_sideSet hs hz hz'
  by_cases hne : q' = q
  · rw [hcl, hne]
  · exfalso
    obtain ⟨n₀, h₀⟩ := hside 0
    obtain ⟨n₁, h₁⟩ := hside 1
    have := (ht.eq_of_side_eq_of_side_eq (fun e => hne (congrArg Prod.fst e).symm) h₀.symm
      h₁.symm).1
    exact absurd this (by decide)

/-- **The face step.**  A homeomorphism `K` of a tree of ideal triangles that maps every side
onto itself is given, on every face `q`, by a homeomorphism of the ideal triangle that keeps each
of its three sides: the side on which the barycentric coordinate `k` vanishes goes into
itself. -/
theorem exists_homeomorph_face_of_image_sideSet (ht : IsTreeLabelling side)
    (K : IdealRealization side ≃ₜ IdealRealization side)
    (hK : ∀ c m, K '' sideSet side c m = sideSet side c m) (q : F) :
    ∃ ψ : idealTriangle ≃ₜ idealTriangle,
      (∀ x, K (IdealRealization.mk side q x) = IdealRealization.mk side q (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) k = 0 := by
  have hrange := ht.image_range_mk_of_image_sideSet K hK q
  let e : idealTriangle ≃ₜ range (IdealRealization.mk side q) :=
    (ht.isClosedEmbedding_mk q).isEmbedding.toHomeomorph
  let Kr : range (IdealRealization.mk side q) ≃ₜ range (IdealRealization.mk side q) :=
    (K.image (range (IdealRealization.mk side q))).trans (Homeomorph.setCongr hrange)
  have hψ : ∀ x, K (IdealRealization.mk side q x) =
      IdealRealization.mk side q ((e.trans (Kr.trans e.symm)) x) := by
    intro x
    have h1 : (e (e.symm (Kr (e x))) : IdealRealization side) =
        K (IdealRealization.mk side q x) := by
      rw [e.apply_symm_apply]
      rfl
    rw [← h1]
    rfl
  refine ⟨e.trans (Kr.trans e.symm), hψ, fun k x hx => ?_⟩
  have hk : k = (k + 1) + 2 := by
    fin_cases k <;> rfl
  have hmem : IdealRealization.mk side q x ∈ sideSet side q (k + 1) :=
    ⟨x, by rw [mem_ofPred_eq, ← hk]; exact hx, rfl⟩
  have hmem' : K (IdealRealization.mk side q x) ∈ sideSet side q (k + 1) := by
    rw [← hK q (k + 1)]
    exact ⟨_, hmem, rfl⟩
  rw [hψ x, ht.mk_mem_sideSet_self_iff, ← hk] at hmem'
  exact hmem'

end IsTreeLabelling

end Surface

import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex

/-!
# Two-sheeted projections of complexes

A complex over a linear projection with a linear involution of the fibres, free on the space and
permuting the faces. Its faces lie injectively over those of a complex below, each of which has one
lift through each point over it; it has symmetric subdivisions adapted to given affine functions.
-/

open Set Topology Geometry

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A linear map sends an open face into the open face on the images of its vertices. -/
theorem mem_openFace_image [DecidableEq E] (L : F →ₗ[ℝ] E) {s : Finset F} {x : F}
    (hx : x ∈ openFace s) :
    L x ∈ openFace (s.image L) := by
  classical
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  have hm : ∀ a ∈ s, L a ∈ s.image L := fun a ha ↦ Finset.mem_image_of_mem L ha
  refine ⟨fun y ↦ ∑ a ∈ s.filter (L · = y), w a, fun y hy ↦ ?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.sum_pos (fun b hb ↦ hw b (Finset.mem_filter.1 hb).1)
      ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  · rw [Finset.sum_fiberwise_of_maps_to hm, hw₁]
  · rw [map_sum, ← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [map_smul, (Finset.mem_filter.1 ha).2]

/-- A linear map carries a closed simplex onto that on the images of its vertices. -/
theorem image_convexHull_finset [DecidableEq E] (L : F →ₗ[ℝ] E) (s : Finset F) :
    L '' convexHull ℝ (s : Set F) = convexHull ℝ ((s.image L : Finset E) : Set E) := by
  rw [Finset.coe_image]
  exact LinearMap.image_convexHull L _

/-- The involution `τ` permutes the faces, moves every point of the space and generates the fibres
of `p` there. -/
structure IsTwoSheeted (p : F →L[ℝ] E) (τ : F ≃L[ℝ] F) (W : SimplicialComplex ℝ F) : Prop where
  map_eq : ∀ z, p (τ z) = p z
  involutive : Function.Involutive τ
  ne : ∀ z ∈ W.space, τ z ≠ z
  eq_or : ∀ z ∈ W.space, ∀ z' ∈ W.space, p z = p z' → z' = z ∨ z' = τ z
  image_mem : ∀ s ∈ W.faces, ∀ [DecidableEq F], s.image τ ∈ W.faces

open scoped Classical in
/-- A double cover is two-sheeted. -/
theorem DoubleCover.isTwoSheeted {V : Finset E} {K : SimplicialComplex ℝ E} {c : E → E → ZMod 2}
    (hc : IsEdgeCocycle K c) (hV : ∀ s ∈ K.faces, s ⊆ V) :
    IsTwoSheeted (ContinuousLinearMap.fst ℝ E (V × ZMod 2 → ℝ)) (DoubleCover.deck V)
      (DoubleCover.complex V hc hV) where
  map_eq _ := rfl
  involutive := DoubleCover.deck_deck V
  ne _ hz := DoubleCover.deck_ne hc hV hz
  eq_or _ hz _ hz' h := DoubleCover.eq_or_eq_deck hc hV hz hz' h
  image_mem s hs _ := by convert DoubleCover.image_deck_mem_faces hc hV hs

namespace IsTwoSheeted

variable {p : F →L[ℝ] E} {τ : F ≃L[ℝ] F} {W : SimplicialComplex ℝ F} (h : IsTwoSheeted p τ W)
  {s s' : Finset F} {κ μ : Finset E} {v z : F}

include h

/-- The involution preserves the space. -/
theorem mapsTo : MapsTo τ W.space W.space := by
  classical
  intro z hz
  obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
  exact W.convexHull_subset_space (h.image_mem s hs)
    ((image_convexHull_finset (τ : F →ₗ[ℝ] F) s).subset (mem_image_of_mem τ hzs))

/-- No closed face meets its image in a pair of exchanged points. -/
theorem not_mem_of_mem (hs : s ∈ W.faces) (hz : z ∈ convexHull ℝ (s : Set F)) :
    τ z ∉ convexHull ℝ (s : Set F) := fun hz' ↦ by
  refine h.ne _ (W.convexHull_subset_space hs (convex_convexHull ℝ _ hz hz'
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num))) ?_
  rw [map_add, map_smul, map_smul, h.involutive, add_comm]

/-- The projection is injective on each closed face. -/
theorem injOn (hs : s ∈ W.faces) : InjOn p (convexHull ℝ (s : Set F)) := fun z hz z' hz' he ↦ by
  rcases h.eq_or z (W.convexHull_subset_space hs hz) z' (W.convexHull_subset_space hs hz') he with
    e | e
  · exact e.symm
  · exact absurd (e ▸ hz') (h.not_mem_of_mem hs hz)

/-- Two faces over one face below with a common point are equal. -/
theorem eq_of_image_eq [DecidableEq E] (hs : s ∈ W.faces) (hs' : s' ∈ W.faces)
    (he : s.image p = s'.image p) (hv : v ∈ convexHull ℝ (s : Set F))
    (hv' : v ∈ convexHull ℝ (s' : Set F)) : s = s' := by
  classical
  obtain ⟨a, ha, ha'⟩ : ((s : Set F) ∩ s').Nonempty :=
    convexHull_nonempty_iff.1 ⟨v, W.inter_subset_convexHull hs hs' ⟨hv, hv'⟩⟩
  have key : ∀ {s s' : Finset F}, s ∈ W.faces → s' ∈ W.faces → s.image p = s'.image p →
      a ∈ s → a ∈ s' → s ⊆ s' := by
    intro s s' hs hs' he ha ha' b hb
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem p hb)
    rcases h.eq_or b (W.subset_space hs hb) b' (W.subset_space hs' hb') hbb.symm with e | e
    · exact e ▸ hb'
    -- the middles of `a b` and `a (τ b)` lie over one point
    subst e
    exfalso
    let m : F := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm : m ∈ convexHull ℝ (s : Set F) := convex_convexHull ℝ _ (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) (by norm_num) (by norm_num) (by norm_num)
    have hm' : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • τ b ∈ convexHull ℝ (s' : Set F) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ ha') (subset_convexHull ℝ _ hb')
        (by norm_num) (by norm_num) (by norm_num)
    rcases h.eq_or m (W.convexHull_subset_space hs hm) _ (W.convexHull_subset_space hs' hm')
      (by simp [m, h.map_eq]) with e | e
    · exact h.ne b (W.subset_space hs hb) (smul_right_injective F (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (add_left_cancel e))
    · rw [map_add, map_smul, map_smul] at e
      exact h.ne a (W.subset_space hs ha) (smul_right_injective F (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (add_right_cancel e)).symm
  exact (key hs hs' he ha ha').antisymm (key hs' hs he.symm ha' ha)

/-- Faces over one face below are equal or exchanged. -/
theorem eq_or_eq_image [DecidableEq E] [DecidableEq F] (hs : s ∈ W.faces) (hs' : s' ∈ W.faces)
    (he : s.image p = s'.image p) : s' = s ∨ s' = s.image τ := by
  obtain ⟨a, ha⟩ := W.nonempty_of_mem_faces hs
  obtain ⟨a', ha', haa⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem p ha)
  rcases h.eq_or a (W.subset_space hs ha) a' (W.subset_space hs' ha') haa.symm with rfl | rfl
  · exact .inl (h.eq_of_image_eq hs' hs he.symm (subset_convexHull ℝ _ ha')
      (subset_convexHull ℝ _ ha))
  · refine .inr (h.eq_of_image_eq hs' (h.image_mem s hs) ?_ (subset_convexHull ℝ _ ha')
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem τ ha))))
    rw [Finset.image_image, ← he]
    exact Finset.image_congr fun b _ ↦ (h.map_eq b).symm

/-- A point of a closed face over a face below lies in the part of the face over it. -/
theorem mem_filter_of_map_mem [DecidableEq E] (hs : s ∈ W.faces) (hμ : μ ⊆ s.image p)
    (hz : z ∈ convexHull ℝ (s : Set F)) (hpz : p z ∈ convexHull ℝ (μ : Set E)) :
    z ∈ convexHull ℝ ((s.filter (p · ∈ μ) : Finset F) : Set F) ∧
      (s.filter (p · ∈ μ)).image p = μ ∧ s.filter (p · ∈ μ) ∈ W.faces := by
  classical
  have himg : (s.filter (p · ∈ μ)).image p = μ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨a, ⟨_, ha⟩, e⟩ ↦ e ▸ ha, fun hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hμ hy)
    exact ⟨a, ⟨ha, hy⟩, rfl⟩
  have hconv : p '' convexHull ℝ ((s.filter (p · ∈ μ) : Finset F) : Set F) =
      convexHull ℝ (μ : Set E) := by
    conv_rhs => rw [← himg]
    convert image_convexHull_finset (p : F →ₗ[ℝ] E) (s.filter (p · ∈ μ)) using 3 <;> rfl
  obtain ⟨y, hy, hyz⟩ := hconv.superset hpz
  have hsub := Finset.filter_subset (p · ∈ μ) s
  refine ⟨?_, himg, W.down_closed hs hsub ?_⟩
  · rwa [← h.injOn hs (convexHull_mono (Finset.coe_subset.2 hsub) hy) hz hyz]
  · exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy⟩)

/-- The images of the faces form a complex below. -/
theorem exists_projection [DecidableEq E] (hW : W.faces.Finite) :
    ∃ K : SimplicialComplex ℝ E, K.faces = Finset.image p '' W.faces ∧ K.faces.Finite ∧
      K.space = p '' W.space := by
  classical
  refine exists_imageComplex hW (fun s _ ↦ ⟨p.toContinuousAffineMap, fun z _ ↦ rfl⟩)
    (fun s hs ↦ h.injOn hs) fun s hs t ht x hx y hy he ↦ ?_
  rcases h.eq_or x (W.convexHull_subset_space hs hx) y (W.convexHull_subset_space ht hy) he with
    rfl | rfl
  · exact ⟨t, ht, rfl, hy⟩
  · refine ⟨t.image τ, h.image_mem t ht, ?_, ?_⟩
    · rw [Finset.image_image]
      exact Finset.image_congr fun b _ ↦ h.map_eq b
    · have := (image_convexHull_finset (τ : F →ₗ[ℝ] F) t).subset (mem_image_of_mem τ hy)
      simpa [h.involutive x] using this

/-- Given affine functions, there is a finite two-sheeted subdivision on whose open faces they have
constant signs and in which the sets closed for them are full subcomplexes. -/
theorem exists_subdivision [FiniteDimensional ℝ F] (hW : W.faces.Finite)
    (L₀ : Finset (F →ᴬ[ℝ] ℝ)) :
    ∃ W₁ : SimplicialComplex ℝ F, W₁.faces.Finite ∧ IsSubdivision W₁ W ∧
      IsTwoSheeted p τ W₁ ∧
      (∀ ℓ ∈ L₀, ∀ s ∈ W₁.faces, ∀ x ∈ openFace s, ∀ y ∈ openFace s,
        SignType.sign (ℓ x) = SignType.sign (ℓ y)) ∧
      ∀ D, IsSignClosed L₀ D → ∀ s ∈ W₁.faces,
        (↑s ⊆ D ∨ (openFace s ∩ D).Nonempty) → convexHull ℝ (s : Set F) ⊆ D := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hW
  set g : F ≃ᴬ[ℝ] F := τ.toContinuousAffineEquiv with hg
  let L' : Finset (F →ᴬ[ℝ] ℝ) := (L ∪ L₀) ∪ (L ∪ L₀).image fun ℓ ↦ ℓ.comp g.toContinuousAffineMap
  have hsub : L ∪ L₀ ⊆ L' := Finset.subset_union_left
  have hclosed : ∀ t ∈ W.faces, IsSignClosed L' (convexHull ℝ (t : Set F)) := fun t ht ↦
    (hL t ht).mono (Finset.subset_union_left.trans hsub)
  have hsymm : IsSignSymmetric L' τ := fun ℓ hℓ ↦ by
    rcases Finset.mem_union.1 hℓ with hℓ | hℓ
    · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hℓ), .inl fun x ↦ rfl⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hℓ
      exact ⟨m, Finset.mem_union_left _ hm, .inl fun x ↦ congrArg m (h.involutive x)⟩
  have hsymm' : IsSignSymmetric L' g.symm := by
    have : ⇑g.symm = ⇑τ := funext fun x ↦ (g.symm_apply_eq).2 (h.involutive x).symm
    rwa [this]
  refine ⟨signComplex L' W.space, finite_faces_signComplex _ _,
    isSubdivision_signComplex hclosed (isBounded_space hW), ?_, fun ℓ hℓ s hs x hx y hy ↦
      sign_eq_of_mem_openFace hs hx hy (hsub (Finset.mem_union_right _ hℓ)), fun D hD s hs hsD ↦ ?_⟩
  · have hspace := (isSubdivision_signComplex hclosed (isBounded_space hW)).space_eq
    refine ⟨h.map_eq, h.involutive, fun z hz ↦ h.ne z (hspace.subset hz),
      fun z hz z' hz' ↦ h.eq_or z (hspace.subset hz) z' (hspace.subset hz'), fun s hs inst ↦ ?_⟩
    have hU : IsSignClosed L' W.space := IsSignClosed.biUnion hclosed
    have := image_mem_faces_signComplex hU (isBounded_space hW) g hsymm hsymm' h.mapsTo hs
    convert this using 2
    rfl
  · have hD' := hD.mono (Finset.subset_union_right.trans hsub)
    exact hsD.elim (convexHull_subset_of_vertices hD' hs)
      (convexHull_subset_of_openFace_inter hD' hs)

end IsTwoSheeted

end Canon

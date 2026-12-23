/-
Surgery of closed three-manifolds along a sphere and the recognition of three-spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.Balls
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Bridge.Proofs.KneserMilnor.TopGlue
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Surgery along a sphere

A surgery of `W` along a bicollared sphere cuts `W` at the sphere and closes each of the two new
ends by one point.  Every component of `W` is a three-sphere exactly when every component of the
result is one and the two new points lie in different components.

## Main definitions

* `NormalSurfaces.SphereSurgery W V`: `V` is the result of a surgery of `W` along a sphere.

## Main results

* `NormalSurfaces.SphereSurgery.isSphereUnion_iff`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace NormalSurfaces

variable {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]

/-- An open part of a space which is a three-sphere is planar once a point is removed. -/
theorem isPlanar_of_homeomorph_sphere {D : Set W} (hD : IsOpen D)
    (e : D ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {p : W}
    (hp : p ∈ D) {P : Set W} (hP : P ⊆ D \ {p}) : KneserMilnor.IsPlanar P := by
  classical
  have : T1Space D := e.symm.t1Space
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f := stereographic' 3 (e ⟨p, hp⟩)
  let F : W → (EuclideanSpace ℝ (Fin 3)) := fun x => if h : x ∈ D then f (e ⟨x, h⟩) else 0
  refine ⟨Subtype.val '' ({⟨p, hp⟩}ᶜ : Set D), hD.isOpenMap_subtype_val _ isOpen_compl_singleton,
    fun x hx => ⟨⟨x, (hP hx).1⟩, fun h => (hP hx).2 (mem_singleton_iff.2
        (Subtype.ext_iff.1 (mem_singleton_iff.1 h))), rfl⟩,
    F, ?_⟩
  have hFd : ∀ y : D, F y = f (e y) := fun y => by simp [F, y.2]
  have hsrc : f.source = {e ⟨p, hp⟩}ᶜ := stereographic'_source _
  refine KneserMilnor.isOpenEmbedding_domRestrict (hD.isOpenMap_subtype_val _
      isOpen_compl_singleton)
    ?_ ?_ fun O hO hOo => ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hD.isOpenEmbedding_subtypeVal.continuousAt_iff]
    refine (((f.continuousAt (hsrc ▸ fun h => hy (e.injective h))).comp
      e.continuous.continuousAt)).congr (.of_forall fun z => (hFd z).symm)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    rw [hFd, hFd] at h
    exact congrArg Subtype.val (e.injective (f.injOn (hsrc ▸ fun h => hy (e.injective h))
      (hsrc ▸ fun h => hz (e.injective h)) h))
  · have himg : F '' O = f '' (e '' (Subtype.val ⁻¹' O)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, -, rfl⟩ := hO hx
        exact ⟨e y, mem_image_of_mem e hx, (hFd y).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, hFd y⟩
    rw [himg]
    refine f.isOpen_image_of_subset_source (e.isOpenMap _ (hOo.preimage continuous_subtype_val)) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hO hy
    rw [hsrc, ← Subtype.ext hzy]
    exact fun h => hz (e.injective h)

/-- A three-sphere less a point is connected. -/
theorem isPreconnected_diff_singleton {D : Set W} (e : D ≃ₜ
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {p : W} (hp : p ∈ D) :
    IsPreconnected (D \ {p}) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f := stereographic' 3 (e ⟨p, hp⟩)
  have h : D \ {p} = Subtype.val '' (e.symm '' f.source) := by
    ext x
    constructor
    · rintro ⟨hx, hxp⟩
      refine ⟨⟨x, hx⟩, ⟨e ⟨x, hx⟩, ?_, e.symm_apply_apply _⟩, rfl⟩
      rw [stereographic'_source]
      exact fun h => hxp (congrArg Subtype.val (e.injective h))
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(e.symm z).2, fun h => ?_⟩
      rw [stereographic'_source] at hz
      exact hz (e.symm_apply_eq.1 (Subtype.ext h))
  rw [h, ← f.symm_image_target_eq_source]
  refine ((IsPreconnected.image ?_ _ f.continuousOn_symm).image _
    e.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
  rw [stereographic'_target]
  exact isPreconnected_univ

/-- A clopen connected set is the component of each of its points. -/
theorem connectedComponent_eq_of_isClopen {C : Set W} {x : W} (hC : IsClopen C)
    (hCc : IsPreconnected C) (hx : x ∈ C) : connectedComponent x = C :=
  (hC.connectedComponent_subset hx).antisymm (hCc.subset_connectedComponent hx)

/-- A sphere component is carried by an open embedding of an open set to a sphere component. -/
theorem nonempty_homeomorph_component_image [CompactSpace W] [T2Space V] {f : W → V}
    {D C : Set W} (hf : IsOpenEmbedding (D.domRestrict f)) (hC : IsClopen C)
    (hCc : IsPreconnected C) (hCD : C ⊆ D) {x : W} (hx : x ∈ C)
        (e : C ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (connectedComponent (f x) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have hcont : ContinuousOn f C :=
    (continuousOn_iff_continuous_domRestrict.2 hf.continuous).mono hCD
  have hinj : InjOn f C := (injOn_iff_injective.2 hf.injective).mono hCD
  have hclopen : IsClopen (f '' C) :=
    ⟨(hC.1.isCompact.image_of_continuousOn hcont).isClosed,
      KneserMilnor.isOpen_image_of_domRestrict hf hCD hC.2⟩
  rw [connectedComponent_eq_of_isClopen hclopen (hCc.image f hcont) (mem_image_of_mem f hx)]
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  let g : C → f '' C := fun y => ⟨f y, mem_image_of_mem f y.2⟩
  have hg : Bijective g := ⟨fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)),
    fun ⟨_, y, hy, h⟩ => ⟨⟨y, hy⟩, Subtype.ext h⟩⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
    (hcont.domRestrict.subtype_mk _)).symm.trans e⟩

/-- A nonzero vector in polar coordinates. -/
theorem exists_pos_smul_eq {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ≠ 0) :
    ∃ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ), 0 < t ∧ t •
        (v : (EuclideanSpace ℝ (Fin 3))) = x :=
  ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.2 hx]⟩, ‖x‖, norm_pos_iff.2 hx,
    by simp [smul_smul, norm_ne_zero_iff.2 hx]⟩

/-- The polar coordinates of a nonzero vector are unique. -/
theorem eq_of_pos_smul_eq {v w : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t)
    (h : s • (v : (EuclideanSpace ℝ (Fin 3))) = t • (w : (EuclideanSpace ℝ (Fin 3)))) : v = w ∧ s =
        t := by
  obtain rfl : s = t := by
    have := congrArg norm h
    simpa [norm_smul, abs_of_pos, hs, ht] using this
  exact ⟨Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hs.ne' h), rfl⟩

/-- `V` arises from `W` by surgery along the middle sphere of the bicollar `c`: off the sphere the
two spaces agree by `map`, and the ends at the sphere are closed by the centres of the charts
`top` and `bottom`, in polar coordinates. -/
structure SphereSurgery (W V : Type*) [TopologicalSpace W] [TopologicalSpace V] where
  /-- The bicollar of the sphere. -/
  c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W
  /-- The chart about the new point at the positive end. -/
  top : (EuclideanSpace ℝ (Fin 3)) → V
  /-- The chart about the new point at the negative end. -/
  bottom : (EuclideanSpace ℝ (Fin 3)) → V
  /-- The identification off the sphere. -/
  map : W → V
  isOpenEmbedding_c : IsOpenEmbedding c
  isOpenEmbedding_top : IsOpenEmbedding top
  isOpenEmbedding_bottom : IsOpenEmbedding bottom
  top_ne_bottom : top 0 ≠ bottom 0
  isOpenEmbedding_map : IsOpenEmbedding ((range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
      c (v, 0))ᶜ.domRestrict map)
  image_map : map '' (range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c (v, 0))ᶜ =
      {top 0, bottom 0}ᶜ
  map_pos : ∀ v t, 0 < t → map (c (v, t)) = top (t • (v : (EuclideanSpace ℝ (Fin 3))))
  map_neg : ∀ v t, t < 0 → map (c (v, t)) = bottom ((-t) • (v : (EuclideanSpace ℝ (Fin 3))))

namespace SphereSurgery

variable (s : SphereSurgery W V)

/-- The sphere along which the surgery is made. -/
def middle : Set W :=
  range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => s.c (v, 0)

/-- The surgery with the ends exchanged. -/
def symm : SphereSurgery W V where
  c q := s.c (q.1, -q.2)
  top := s.bottom
  bottom := s.top
  map := s.map
  isOpenEmbedding_c := s.isOpenEmbedding_c.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
  isOpenEmbedding_top := s.isOpenEmbedding_bottom
  isOpenEmbedding_bottom := s.isOpenEmbedding_top
  top_ne_bottom := s.top_ne_bottom.symm
  isOpenEmbedding_map := by
    have h : range (fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => s.c (v, -(0 : ℝ))) = range
        fun v => s.c (v, 0) := by
      simp only [neg_zero]
    dsimp only
    rw [h]
    exact s.isOpenEmbedding_map
  image_map := by simpa only [neg_zero, pair_comm] using s.image_map
  map_pos v t ht := by simpa using s.map_neg v (-t) (neg_lt_zero.2 ht)
  map_neg v t ht := s.map_pos v (-t) (neg_pos.2 ht)

/-- The middle sphere is the same with the ends exchanged. -/
theorem middle_symm : s.symm.middle = s.middle := by
  simp [middle, symm]

/-- The bicollar off the zero level misses the middle sphere. -/
theorem c_notMem_middle {v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {t : ℝ} (ht : t ≠ 0) : s.c
    (v, t) ∉ s.middle :=
  KneserMilnor.bicollar_notMem_middle s.isOpenEmbedding_c.injective ht

/-- The middle sphere is closed. -/
theorem isClosed_middle [T2Space W] : IsClosed s.middle :=
  (KneserMilnor.isCompact_range_middle s.isOpenEmbedding_c.continuous).isClosed

/-- The identification is injective. -/
theorem injOn_map : InjOn s.map s.middleᶜ :=
  injOn_iff_injective.2 s.isOpenEmbedding_map.injective

/-- The identification is continuous. -/
theorem continuousOn_map : ContinuousOn s.map s.middleᶜ :=
  continuousOn_iff_continuous_domRestrict.2 s.isOpenEmbedding_map.continuous

/-- The identification takes no new point as a value. -/
theorem map_ne {x : W} (hx : x ∉ s.middle) : s.map x ≠ s.top 0 ∧ s.map x ≠ s.bottom 0 := by
  have h := s.image_map.subset (mem_image_of_mem s.map hx)
  simpa using h

/-- A part beyond the positive end, closed by the new point, is its image with that point. -/
theorem image_union_range_top {P : Set W} (hp : ∀ v t, 0 < t → s.c (v, t) ∈ P) :
    s.map '' P ∪ range s.top = insert (s.top 0) (s.map '' P) := by
  refine (union_subset (subset_insert _ _) ?_).antisymm ?_
  · rintro _ ⟨x, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · exact mem_insert _ _
    obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hx
    exact mem_insert_of_mem _ ⟨_, hp v t ht, s.map_pos v t ht⟩
  · exact insert_subset (.inr (mem_range_self _)) subset_union_left

/-- A connected part beyond the positive end gives, closed by the new point, a connected set. -/
theorem isPreconnected_image_union_range_top {P : Set W} (hP : IsPreconnected P)
    (hPm : P ⊆ s.middleᶜ) (hp : ∀ v t, 0 < t → s.c (v, t) ∈ P) :
    IsPreconnected (s.map '' P ∪ range s.top) := by
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact (hP.image _ (s.continuousOn_map.mono hPm)).union (s.map (s.c (v, 1)))
    (mem_image_of_mem _ (hp v 1 one_pos)) ⟨_, (s.map_pos v 1 one_pos).symm⟩
    (isPreconnected_range s.isOpenEmbedding_top.continuous)

/-- The component at a new point is a sphere if the side beyond it lies in an open sphere which
has a point of the middle. -/
theorem nonempty_homeomorph_side [T2Space W] [CompactSpace V] [T2Space V] {D : Set W}
    (hD : IsOpen D) (e : D ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {m : W} (hm : m ∈ s.middle)
        (hmD : m ∈ D) {A : Set V}
    (hA : IsClopen A) (hAc : IsPreconnected A) (htop : range s.top ⊆ A)
    (hsub : A \ {s.top 0} ⊆ s.map '' (D \ s.middle)) : Nonempty
        (A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : Nonempty W := ⟨m⟩
  obtain ⟨k, hk, hko, -⟩ :=
    KneserMilnor.exists_leftInverse s.isClosed_middle.isOpen_compl s.isOpenEmbedding_map
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.1.isCompact
  have : PreconnectedSpace A := Subtype.preconnectedSpace hAc
  let i : (EuclideanSpace ℝ (Fin 3)) → A := fun x => ⟨s.top x, htop (mem_range_self x)⟩
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp i hA.2.isOpenEmbedding_subtypeVal s.isOpenEmbedding_top
  refine KneserMilnor.nonempty_homeomorph_sphere_of_isPlanar hi ?_
  have hmem : ∀ a : A, a ≠ i 0 → (a : V) ∈ s.map '' (D \ s.middle) := fun a ha =>
    hsub ⟨a.2, fun h => ha (Subtype.ext h)⟩
  have hsub' : s.map '' (D \ s.middle) ⊆ s.map '' s.middleᶜ :=
    image_mono fun x hx => hx.2
  refine KneserMilnor.IsPlanar.of_image (U := {i 0}ᶜ) isOpen_compl_singleton
    (j := fun a : A => k a) ?_ ?_ ?_
  · refine KneserMilnor.isOpenEmbedding_domRestrict isOpen_compl_singleton ?_ ?_ fun O hO hOo => ?_
    · exact (continuousOn_iff_continuous_domRestrict.2 hko.continuous).comp
        continuous_subtype_val.continuousOn fun a ha => hsub' (hmem a ha)
    · exact fun a ha b hb h => Subtype.ext
        (injOn_iff_injective.2 hko.injective (hsub' (hmem a ha)) (hsub' (hmem b hb)) h)
    · rw [show (fun a : A => k a) '' O = k '' (Subtype.val '' O) from (image_image k _ O).symm]
      refine KneserMilnor.isOpen_image_of_domRestrict hko ?_ (hA.2.isOpenMap_subtype_val O hOo)
      rintro _ ⟨a, ha, rfl⟩
      exact hsub' (hmem a (hO ha))
  · exact compl_subset_compl.2 (singleton_subset_iff.2 ⟨0, mem_ball_self two_pos, rfl⟩)
  · refine isPlanar_of_homeomorph_sphere hD e hmD ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hxa⟩ := hmem a fun h => ha ⟨0, mem_ball_self two_pos, h.symm⟩
    show k a ∈ _
    rw [← hxa, hk x hx.2]
    exact ⟨hx.1, fun h => hx.2 (h.symm ▸ hm)⟩

/-- One of three open sets covering the space is clopen if it misses the other two. -/
theorem isClopen_of_cover {A B O : Set V} (hA : IsOpen A) (hB : IsOpen B) (hO : IsOpen O)
    (hAB : Disjoint A B) (hAO : Disjoint A O) (hcov : A ∪ B ∪ O = univ) : IsClopen A :=
  ⟨isOpen_compl_iff.1 (by
    convert hB.union hO using 1
    exact compl_unique (disjoint_iff.1 (disjoint_union_right.2 ⟨hAB, hAO⟩))
      (by show A ∪ (B ∪ O) = univ; rw [← union_assoc, hcov])), hA⟩

/-- Closed by a point which is no value, images of disjoint parts stay disjoint. -/
theorem disjoint_insert_image {p : V} {S T : Set W} (hS : S ⊆ s.middleᶜ) (hT : T ⊆ s.middleᶜ)
    (hd : Disjoint S T) (hp : p ∉ s.map '' T) :
    Disjoint (insert p (s.map '' S)) (s.map '' T) := by
  refine disjoint_insert_left.2 ⟨hp, disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  exact disjoint_left.1 hd hx (s.injOn_map (hT hy) (hS hx) h ▸ hy)

/-- The two closed ends and the image of the other components cover the result of the surgery. -/
theorem union_ends_eq_univ {P N D : Set W} (hu : D \ s.middle ⊆ P ∪ N) :
    s.map '' P ∪ range s.top ∪ (s.map '' N ∪ range s.bottom) ∪ s.map '' Dᶜ = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x = s.top 0 ∨ x = s.bottom 0
  · rcases hx with rfl | rfl
    exacts [.inl (.inl (.inr (mem_range_self _))), .inl (.inr (.inr (mem_range_self _)))]
  obtain ⟨y, hy, rfl⟩ := s.image_map.superset
    (show x ∈ ({s.top 0, s.bottom 0}ᶜ : Set V) by simpa using hx)
  by_cases hyD : y ∈ D
  · rcases hu ⟨hyD, hy⟩ with h | h
    exacts [.inl (.inl (.inl (mem_image_of_mem _ h))), .inl (.inr (.inl (mem_image_of_mem _ h)))]
  · exact .inr (mem_image_of_mem _ hyD)

/-- A component which does not reach the bicollar's one misses the middle sphere. -/
theorem connectedComponent_subset_compl_middle {x y : W}
    (hx : range s.c ⊆ connectedComponent x) (hy : y ∉ connectedComponent x) :
    connectedComponent y ⊆ s.middleᶜ := fun z hz hzm => hy (by
  obtain ⟨v, rfl⟩ := hzm
  rw [connectedComponent_eq (hx (mem_range_self (v, 0))), ← connectedComponent_eq hz]
  exact mem_connectedComponent)

/-- **Surgery of three-spheres.**  If all components are spheres, so are those after the surgery,
and the two new points are in different ones. -/
theorem isSphereUnion [CompactSpace W] [T2Space W] [LocallyConnectedSpace W] [CompactSpace V]
    [T2Space V] (hW : IsSphereUnion W) :
    IsSphereUnion V ∧ connectedComponent (s.top 0) ≠ connectedComponent (s.bottom 0) := by
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere KneserMilnor.one_lt_rank_space 0 1)
  set D := connectedComponent (s.c (v₀, 0)) with hDdef
  have hD : IsClopen D := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hrD : range s.c ⊆ D :=
    (isPreconnected_range s.isOpenEmbedding_c.continuous).subset_connectedComponent
      (mem_range_self _)
  obtain ⟨e⟩ : Nonempty (D ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := hW _
  have : PreconnectedSpace D := Subtype.preconnectedSpace isPreconnected_connectedComponent
  let c₀ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → D := fun q =>
      ⟨s.c q, hrD (mem_range_self q)⟩
  have hc₀ : IsOpenEmbedding c₀ :=
    IsOpenEmbedding.of_comp c₀ hD.2.isOpenEmbedding_subtypeVal s.isOpenEmbedding_c
  obtain ⟨P, N, hP, hN, hPN, hu, hPc, hNc, hp, hn⟩ := KneserMilnor.exists_sides hc₀
    (KneserMilnor.not_isPreconnected_compl_sphere_of_homeomorph e hc₀)
  set P' : Set W := Subtype.val '' P
  set N' : Set W := Subtype.val '' N
  have hu' : P' ∪ N' = D \ s.middle := by
    rw [← image_union, hu]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, fun ⟨v, hv⟩ => hy ⟨v, Subtype.ext hv⟩⟩
    · rintro ⟨hx, hxm⟩
      exact ⟨⟨x, hx⟩, fun ⟨v, hv⟩ => hxm ⟨v, congrArg Subtype.val hv⟩, rfl⟩
  have hPm : P' ⊆ s.middleᶜ := fun x hx => (hu'.subset (.inl hx)).2
  have hNm : N' ⊆ s.middleᶜ := fun x hx => (hu'.subset (.inr hx)).2
  have hp' : ∀ v t, 0 < t → s.c (v, t) ∈ P' := fun v t ht => ⟨_, hp v t ht, rfl⟩
  have hn' : ∀ v t, 0 < t → s.symm.c (v, t) ∈ N' := fun v t ht =>
    ⟨_, hn v (-t) (neg_lt_zero.2 ht), rfl⟩
  have hdm : Dᶜ ⊆ s.middleᶜ := compl_subset_compl.2 fun x hx => by
    obtain ⟨v, rfl⟩ := hx
    exact hrD (mem_range_self _)
  set A := s.map '' P' ∪ range s.top with hAdef
  set B := s.map '' N' ∪ range s.bottom with hBdef
  set O := s.map '' Dᶜ
  have hAo : IsOpen A := (KneserMilnor.isOpen_image_of_domRestrict s.isOpenEmbedding_map hPm
    (hD.2.isOpenMap_subtype_val _ hP)).union s.isOpenEmbedding_top.isOpen_range
  have hBo : IsOpen B := (KneserMilnor.isOpen_image_of_domRestrict s.isOpenEmbedding_map hNm
    (hD.2.isOpenMap_subtype_val _ hN)).union s.isOpenEmbedding_bottom.isOpen_range
  have hOo : IsOpen O :=
    KneserMilnor.isOpen_image_of_domRestrict s.isOpenEmbedding_map hdm hD.1.isOpen_compl
  have hA : A = insert (s.top 0) (s.map '' P') := s.image_union_range_top hp'
  have hB : B = insert (s.bottom 0) (s.map '' N') := s.symm.image_union_range_top hn'
  have hPN' : Disjoint P' N' := disjoint_image_of_injective Subtype.val_injective hPN
  have htopN : s.top 0 ∉ s.map '' N' := fun ⟨x, hx, h⟩ => (s.map_ne (hNm hx)).1 h
  have hbotP : s.bottom 0 ∉ s.map '' P' := fun ⟨x, hx, h⟩ => (s.map_ne (hPm hx)).2 h
  have hcov : A ∪ B ∪ O = univ := s.union_ends_eq_univ hu'.superset
  have hdisj : Disjoint A B := by
    rw [hA, hB, disjoint_insert_right]
    refine ⟨?_, s.disjoint_insert_image hPm hNm hPN' htopN⟩
    rintro (h | h)
    exacts [s.top_ne_bottom h.symm, hbotP h]
  have hPD : Disjoint P' Dᶜ := disjoint_left.2 fun x hx h => h (hu'.subset (.inl hx)).1
  have hND : Disjoint N' Dᶜ := disjoint_left.2 fun x hx h => h (hu'.subset (.inr hx)).1
  have hAO : Disjoint A O :=
    hA ▸ s.disjoint_insert_image hPm hdm hPD fun ⟨y, hy, h⟩ => (s.map_ne (hdm hy)).1 h
  have hBO : Disjoint B O :=
    hB ▸ s.disjoint_insert_image hNm hdm hND fun ⟨y, hy, h⟩ => (s.map_ne (hdm hy)).2 h
  have hAc : IsClopen A := isClopen_of_cover hAo hBo hOo hdisj hAO hcov
  have hBc : IsClopen B := isClopen_of_cover hBo hAo hOo hdisj.symm hBO (union_comm B A ▸ hcov)
  have hAp : IsPreconnected A := s.isPreconnected_image_union_range_top
    (hPc.image _ continuous_subtype_val.continuousOn) hPm hp'
  have hBp : IsPreconnected B := s.symm.isPreconnected_image_union_range_top
    (hNc.image _ continuous_subtype_val.continuousOn) (by rwa [middle_symm]) hn'
  have hm : s.c (v₀, 0) ∈ s.middle := ⟨v₀, rfl⟩
  have hPsub : s.map '' P' ⊆ s.map '' (D \ s.middle) :=
    image_mono fun x hx => hu'.subset (.inl hx)
  have hNsub : s.map '' N' ⊆ s.map '' (D \ s.middle) :=
    image_mono fun x hx => hu'.subset (.inr hx)
  have heA : Nonempty (A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := s.nonempty_homeomorph_side
      hD.2 e hm
    (hrD (mem_range_self _)) hAc hAp subset_union_right fun x hx =>
      hPsub ((mem_insert_iff.1 (hA.subset hx.1)).resolve_left hx.2)
  have heB : Nonempty (B ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      s.symm.nonempty_homeomorph_side hD.2 e
    (by rwa [middle_symm]) (hrD (mem_range_self _)) hBc hBp subset_union_right fun x hx => by
      rw [middle_symm]
      exact hNsub ((mem_insert_iff.1 (hB.subset hx.1)).resolve_left hx.2)
  refine ⟨fun x => ?_, fun h => ?_⟩
  · rcases hcov.ge (mem_univ x) with (hx | hx) | ⟨y, hy, rfl⟩
    · rw [connectedComponent_eq_of_isClopen hAc hAp hx]; exact heA
    · rw [connectedComponent_eq_of_isClopen hBc hBp hx]; exact heB
    · obtain ⟨f⟩ := hW y
      have hsub := s.connectedComponent_subset_compl_middle hrD hy
      exact nonempty_homeomorph_component_image s.isOpenEmbedding_map
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
        isPreconnected_connectedComponent hsub mem_connectedComponent f
  · rw [connectedComponent_eq_of_isClopen hAc hAp (.inr (mem_range_self _)),
      connectedComponent_eq_of_isClopen hBc hBp (.inr (mem_range_self _))] at h
    exact disjoint_left.1 hdisj (.inr (mem_range_self (0 : EuclideanSpace ℝ (Fin 3))))
        (h ▸ .inr (mem_range_self _))

/-- Off the bicollar, the identification takes no value in the chart about the positive end. -/
theorem map_notMem_range_top {x : W} (hx : x ∉ s.middle) (hxc : x ∉ range s.c) :
    s.map x ∉ range s.top := by
  rintro ⟨z, hz⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact (s.map_ne hx).1 hz.symm
  obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hz0
  rw [← s.map_pos v t ht] at hz
  exact hxc ⟨(v, t), s.injOn_map (s.c_notMem_middle ht.ne') hx hz⟩

/-- A point of a side widened past the middle is on the widened bicollar or beyond the bicollar. -/
theorem mem_range_or_of_mem_shifted {P : Set W} (hn : ∀ v t, t < 0 → s.c (v, t) ∉ P) :
    ∀ x ∈ P ∪ s.c '' univ ×ˢ Ioi (-1 / 2 : ℝ),
      (∃ v t, -1 / 2 < t ∧ x = s.c (v, t)) ∨ (x ∈ P ∧ x ∉ range s.c) := by
  rintro x (hx | ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩)
  · by_cases h : x ∈ range s.c
    · obtain ⟨⟨v, t⟩, rfl⟩ := h
      exact .inl ⟨v, t, by linarith [not_lt.1 fun h0 => hn v t h0 hx], rfl⟩
    · exact .inr ⟨hx, h⟩
  · exact .inl ⟨v, t, ht, rfl⟩

/-- An injective rescaling of positive radii carries open sets to open sets. -/
theorem isOpen_image_polar {σ : ℝ → ℝ} (hσc : Continuous σ) (hσ : Injective σ)
    {Q : Set ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ)} (hQ : IsOpen Q)
    (hpos : ∀ q ∈ Q, 0 < σ q.2) :
    IsOpen ((fun q => σ q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))) '' Q) := by
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial
    (EuclideanSpace ℝ (Fin 3))
  let Φ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => σ q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))
  have hΦc : Continuous Φ := (hσc.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)
  have : Nonempty ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :=
    ((NormedSpace.sphere_nonempty (E := (EuclideanSpace ℝ (Fin 3))) (x := 0)).2
      zero_le_one).to_subtype.map (·, 0)
  have hinv : ∀ q, invFun r (r q) = q := fun q => leftInverse_invFun hr.injective q
  have himg : (Φ ∘ invFun r) '' (r '' Q) = Φ '' Q := by
    rw [image_image]
    exact image_congr fun q _ => congrArg Φ (hinv q)
  show IsOpen (Φ '' Q)
  rw [← himg]
  refine Canon.isOpen_image_of_continuousOn_injOn (hr.isOpenMap _ hQ) ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hr.continuousAt_iff]
    exact hΦc.continuousAt.congr (.of_forall fun q => congrArg Φ (hinv q).symm)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
    simp only [comp_apply, hinv] at h
    obtain ⟨h₁, h₂⟩ := eq_of_pos_smul_eq (hpos _ hq) (hpos _ hq') h
    exact congrArg r (Prod.ext h₁ (hσ h₂))

/-- **A side of the middle sphere is planar with the sphere.**  It fits, shifted along the
bicollar, into the punctured component of the new point at its end. -/
theorem isPlanar_union_middle [T2Space W] {P : Set W} (hP : IsOpen P) (hPm : P ⊆ s.middleᶜ)
    (hn : ∀ v t, t < 0 → s.c (v, t) ∉ P) {A : Set V}
    (hA : IsOpen A) (e : A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (hPA : s.map '' P ∪ range s.top ⊆ A) :
    KneserMilnor.IsPlanar (P ∪ s.middle) := by
  classical
  let σ : ℝ → ℝ := fun t => max ((t + 1) / 2) t
  have hσpos : ∀ t, -1 / 2 < t → 0 < σ t := fun t ht => lt_max_of_lt_left (by linarith)
  have hσmono : StrictMono σ := fun a b hab => max_lt_max (by linarith) hab
  have hσc : Continuous σ := by fun_prop
  have hσid : ∀ t, 1 ≤ t → σ t = t := fun t ht => max_eq_right (by linarith)
  let G : W → V := extend s.c (fun q => s.top (σ q.2 • (q.1 : (EuclideanSpace ℝ (Fin 3))))) s.map
  have hGc : ∀ v t, G (s.c (v, t)) = s.top (σ t • (v : (EuclideanSpace ℝ (Fin 3)))) := fun v t =>
    s.isOpenEmbedding_c.injective.extend_apply _ _ (v, t)
  have hGout : ∀ x ∉ range s.c, G x = s.map x := fun x hx =>
    extend_apply' _ _ _ (by simpa [mem_range] using hx)
  set U₂ := s.c '' univ ×ˢ Ioi (-1 / 2 : ℝ)
  set W₁ := P ∩ (s.c '' univ ×ˢ Icc (0 : ℝ) 1)ᶜ
  have hU₂ : IsOpen U₂ := s.isOpenEmbedding_c.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hW₁ : IsOpen W₁ := hP.inter
    ((isCompact_univ.prod isCompact_Icc).image s.isOpenEmbedding_c.continuous
      ).isClosed.isOpen_compl
  have hGW₁ : ∀ x ∈ W₁, G x = s.map x := by
    intro x hx
    by_cases h : x ∈ range s.c
    · obtain ⟨⟨v, t⟩, rfl⟩ := h
      have ht : ¬t ≤ 1 := fun h1 =>
        hx.2 ⟨(v, t), ⟨trivial, not_lt.1 fun h0 => hn v t h0 hx.1, h1⟩, rfl⟩
      rw [hGc, hσid t (not_le.1 ht).le, s.map_pos v t (by linarith)]
    · exact hGout x h
  have hcov : P ∪ U₂ = W₁ ∪ U₂ := by
    refine Subset.antisymm (union_subset (fun x hx => ?_) subset_union_right)
      (union_subset_union_left _ inter_subset_left)
    by_cases h : x ∈ s.c '' univ ×ˢ Icc (0 : ℝ) 1
    · obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := h
      exact .inr ⟨(v, t), ⟨trivial, show -1 / 2 < t by linarith [ht.1]⟩, rfl⟩
    · exact .inl ⟨hx, h⟩
  have hPU : P ∪ s.middle ⊆ P ∪ U₂ := union_subset_union_right _ (by
    rintro _ ⟨v, rfl⟩
    exact ⟨(v, 0), ⟨trivial, show (-1 / 2 : ℝ) < 0 by norm_num⟩, rfl⟩)
  have hshape := s.mem_range_or_of_mem_shifted hn
  have hne : ∀ {x}, x ∈ P → x ∉ range s.c → s.map x ∉ range s.top :=
    fun hx hxc => s.map_notMem_range_top (hPm hx) hxc
  have hmaps : ∀ x ∈ P ∪ U₂, G x ∈ A \ {s.top 0} := by
    intro x hx
    rcases hshape x hx with ⟨v, t, ht, rfl⟩ | ⟨hxP, hxc⟩
    · rw [hGc]
      refine ⟨hPA (.inr (mem_range_self _)), fun h => ?_⟩
      exact (hσpos t ht).ne' ((smul_eq_zero.1 (s.isOpenEmbedding_top.injective h)).resolve_right
        (ne_zero_of_mem_unit_sphere v))
    · rw [hGout x hxc]
      exact ⟨hPA (.inl (mem_image_of_mem _ hxP)),
        fun h => hne hxP hxc (h ▸ mem_range_self _)⟩
  have : Nonempty A := ⟨⟨s.top 0, hPA (.inr (mem_range_self _))⟩⟩
  refine KneserMilnor.IsPlanar.of_image (U := P ∪ U₂) (hP.union hU₂) (j := G) ?_ hPU
    (isPlanar_of_homeomorph_sphere hA e (hPA (.inr (mem_range_self _)))
      (image_subset_iff.2 fun x hx => hmaps x (hPU hx)))
  refine KneserMilnor.isOpenEmbedding_domRestrict (hP.union hU₂) ?_ ?_ fun O hO hOo => ?_
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases hcov.subset hx with hx' | ⟨⟨v, t⟩, -, rfl⟩
    · exact ((s.continuousOn_map.mono fun y hy => hPm hy.1).continuousAt
        (hW₁.mem_nhds hx')).congr (eventually_of_mem (hW₁.mem_nhds hx') fun y hy =>
            (hGW₁ y hy).symm)
    · rw [← s.isOpenEmbedding_c.continuousAt_iff]
      exact ((s.isOpenEmbedding_top.continuous.comp ((hσc.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst))).continuousAt).congr
        (.of_forall fun q => (hGc q.1 q.2).symm)
  · intro x hx y hy h
    rcases hshape x hx with ⟨v, t, ht, rfl⟩ | ⟨hxP, hxc⟩ <;>
      rcases hshape y hy with ⟨w, u, hu, rfl⟩ | ⟨hyP, hyc⟩
    · rw [hGc, hGc] at h
      obtain ⟨rfl, h'⟩ :=
        eq_of_pos_smul_eq (hσpos t ht) (hσpos u hu) (s.isOpenEmbedding_top.injective h)
      rw [hσmono.injective h']
    · rw [hGc, hGout y hyc] at h
      exact absurd (h ▸ mem_range_self _) (hne hyP hyc)
    · rw [hGout x hxc, hGc] at h
      exact absurd (h.symm ▸ mem_range_self _) (hne hxP hxc)
    · rw [hGout x hxc, hGout y hyc] at h
      exact s.injOn_map (hPm hxP) (hPm hyP) h
  · set Q := s.c ⁻¹' O ∩ univ ×ˢ Ioi (-1 / 2 : ℝ)
    have hQ : IsOpen Q :=
      (hOo.preimage s.isOpenEmbedding_c.continuous).inter (isOpen_univ.prod isOpen_Ioi)
    have himg : G '' O = s.top '' ((fun q => σ q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))) '' Q) ∪
        s.map '' (O ∩ W₁) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hcov.subset (hO hx) with hx' | ⟨⟨v, t⟩, ht, rfl⟩
        · exact .inr ⟨x, ⟨hx, hx'⟩, (hGW₁ x hx').symm⟩
        · exact .inl ⟨_, ⟨(v, t), ⟨hx, ht⟩, rfl⟩, (hGc v t).symm⟩
      · rintro (⟨_, ⟨⟨v, t⟩, hq, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨_, hq.1, hGc v t⟩
        · exact ⟨x, hx.1, hGW₁ x hx.2⟩
    rw [himg]
    exact (s.isOpenEmbedding_top.isOpenMap _ (isOpen_image_polar hσc hσmono.injective hQ
      fun q hq => hσpos _ hq.2.2)).union
      (KneserMilnor.isOpen_image_of_domRestrict s.isOpenEmbedding_map
        (fun x hx => hPm hx.2.1) (hOo.inter hW₁))

omit [TopologicalSpace W] in
/-- Of three parts covering `D`, the first two are what the third leaves. -/
theorem union_eq_sdiff {P M N D : Set W} (hu : P ∪ M ∪ N = D) (hPN : Disjoint P N)
    (hMN : Disjoint M N) : P ∪ M = D \ N := by
  rw [← hu, union_sdiff_cancel_right (disjoint_union_left.2 ⟨hPN, hMN⟩).le_bot]

/-- A coordinate space fits into the bicollar beyond the level `-1`. -/
theorem exists_isOpenEmbedding_negative :
    ∃ i : (EuclideanSpace ℝ (Fin 3)) → W, IsOpenEmbedding i ∧
      range i ⊆ s.c '' univ ×ˢ Iio (-1 : ℝ) := by
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial
      (EuclideanSpace ℝ (Fin 3))
  have hq : IsOpen (r '' (univ ×ˢ Iio (-1 : ℝ))) := hr.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hq (r (v₀, -2))
    ⟨(v₀, -2), ⟨trivial, show (-2 : ℝ) < -1 by norm_num⟩, rfl⟩
  let b := OpenPartialHomeomorph.univBall (r (v₀, -2)) ε
  have hb : IsOpenEmbedding b :=
    b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  choose q hq' using fun x : (EuclideanSpace ℝ (Fin 3)) => hball (by
    rw [← OpenPartialHomeomorph.univBall_target (r (v₀, -2)) hε]
    exact b.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial) : b x ∈ ball _ ε)
  have hqo : IsOpenEmbedding q := IsOpenEmbedding.of_comp q hr
    (by rw [show r ∘ q = b from funext fun x => (hq' x).2]; exact hb)
  exact ⟨s.c ∘ q, s.isOpenEmbedding_c.comp hqo,
    range_subset_iff.2 fun x => mem_image_of_mem _ (hq' x).1⟩

/-- A connected closed set less an open ball of a coordinate space in it is not open. -/
theorem not_isOpen_diff_image_ball {D : Set W} (hD : IsClosed D) (hDc : IsPreconnected D)
    {i : EuclideanSpace ℝ (Fin 3) → W} (hi : IsOpenEmbedding i) (hiD : range i ⊆ D) :
    ¬IsOpen (D \ i '' ball 0 2) := by
  intro hopen
  have hcl : IsClosed (i '' ball 0 2) := by
    rw [← sdiff_sdiff_cancel_left ((image_subset_range _ _).trans hiD)]
    exact hD.sdiff hopen
  obtain ⟨p, hp3⟩ := (NormedSpace.sphere_nonempty (E := (EuclideanSpace ℝ (Fin 3))) (x := 0)).2
      (zero_le_three (α := ℝ))
  obtain ⟨z, hz, h⟩ := hDc.subset_isClopen ⟨hcl, hi.isOpenMap _ isOpen_ball⟩
    ⟨i 0, hiD (mem_range_self 0), 0, mem_ball_self two_pos, rfl⟩ (hiD (mem_range_self p))
  rw [mem_sphere_zero_iff_norm] at hp3
  rw [hi.injective h, mem_ball_zero_iff, hp3] at hz
  norm_num at hz

/-- Two sides in spheres make a sphere around the middle. -/
theorem nonempty_homeomorph_middle [CompactSpace W] [T2Space W]
    [SecondCountableTopology W] [T2Space V] {P N D : Set W}
    (hD : IsClopen D) (hDc : IsPreconnected D) (hP : IsOpen P) (hN : IsOpen N)
    (hPN : Disjoint P N) (hPm : P ⊆ s.middleᶜ) (hNm : N ⊆ s.middleᶜ)
    (hu : P ∪ s.middle ∪ N = D) (hPc : IsPreconnected P) (hNc : IsPreconnected N)
    (hp : ∀ v t, 0 < t → s.c (v, t) ∈ P) (hn : ∀ v t, t < 0 → s.c (v, t) ∈ N) {A B : Set V}
    (hA : IsOpen A) (eA : A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (hPA : s.map '' P ∪ range s.top ⊆ A)
    (hB : IsOpen B) (eB : B ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (hNB : s.map '' N ∪ range s.bottom ⊆ B) :
    Nonempty (D ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.1.isCompact
  have : PreconnectedSpace D := Subtype.preconnectedSpace hDc
  -- a small coordinate space in the negative side
  obtain ⟨i, hi, hi1⟩ := s.exists_isOpenEmbedding_negative
  have hiN : range i ⊆ N := hi1.trans (by
    rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
    exact hn v t (lt_trans ht (show (-1 : ℝ) < 0 by norm_num)))
  let i₀ : (EuclideanSpace ℝ (Fin 3)) → D := fun x => ⟨i x, hu.subset
      (.inr (hiN (mem_range_self x)))⟩
  have hi₀ : IsOpenEmbedding i₀ :=
    IsOpenEmbedding.of_comp i₀ hD.2.isOpenEmbedding_subtypeVal hi
  refine KneserMilnor.nonempty_homeomorph_sphere_of_isPlanar hi₀ ?_
  refine KneserMilnor.IsPlanar.of_image (U := univ) isOpen_univ (j := Subtype.val)
    (hD.2.isOpenEmbedding_subtypeVal.comp isOpen_univ.isOpenEmbedding_subtypeVal) (subset_univ _)
    ?_
  have hMN : Disjoint s.middle N := disjoint_right.2 fun x hx => hNm hx
  have hsplit : (P ∪ s.middle) ∪ ((N ∪ s.middle) \ i '' ball 0 2) = D \ i '' ball 0 2 := by
    have hbN : Disjoint (P ∪ s.middle) (i '' ball 0 2) :=
      (disjoint_union_left.2 ⟨hPN, hMN⟩).mono_right ((image_subset_range _ _).trans hiN)
    rw [← hu]
    ext x
    have := fun h : x ∈ P ∪ s.middle => disjoint_left.1 hbN h
    simp only [mem_union, Set.mem_sdiff] at this ⊢
    tauto
  rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, image_image,
    ← hsplit]
  -- the collar of unit width
  let c' : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ioo (-1 : ℝ) 1 → W := fun q => s.c (q.1, q.2)
  have hc' : IsOpenEmbedding c' := s.isOpenEmbedding_c.comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hmid : KneserMilnor.middle c' = s.middle := rfl
  have hclA : IsClosed (P ∪ s.middle) := union_eq_sdiff hu hPN hMN ▸ hD.1.sdiff hN
  have hclB : IsClosed ((N ∪ s.middle) \ i '' ball 0 2) :=
    (union_eq_sdiff (D := D) (by rw [← hu]; ac_rfl) hPN.symm
      (disjoint_right.2 fun x hx => hPm hx) ▸ hD.1.sdiff hP : IsClosed (N ∪ s.middle)).sdiff
        (hi.isOpenMap _ isOpen_ball)
  have hnegN : ∀ v t, t < 0 → s.c (v, t) ∉ P := fun v t ht h =>
    disjoint_left.1 hPN h (hn v t ht)
  have hdiff : ∀ T : Set W, T ⊆ s.middleᶜ → (T ∪ s.middle) \ s.middle = T := fun T hT =>
    union_sdiff_cancel_right fun x hx => hT hx.1 hx.2
  let c'' : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ioo (-1 : ℝ) 1 → W := fun q => s.symm.c
      (q.1, q.2)
  have hc'' : IsOpenEmbedding c'' := s.symm.isOpenEmbedding_c.comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hmid' : KneserMilnor.middle c'' = s.middle := s.middle_symm
  have hNp : KneserMilnor.IsPlanar (N ∪ s.middle) := by
    have h := s.symm.isPlanar_union_middle (P := N) hN (by rwa [middle_symm])
      (fun v t ht h => disjoint_left.1 hPN (hp v (-t) (neg_pos.2 ht)) h) hB eB hNB
    rwa [middle_symm] at h
  refine KneserMilnor.isPlanar_union_of_collar hc'' hclA hclB ?_ ?_ ?_ ?_ ?_
    (s.isPlanar_union_middle hP hPm hnegN hA eA hPA)
    (hNp.mono sdiff_subset) ?_
  · rw [hmid']
    rintro x ⟨hx | hx, hx' | hx', -⟩
    exacts [absurd hx' (disjoint_left.1 hPN hx), hx', hx, hx]
  · intro v t ht
    rcases ht.lt_or_eq with h | h
    · exact .inl (hp v _ (neg_pos.2 h))
    · exact .inr ⟨v, by simp [c'', SphereSurgery.symm, h]⟩
  · intro v t ht
    refine ⟨?_, ?_⟩
    · rcases ht.lt_or_eq with h | h
      · exact .inl (hn v _ (neg_lt_zero.2 h))
      · exact .inr ⟨v, by simp [c'', SphereSurgery.symm, ← h]⟩
    · rintro ⟨z, -, h⟩
      obtain ⟨⟨w, u⟩, ⟨-, hu1⟩, hw⟩ := hi1 (mem_range_self z)
      have he : (w, u) = (v, -(t : ℝ)) := s.isOpenEmbedding_c.injective (hw.trans h)
      have hu' : u = -(t : ℝ) := congrArg Prod.snd he
      linarith [mem_Iio.1 hu1, t.2.2]
  · rwa [hmid', hdiff P hPm]
  · rw [hmid', sdiff_sdiff_comm, hdiff N hNm]
    exact KneserMilnor.isPreconnected_diff_image_ball hi hNc
      ((image_subset_range _ _).trans hiN)
  · rw [hsplit]
    exact not_isOpen_diff_image_ball hD.1 hDc hi
      (hiN.trans (hu ▸ subset_union_right : N ⊆ D))

/-- The side of a sphere component at the positive end, cut at the new point. -/
theorem exists_side_of_component [T2Space W] {A : Set V} (hA : IsOpen A)
    (eA : A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (htA : range s.top ⊆ A)
    (hbA : s.bottom 0 ∉ A) :
    ∃ P : Set W, IsOpen P ∧ IsPreconnected P ∧ P ⊆ s.middleᶜ ∧
      (∀ z ∉ s.middle, z ∈ P ↔ s.map z ∈ A) ∧ ∀ v t, 0 < t → s.c (v, t) ∈ P := by
  refine ⟨s.middleᶜ ∩ s.map ⁻¹' A, s.continuousOn_map.isOpen_inter_preimage
    s.isClosed_middle.isOpen_compl hA, ?_, inter_subset_left, fun z hz => and_iff_right hz,
    fun v t ht => ⟨s.c_notMem_middle ht.ne', ?_⟩⟩
  · rw [← Subtype.image_preimage_coe]
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    refine (IsInducing.isPreconnected_image (f := s.middleᶜ.domRestrict s.map)
      s.isOpenEmbedding_map.isInducing).1 ?_
    convert isPreconnected_diff_singleton eA (htA (mem_range_self 0)) using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, (s.map_ne z.2).1⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨z, hz, rfl⟩ := s.image_map.superset
        (show y ∈ ({s.top 0, s.bottom 0}ᶜ : Set V) by
          simpa using And.intro (show y ≠ s.top 0 from hy')
            (show y ≠ s.bottom 0 from fun h => hbA (h ▸ hy)))
      exact ⟨⟨z, hz⟩, hy, rfl⟩
  · exact show s.map (s.c (v, t)) ∈ A from s.map_pos v t ht ▸ htA (mem_range_self _)

/-- **Recognition of three-spheres by surgery.**  All components are three-spheres exactly when
this holds after the surgery and the two new points are in different components. -/
theorem isSphereUnion_iff [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    [LocallyConnectedSpace W]
    [CompactSpace V] [T2Space V] [LocallyConnectedSpace V] :
    IsSphereUnion W ↔
      IsSphereUnion V ∧ connectedComponent (s.top 0) ≠ connectedComponent (s.bottom 0) := by
  refine ⟨s.isSphereUnion, fun ⟨hV, hne⟩ x => ?_⟩
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere KneserMilnor.one_lt_rank_space 0 1)
  have : Nonempty W := ⟨x⟩
  obtain ⟨k, hk, hko, hkimg⟩ :=
    KneserMilnor.exists_leftInverse s.isClosed_middle.isOpen_compl s.isOpenEmbedding_map
  rw [show s.map '' s.middleᶜ = {s.top 0, s.bottom 0}ᶜ from s.image_map] at hko hkimg
  set A := connectedComponent (s.top 0)
  set B := connectedComponent (s.bottom 0)
  have hA : IsClopen A := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hB : IsClopen B := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨eA⟩ : Nonempty (A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := hV _
  obtain ⟨eB⟩ : Nonempty (B ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := hV _
  have hAB : Disjoint A B := connectedComponent_disjoint hne
  have htA : range s.top ⊆ A :=
    (isPreconnected_range s.isOpenEmbedding_top.continuous).subset_connectedComponent
      (mem_range_self _)
  have hbB : range s.bottom ⊆ B :=
    (isPreconnected_range s.isOpenEmbedding_bottom.continuous).subset_connectedComponent
      (mem_range_self _)
  have hbA : s.bottom 0 ∉ A := disjoint_right.1 hAB (hbB (mem_range_self _))
  have htB : s.top 0 ∉ B := disjoint_left.1 hAB (htA (mem_range_self _))
  obtain ⟨P, hPo, hPc, hPm, hmP, hp⟩ := s.exists_side_of_component hA.2 eA htA hbA
  obtain ⟨N, hNo, hNc, hNm, hmN, hn'⟩ := s.symm.exists_side_of_component hB.2 eB hbB htB
  rw [middle_symm] at hNm hmN
  have hn : ∀ v t, t < 0 → s.c (v, t) ∈ N := fun v t ht => by
    simpa [symm] using hn' v (-t) (neg_pos.2 ht)
  have hPN : Disjoint P N := disjoint_left.2 fun z hz hz' =>
    disjoint_left.1 hAB ((hmP z (hPm hz)).1 hz) ((hmN z (hPm hz)).1 hz')
  set D := P ∪ s.middle ∪ N with hDdef
  have hDeq : D = P ∪ range s.c ∪ N := by
    refine Subset.antisymm (union_subset_union_left _ (union_subset_union_right _ ?_))
      (union_subset (union_subset (subset_union_left.trans subset_union_left) ?_)
        subset_union_right)
    · rintro _ ⟨v, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨⟨v, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | rfl | h
      exacts [.inr (hn v t h), .inl (.inr ⟨v, rfl⟩), .inl (.inl (hp v t h))]
  have hDcompl : Dᶜ = s.middleᶜ ∩ s.map ⁻¹' (A ∪ B)ᶜ := by
    ext z
    by_cases hz : z ∈ s.middle
    · simp [hDdef, hz]
    · simp [hDdef, hz, hmP z hz, show z ∈ N ↔ s.map z ∈ B from hmN z hz]
  have hO : IsOpen (s.middleᶜ ∩ s.map ⁻¹' (A ∪ B)ᶜ) :=
    s.continuousOn_map.isOpen_inter_preimage s.isClosed_middle.isOpen_compl
      (hA.1.union hB.1).isOpen_compl
  have hD : IsClopen D :=
    ⟨isOpen_compl_iff.1 (hDcompl ▸ hO),
      hDeq ▸ (hPo.union s.isOpenEmbedding_c.isOpen_range).union hNo⟩
  have hDc : IsPreconnected D := by
    rw [hDeq]
    refine (hPc.union (s.c (v₀, 1)) (hp v₀ 1 one_pos) (mem_range_self _)
      (isPreconnected_range s.isOpenEmbedding_c.continuous)).union (s.c (v₀, -1))
      (.inr (mem_range_self _)) (hn v₀ (-1) (by norm_num)) hNc
  by_cases hx : x ∈ D
  · rw [connectedComponent_eq_of_isClopen hD hDc hx]
    exact s.nonempty_homeomorph_middle hD hDc hPo hNo hPN hPm hNm rfl hPc hNc hp hn hA.2 eA
      (union_subset (image_subset_iff.2 fun z hz => (hmP z (hPm hz)).1 hz) htA) hB.2 eB
      (union_subset (image_subset_iff.2 fun z hz => (hmN z (hNm hz)).1 hz) hbB)
  · obtain ⟨hxm, hy⟩ := hDcompl.subset hx
    rw [← hk x hxm]
    set y := s.map x
    obtain ⟨f⟩ := hV y
    have hsub : connectedComponent y ⊆ ({s.top 0, s.bottom 0}ᶜ : Set V) := fun z hz h => by
      have hyz : y ∈ connectedComponent z := by
        rw [← connectedComponent_eq hz]
        exact mem_connectedComponent
      rcases h with rfl | rfl
      exacts [hy (.inl hyz), hy (.inr hyz)]
    exact nonempty_homeomorph_component_image hko
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      isPreconnected_connectedComponent hsub mem_connectedComponent f

end SphereSurgery

end NormalSurfaces

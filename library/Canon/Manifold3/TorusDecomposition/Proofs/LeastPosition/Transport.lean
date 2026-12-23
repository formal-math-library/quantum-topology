import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# Crossings and fillings along an open embedding

An open embedding carries a crossing, a pinch and a filling of the pinch onto its range, and a
crossing on its range back.

* `NormalSurfaces.TorusUniqueness.nonempty_crossing_preimage`: the crossing read in the source.
* `NormalSurfaces.TorusUniqueness.exists_filling_image`: a filling read in the range.
* `NormalSurfaces.TorusUniqueness.eq_depth_of_image_inter_subset`: the only points of the second
  set in a filled region are on the upper graph when they are pairs of points of the part.
-/

noncomputable section

open Set Filter Topology Function
open Canon (Crossing halfClamp)

namespace NormalSurfaces.TorusUniqueness

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] {ι : N → M}
  (hι : IsOpenEmbedding ι) {S B O : Set M} (hO : range ι = O)

/-- The part of a set in the range, seen in the source. -/
def slice (A : Set M) : ↥(ι ⁻¹' A ∩ univ) ≃ₜ ↥(A ∩ O) :=
  (hι.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (by rw [inter_univ, image_preimage_eq_inter_range, hO]))

/-- The point of the source is sent to the point of the range. -/
theorem map_slice_symm (A : Set M) (y) : ι ((slice hι hO A).symm y) = (y : M) :=
  congrArg Subtype.val ((slice hι hO A).apply_symm_apply y)

/-- The crossing of the preimages, carried onto the range. -/
def crossingImage (C : Crossing (ι ⁻¹' S) (ι ⁻¹' B) univ) : Crossing S B O where
  left q := ι (C.left ((slice hι hO S).symm q.1, q.2))
  right q := ι (C.right ((slice hι hO B).symm q.1, q.2))
  tube q := ι (C.tube ((slice hι hO (S ∩ B)).symm q.1, q.2))
  isCompact_inter := by
    convert C.isCompact_inter.image hι.continuous using 1
    rw [← preimage_inter, inter_univ, image_preimage_eq_inter_range, hO]
  isOpenEmbedding_left := hι.comp (C.isOpenEmbedding_left.comp
    ((slice hι hO S).symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  isOpenEmbedding_right := hι.comp (C.isOpenEmbedding_right.comp
    ((slice hι hO B).symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  isOpenEmbedding_tube := hι.comp (C.isOpenEmbedding_tube.comp
    ((slice hι hO (S ∩ B)).symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  left_zero x := (congrArg ι (C.left_zero _)).trans (map_slice_symm hι hO S x)
  right_zero x := (congrArg ι (C.right_zero _)).trans (map_slice_symm hι hO B x)
  tube_zero p := (congrArg ι (C.tube_zero _)).trans (map_slice_symm hι hO (S ∩ B) p)
  range_left := range_subset_iff.2 fun q => hO.subset (mem_range_self _)
  range_right := range_subset_iff.2 fun q => hO.subset (mem_range_self _)
  left_tube p a b := by
    obtain ⟨h, he⟩ := C.left_tube ((slice hι hO (S ∩ B)).symm p) a b
    refine ⟨⟨h.1, hO.subset (mem_range_self _)⟩, congrArg ι ?_⟩
    rw [← he]
    exact congrArg (fun x => C.left (x, a))
      (Subtype.ext (hι.injective (map_slice_symm hι hO S _)))
  right_tube p a b := by
    obtain ⟨h, he⟩ := C.right_tube ((slice hι hO (S ∩ B)).symm p) a b
    refine ⟨⟨h.1, hO.subset (mem_range_self _)⟩, congrArg ι ?_⟩
    rw [← he]
    exact congrArg (fun x => C.right (x, b))
      (Subtype.ext (hι.injective (map_slice_symm hι hO B _)))

include hι hO in
/-- A crossing in the range is one of the preimages in the source. -/
theorem nonempty_crossing_preimage (C : Crossing S B O) :
    Nonempty (Crossing (ι ⁻¹' S) (ι ⁻¹' B) univ) := by
  let e : O ≃ₜ N := (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hO)).symm
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨⟨fun q => isEmptyElim (q.1 : N), fun q => isEmptyElim (q.1 : N),
      fun q => isEmptyElim (q.1 : N), ?_, ?_, ?_, ?_, fun x => isEmptyElim (x : N),
      fun x => isEmptyElim (x : N), fun x => isEmptyElim (x : N), subset_univ _, subset_univ _,
      fun x => isEmptyElim (x : N), fun x => isEmptyElim (x : N)⟩⟩
    · rw [eq_empty_of_isEmpty (ι ⁻¹' S ∩ ι ⁻¹' B ∩ univ)]
      exact isCompact_empty
    all_goals exact ⟨.of_subsingleton _, isOpen_iff_forall_mem_open.2 fun x => isEmptyElim x⟩
  let F : M → N := invFun ι
  have hF : IsOpenEmbedding fun x : O => F x := by
    refine (show (fun x : O => F x) = e from funext fun x => ?_) ▸ e.isOpenEmbedding
    obtain ⟨n, hn⟩ := hO.symm.subset x.2
    rw [show x = e.symm n from Subtype.ext hn.symm, e.apply_symm_apply,
      show F (e.symm n : M) = n from leftInverse_invFun hι.injective n]
  obtain ⟨C', -⟩ := C.exists_map (hO ▸ hι.isOpen_range) hF
  have him : ∀ A : Set M, F '' (A ∩ O) = ι ⁻¹' A := fun A => by
    ext n
    refine ⟨?_, fun hn => ⟨ι n, ⟨hn, hO.subset (mem_range_self n)⟩,
      leftInverse_invFun hι.injective n⟩⟩
    rintro ⟨x, ⟨hx, hxO⟩, rfl⟩
    obtain ⟨m, rfl⟩ := hO.symm.subset hxO
    rwa [mem_preimage, show F (ι m) = m from leftInverse_invFun hι.injective m]
  have hu : F '' O = univ := eq_univ_of_forall fun n =>
    ⟨ι n, hO.subset (mem_range_self n), leftInverse_invFun hι.injective n⟩
  rw [him, him, hu] at C'
  exact ⟨C'⟩

variable {C : Crossing (ι ⁻¹' S) (ι ⁻¹' B) univ}

/-- The cross arcs of the carried crossing, read in the source. -/
theorem symm_crossLeft (p) (b : Ioo (-1 : ℝ) 1) :
    (slice hι hO S).symm ((crossingImage hι hO C).crossLeft (p, b)) =
      C.crossLeft ((slice hι hO (S ∩ B)).symm p, b) :=
  (slice hι hO S).symm_apply_eq.2 (Subtype.ext rfl)

/-- The cross arcs of the crossing, read in the range. -/
theorem crossLeft_slice (p) (b : Ioo (-1 : ℝ) 1) :
    (crossingImage hι hO C).crossLeft (slice hι hO (S ∩ B) p, b) =
      slice hι hO S (C.crossLeft (p, b)) :=
  Subtype.ext (congrArg (fun p => ι (C.tube (p, ⟨0, by simp⟩, b)))
    ((slice hι hO (S ∩ B)).symm_apply_apply p))

/-- The domain of the pairing of a carried pinch, read in the source. -/
theorem symm_mem_union (P : C.Pinch) {y} (hy : y ∈ slice hι hO S '' P.part ∪
      (crossingImage hι hO C).crossLeft '' (((slice hι hO (S ∩ B)).symm ⁻¹' P.rim) ×ˢ
        {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < P.width})) :
    (slice hι hO S).symm y ∈ P.part ∪ C.crossLeft '' (P.rim ×ˢ
      {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < P.width}) := by
  rcases hy with ⟨z, hz, rfl⟩ | ⟨⟨p, b⟩, hpb, rfl⟩
  · exact .inl (by rwa [Homeomorph.symm_apply_apply])
  · exact .inr ⟨_, hpb, (symm_crossLeft hι hO p b).symm⟩

/-- A pinch, carried onto the range. -/
def pinchImage (P : C.Pinch) : (crossingImage hι hO C).Pinch where
  rim := (slice hι hO (S ∩ B)).symm ⁻¹' P.rim
  isClopen_rim := P.isClopen_rim.preimage (slice hι hO (S ∩ B)).symm.continuous
  width := P.width
  width_pos := P.width_pos
  width_le := P.width_le
  part := slice hι hO S '' P.part
  isCompact_part := P.isCompact_part.image (slice hι hO S).continuous
  pair y := slice hι hO B (P.pair ((slice hι hO S).symm y))
  continuousOn_pair := (slice hι hO B).continuous.comp_continuousOn
    (P.continuousOn_pair.comp (slice hι hO S).symm.continuous.continuousOn
      fun _ hy => symm_mem_union hι hO P hy)
  injOn_pair := fun _ hy _ hz h => (slice hι hO S).symm.injective
    (P.injOn_pair (symm_mem_union hι hO P hy) (symm_mem_union hι hO P hz)
      ((slice hι hO B).injective h))
  pair_crossLeft p hp b hb := by
    refine Subtype.ext (?_ : ι _ = ι _)
    rw [symm_crossLeft, P.pair_crossLeft _ hp b hb]
    rfl
  mem_part_iff p hp b hb := by
    rw [← P.mem_part_iff _ hp b hb, ← symm_crossLeft]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (by rwa [Homeomorph.symm_apply_apply]),
      fun h => ⟨_, h, Homeomorph.apply_symm_apply _ _⟩⟩
  frontier_part := by
    rw [← (slice hι hO S).image_frontier]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := P.frontier_part hy
    exact ⟨(slice hι hO (S ∩ B) p, b),
      ⟨mem_preimage.2 (mem_of_eq_of_mem ((slice hι hO (S ∩ B)).symm_apply_apply p) hp), hb⟩,
      crossLeft_slice hι hO p b⟩
  pair_mem := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    rw [Homeomorph.symm_apply_apply] at h
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := P.pair_mem y hy y' hy' (hι.injective h)
    exact ⟨(slice hι hO (S ∩ B) p, b),
      ⟨mem_preimage.2 (mem_of_eq_of_mem ((slice hι hO (S ∩ B)).symm_apply_apply p) hp), hb⟩,
      crossLeft_slice hι hO p b⟩

/-- A carried pinch has the depths of the pinch. -/
theorem depth_pinchImage (P : C.Pinch) (y) :
    (pinchImage hι hO P).depth (slice hι hO S y) = P.depth y := by
  by_cases h : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := h
    rw [P.depth_crossLeft hp hb]
    refine (congrArg (pinchImage hι hO P).depth (crossLeft_slice hι hO p b).symm).trans ?_
    exact (pinchImage hι hO P).depth_crossLeft
      (mem_preimage.2 (mem_of_eq_of_mem ((slice hι hO (S ∩ B)).symm_apply_apply p) hp)) hb
  · have h' : slice hι hO S y ∉ (pinchImage hι hO P).band := fun ⟨⟨p, b⟩, ⟨hp, hb⟩, e⟩ =>
      h ⟨((slice hι hO (S ∩ B)).symm p, b), ⟨hp, hb⟩,
        by rw [← symm_crossLeft hι hO, e, Homeomorph.symm_apply_apply]⟩
    have hp : slice hι hO S y ∈ (pinchImage hι hO P).part ↔ y ∈ P.part :=
      ⟨fun ⟨z, hz, e⟩ => (slice hι hO S).injective e ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
    simp only [Crossing.Pinch.depth, dif_neg h, dif_neg h']
    classical
    exact if_congr hp rfl rfl

include hι hO in
/-- A filling of a pinch, read in the range: the region, the part and its pairs are carried. -/
theorem exists_filling_image {P : C.Pinch} {f : ↥(ι ⁻¹' S ∩ univ) × ℝ → N} (hf : P.IsFilling f) :
    ∃ (C' : Crossing S B O) (Q : C'.Pinch) (g : ↥(S ∩ O) × ℝ → M), Q.IsFilling g ∧
      g '' Q.region = ι '' (f '' P.region) ∧
      Subtype.val '' Q.part = ι '' (Subtype.val '' P.part) ∧
      (fun y => (Q.pair y : M)) '' Q.part = ι '' ((fun y => (P.pair y : N)) '' P.part) := by
  set Q := pinchImage hι hO P
  set e := slice hι hO S
  let g : ↥(S ∩ O) × ℝ → M := fun q => ι (f (e.symm q.1, q.2))
  have hd : ∀ y, Q.depth y = P.depth (e.symm y) := fun y => by
    conv_lhs => rw [← e.apply_symm_apply y]
    exact depth_pinchImage hι hO P _
  have hreg : ∀ q, q ∈ Q.region ↔ (e.symm q.1, q.2) ∈ P.region := fun q => by
    show 0 ≤ q.2 ∧ q.2 ≤ Q.depth q.1 ↔ 0 ≤ q.2 ∧ q.2 ≤ P.depth (e.symm q.1)
    rw [hd]
  have himg : g '' Q.region = ι '' (f '' P.region) := by
    rw [image_image]
    ext x
    refine ⟨fun ⟨q, hq, hx⟩ => ⟨_, (hreg q).1 hq, hx⟩, fun ⟨q, hq, hx⟩ => ⟨(e q.1, q.2), ?_, ?_⟩⟩
    · rw [hreg, e.symm_apply_apply]
      exact hq
    · simpa [g] using hx
  refine ⟨crossingImage hι hO C, Q, g, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, himg, ?_, ?_⟩
  · exact hι.continuous.comp_continuousOn (hf.continuousOn.comp
      (e.symm.continuous.prodMap continuous_id).continuousOn fun q hq => (hreg q).1 hq)
  · refine fun a ha b hb h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (hf.injOn ((hreg a).1 ha) ((hreg b).1 hb) (hι.injective h))
    exact Prod.ext (e.symm.injective h1) h2
  · exact fun q _ => hO.subset (mem_range_self _)
  · rintro _ ⟨y, hy, rfl⟩
    simp only [g, e, Homeomorph.symm_apply_apply, hf.apply_zero y hy]
    rfl
  · rintro _ ⟨y, hy, rfl⟩
    simp only [g, e, hd, Homeomorph.symm_apply_apply, hf.apply_depth y hy]
    exact congrArg (fun y => ι (P.pair y : N)) (e.symm_apply_apply y).symm
  · rintro _ ⟨y, hy, rfl⟩ hy'
    rw [hd, e.symm_apply_apply] at hy'
    filter_upwards [hf.left_mem y hy hy'] with t ht
    rw [himg, show (crossingImage hι hO C).left (e y, halfClamp t) =
      ι (C.left (y, halfClamp t)) from congrArg (fun y => ι (C.left (y, halfClamp t)))
        (e.symm_apply_apply y)]
    exact mem_image_of_mem ι ht
  · rintro _ ⟨y, hy, rfl⟩ hy'
    rw [hd, e.symm_apply_apply] at hy'
    filter_upwards [hf.right_mem y hy hy'] with t ht
    rw [himg, show (crossingImage hι hO C).right (Q.pair (e y), halfClamp t) =
      ι (C.right (P.pair y, halfClamp t)) from
        congrArg (fun z => ι (C.right (z, halfClamp t))) (((slice hι hO B).symm_apply_apply
          (P.pair (e.symm (e y)))).trans (by rw [e.symm_apply_apply]))]
    exact mem_image_of_mem ι ht
  · show Subtype.val '' (e '' P.part) = _
    rw [image_image, image_image]
    rfl
  · show (fun y => (Q.pair y : M)) '' (e '' P.part) = _
    rw [image_image, image_image]
    exact image_congr fun y hy => congrArg (fun y => ι (P.pair y : N)) (e.symm_apply_apply y)

/-- If the filled region meets the second set in pairs of points of the part only, it does so on
the upper graph alone. -/
theorem eq_depth_of_image_inter_subset {X : Type*} [TopologicalSpace X] {A A' U : Set X}
    {C : Crossing A A' U} {P : C.Pinch} {f : ↥(A ∩ U) × ℝ → X} (hf : P.IsFilling f)
    (h : f '' P.region ∩ A' ⊆ (fun y => (P.pair y : X)) '' P.part) :
    ∀ q ∈ P.region, f q ∈ A' → q.2 = P.depth q.1 := by
  intro q hq hA
  obtain ⟨y, hy, he⟩ := h ⟨mem_image_of_mem f hq, hA⟩
  obtain rfl := hf.injOn (show (y, P.depth y) ∈ P.region from
    ⟨(P.depth_nonneg_iff y).2 hy, le_rfl⟩) hq ((hf.apply_depth y hy).trans he)
  rfl

end NormalSurfaces.TorusUniqueness

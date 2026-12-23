/-
A cone move that creates no crossing is an ambient isotopy.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone
import Canon.Lemmas.MarkedSurface.GeneralPosition.HalfCone
import Canon.Lemmas.MarkedSurface.GeneralPosition.CentredImplant
import Canon.Lemmas.MarkedSurface.GeneralPosition.CentredHalfImplant
import Canon.Lemmas.MarkedSurface.GeneralPosition.PlanarHalfPlanar

/-!
# A cone move without crossings is an ambient isotopy

Let `L'` come from `L` by a cone move at the marked point `m` relative to `K`, and let `L'`
meet `K` where `L` does.  In the chart of the move the rays of `K` and the arcs of `L'` form a
cone of arcs from the centre to the unit circle, which meet in the centre only.  The cone lemma
gives one homeomorphism of the plane, the identity off the open unit disc, that fixes the rays of
`K` as sets and carries the rays of `L` onto the arcs of `L'`; implanted in the surface it moves
`K ∪ L` onto `K ∪ L'` by an ambient isotopy.

## Main results

* `MarkedSurface.isArc_conePicture`, `MarkedSurface.eq_union_of_conePicture`: the two parts of
  the argument that do not depend on the kind of the chart.
* `MarkedSurface.ambientIsotopic_union_of_planar`: the case of a planar chart.
* `MarkedSurface.ambientIsotopic_union_of_halfPlanar`: the case of a half-planar chart.  Here
  the arcs of `L'` must not touch the bounding line of the half-plane off the centre; they do
  not when `L'` is a curve diagram, because a point with a planar chart has no half-planar chart
  that sends it to the bounding line.
* `MarkedSurface.IsConeMove.ambientIsotopic_union`: the statement for a cone move.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Stars and radii -/

/-- A homeomorphism of the plane that fixes every point off the open unit disc maps the closed
unit disc onto itself. -/
theorem norm_apply_le_one_iff {H : ℂ ≃ₜ ℂ} (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) {z : ℂ} :
    ‖H z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  constructor
  · intro h
    by_contra hz
    rw [hH z (not_le.1 hz).le] at h
    exact hz h
  · intro h
    by_contra hz
    have h1 : H (H z) = H z := hH (H z) (not_le.1 hz).le
    rw [H.injective h1] at hz
    exact hz h

/-- The part in the closed unit disc of a star with unit directions is the union of its
radii. -/
theorem star_inter_closedBall {d : Finset ℂ} (hd : ∀ u ∈ d, ‖u‖ = 1) :
    star d ∩ closedBall 0 1 = ⋃ u ∈ d, segment ℝ 0 u := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, exists_prop, HalfCone.mem_segment_zero,
    mem_closedBall_zero_iff]
  constructor
  · rintro ⟨⟨u, hu, t, ht, rfl⟩, hz⟩
    rw [norm_mul, hd u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hz
    exact ⟨u, hu, t, ht, hz, Complex.real_smul⟩
  · rintro ⟨u, hu, s, hs0, hs1, rfl⟩
    refine ⟨⟨u, hu, s, hs0, Complex.real_smul⟩, ?_⟩
    rw [norm_smul, hd u hu, mul_one, Real.norm_of_nonneg hs0]
    exact hs1

/-- A radius of a star lies in the star. -/
theorem segment_subset_star {d : Finset ℂ} (hd : ∀ u ∈ d, ‖u‖ = 1) {u : ℂ} (hu : u ∈ d) :
    segment ℝ 0 u ⊆ star d := fun _ hz =>
  ((star_inter_closedBall hd).symm ▸ mem_biUnion hu hz : _ ∈ star d ∩ closedBall 0 1).1

/-- Two stars with disjoint sets of unit directions meet in the origin only. -/
theorem star_inter_star_subset {d d' : Finset ℂ} (hdd : Disjoint d d')
    (hd : ∀ u ∈ d ∪ d', ‖u‖ = 1) : star d ∩ star d' ⊆ {0} := by
  rintro z ⟨⟨u, hu, t, ht, rfl⟩, ⟨v, hv, s, hs, hz⟩⟩
  have hts : t = s := by
    have h := congrArg norm hz
    rwa [norm_mul, norm_mul, hd u (Finset.mem_union_left _ hu), hd v (Finset.mem_union_right _ hv),
      mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg hs] at h
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rw [← hts] at hz
    exact absurd (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht0) hz)
      fun huv => Finset.disjoint_left.1 hdd hu (huv ▸ hv)

/-! ### The picture of a cone move in a chart

The chart of a cone move is a planar or a half-planar chart.  The next two statements are about
an injective map `φ` from a subset `U` of the surface to the plane, the chart followed, in the
half-planar case, by the inclusion of the closed upper half-plane. -/

section Picture

variable {K L L' U A X : Set S} {m : S} {dK dL : Finset ℂ} {φ : S → ℂ} {arc : ℂ → Set S}
  {a : ℂ → Set ℂ}

omit [TopologicalSpace S] in
/-- The arcs of `L'` lie in the domain of the picture. -/
private theorem arc_subset (hL' : L' ∩ (U ∩ φ ⁻¹' closedBall 0 1) = ⋃ v ∈ dL, arc v) {v : ℂ}
    (hv : v ∈ dL) : arc v ⊆ L' ∩ (U ∩ φ ⁻¹' closedBall 0 1) :=
  hL' ▸ subset_biUnion_of_mem (u := fun v => arc v) hv

/-- **The cone of a cone move.**  In the picture of a cone move that creates no common point
of `K` and `L'`, the radii of `K` and the pictures of the arcs of `L'` are arcs from the centre
to the unit circle, which they meet in their end points only, and any two of them meet in the
centre only. -/
theorem isArc_conePicture (hdd : Disjoint dK dL) (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1)
    (hφc : ContinuousOn φ U) (hφ : InjOn φ U) (hm : φ m = 0)
    (hK : φ '' (K ∩ U) = star dK ∩ φ '' U) (hL : φ '' (L ∩ U) = star dL ∩ φ '' U)
    (hA : A ⊆ φ ⁻¹' ball 0 1) (hLA : L' \ A = L \ A)
    (harc : ∀ v ∈ dL, ∃ x ∈ U, φ x = v ∧ Jordan.IsArc (arc v) m x)
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ (U ∩ φ ⁻¹' closedBall 0 1) = ⋃ v ∈ dL, arc v) (h : K ∩ L' = K ∩ L)
    (haK : ∀ u ∈ dK, a u = segment ℝ 0 u) (haL : ∀ v ∈ dL, a v = φ '' arc v) :
    (∀ v ∈ dK ∪ dL, Jordan.IsArc (a v) 0 v ∧ a v ⊆ ball 0 1 ∪ {v}) ∧
      ∀ v ∈ dK ∪ dL, ∀ w ∈ dK ∪ dL, v ≠ w → a v ∩ a w = {0} := by
  have hnK : ∀ u ∈ dK, ‖u‖ = 1 := fun u hu => hn u (Finset.mem_union_left _ hu)
  have hnL : ∀ v ∈ dL, ‖v‖ = 1 := fun v hv => hn v (Finset.mem_union_right _ hv)
  have hsub : ∀ v ∈ dL, arc v ⊆ L' ∩ (U ∩ φ ⁻¹' closedBall 0 1) := fun v hv => arc_subset hL' hv
  have hsubU : ∀ v ∈ dL, arc v ⊆ U := fun v hv x hx => (hsub v hv hx).2.1
  have hmem : ∀ v ∈ dL, m ∈ arc v := fun v hv => by
    obtain ⟨x, -, -, hx⟩ := harc v hv
    exact hx.left_mem
  -- a point of `L` in the domain has its picture in the star of `L`
  have hLstar : ∀ x ∈ L, x ∈ U → φ x ∈ star dL := fun x hx hxU =>
    (hL ▸ mem_image_of_mem φ (⟨hx, hxU⟩ : x ∈ L ∩ U) : φ x ∈ star dL ∩ φ '' U).1
  -- a point of the domain whose picture is in the star of `K` is a point of `K`
  have hKstar : ∀ x ∈ U, φ x ∈ star dK → x ∈ K := fun x hxU hx => by
    obtain ⟨x', hx', he⟩ : φ x ∈ φ '' (K ∩ U) := hK ▸ ⟨hx, mem_image_of_mem φ hxU⟩
    exact hφ hx'.2 hxU he ▸ hx'.1
  have harcL : ∀ v ∈ dL, Jordan.IsArc (φ '' arc v) 0 v := fun v hv => by
    obtain ⟨x, -, hxv, hx⟩ := harc v hv
    have := hx.image (hφc.mono (hsubU v hv)) (hφ.mono (hsubU v hv))
    rwa [hm, hxv] at this
  have hballL : ∀ v ∈ dL, φ '' arc v ⊆ ball 0 1 ∪ {v} := by
    rintro v hv _ ⟨x, hx, rfl⟩
    have hx' := hsub v hv hx
    have hx1 : ‖φ x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx'.2.2
    rcases hx1.lt_or_eq with hlt | heq
    · exact Or.inl (mem_ball_zero_iff.2 hlt)
    · refine Or.inr ?_
      have hxA : x ∉ A := fun hxA => (mem_ball_zero_iff.1 (hA hxA)).ne heq
      have hxL : x ∈ L := ((hLA ▸ ⟨hx'.1, hxA⟩ : x ∈ L \ A)).1
      obtain ⟨w, hw, t, ht, hxw⟩ := hLstar x hxL hx'.2.1
      have ht1 : t = 1 := by
        rw [hxw, norm_mul, hnL w hw, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at heq
        exact heq
      rw [ht1, Complex.ofReal_one, one_mul] at hxw
      by_contra hne
      obtain ⟨y, hyU, hyw, hy⟩ := harc w hw
      have hxy : x = y := hφ hx'.2.1 hyU (hxw.trans hyw.symm)
      have hxm : x ∈ ({m} : Set S) := by
        rw [← hdisj v hv w hw fun hvw => hne (by rw [mem_singleton_iff, hxw, hvw])]
        exact ⟨hx, hxy ▸ hy.right_mem⟩
      rw [mem_singleton_iff.1 hxm, hm, norm_zero] at heq
      exact zero_ne_one heq
  have hKK : ∀ u ∈ dK, ∀ u' ∈ dK, u ≠ u' → segment ℝ 0 u ∩ segment ℝ 0 u' = {0} := by
    intro u hu u' hu' hne
    refine Subset.antisymm (fun z hz => ?_)
      (singleton_subset_iff.2 ⟨left_mem_segment ℝ 0 u, left_mem_segment ℝ 0 u'⟩)
    have h1 : ∀ w ∈ ({u} : Finset ℂ), ‖w‖ = 1 := fun w hw => by
      rw [Finset.mem_singleton.1 hw]
      exact hnK u hu
    have h2 : ∀ w ∈ ({u'} : Finset ℂ), ‖w‖ = 1 := fun w hw => by
      rw [Finset.mem_singleton.1 hw]
      exact hnK u' hu'
    refine star_inter_star_subset (Finset.disjoint_singleton.2 hne) (fun w hw => ?_)
      ⟨segment_subset_star h1 (Finset.mem_singleton_self u) hz.1,
        segment_subset_star h2 (Finset.mem_singleton_self u') hz.2⟩
    rcases Finset.mem_union.1 hw with hw | hw
    · exact h1 w hw
    · exact h2 w hw
  have hLL : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → φ '' arc v ∩ φ '' arc w = {0} := by
    intro v hv w hw hne
    rw [← hφ.image_inter (hsubU v hv) (hsubU w hw), hdisj v hv w hw hne, image_singleton, hm]
  have hKL : ∀ u ∈ dK, ∀ v ∈ dL, segment ℝ 0 u ∩ φ '' arc v = {0} := by
    intro u hu v hv
    refine Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨left_mem_segment ℝ 0 u, ⟨m, hmem v hv, hm⟩⟩)
    rintro _ ⟨hz, ⟨x, hx, rfl⟩⟩
    have hx' := hsub v hv hx
    have hxK : x ∈ K := hKstar x hx'.2.1 (segment_subset_star hnK hu hz)
    have hxL : x ∈ L := (h ▸ (⟨hxK, hx'.1⟩ : x ∈ K ∩ L') : x ∈ K ∩ L).2
    exact star_inter_star_subset hdd hn
      ⟨segment_subset_star hnK hu hz, hLstar x hxL hx'.2.1⟩
  refine ⟨fun v hv => ?_, fun v hv w hw hne => ?_⟩
  · rcases Finset.mem_union.1 hv with hv | hv
    · rw [haK v hv]
      exact ⟨HalfCone.isArc_segment_zero fun h0 => by simpa [h0] using hnK v hv,
        HalfCone.segment_subset_ball_union (hnK v hv)⟩
    · rw [haL v hv]
      exact ⟨harcL v hv, hballL v hv⟩
  · rcases Finset.mem_union.1 hv with hv | hv <;> rcases Finset.mem_union.1 hw with hw | hw
    · rw [haK v hv, haK w hw]
      exact hKK v hv w hw hne
    · rw [haK v hv, haL w hw]
      exact hKL v hv w hw
    · rw [haL v hv, haK w hw, inter_comm]
      exact hKL w hw v hv
    · rw [haL v hv, haL w hw]
      exact hLL v hv w hw hne

omit [TopologicalSpace S] in
/-- **The picture of the moved union.**  Let `H` be a homeomorphism of the plane, the identity
off the open unit disc, that maps every radius of `K` onto itself and every radius of `L` onto
the picture of the corresponding arc of `L'`.  A set `X` which agrees with `K ∪ L` off the disc
of the chart and whose picture is the image under `H` of the picture of `K ∪ L` is `K ∪ L'`. -/
theorem eq_union_of_conePicture (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (hφ : InjOn φ U)
    (hK : φ '' (K ∩ U) = star dK ∩ φ '' U) (hL : φ '' (L ∩ U) = star dL ∩ φ '' U)
    (hseg : ∀ v ∈ dK ∪ dL, segment ℝ 0 v ⊆ φ '' U)
    (hA : A ⊆ U ∩ φ ⁻¹' closedBall 0 1) (hLA : L' \ A = L \ A)
    (hL' : L' ∩ (U ∩ φ ⁻¹' closedBall 0 1) = ⋃ v ∈ dL, arc v) {H : ℂ ≃ₜ ℂ}
    (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) (hHK : ∀ u ∈ dK, H '' segment ℝ 0 u = segment ℝ 0 u)
    (hHL : ∀ v ∈ dL, H '' segment ℝ 0 v = φ '' arc v)
    (hX : X \ (U ∩ φ ⁻¹' closedBall 0 1) = (K ∪ L) \ (U ∩ φ ⁻¹' closedBall 0 1))
    (hXφ : φ '' (X ∩ U) = H '' (φ '' ((K ∪ L) ∩ U))) : X = K ∪ L' := by
  have hnK : ∀ u ∈ dK, ‖u‖ = 1 := fun u hu => hn u (Finset.mem_union_left _ hu)
  have hnL : ∀ v ∈ dL, ‖v‖ = 1 := fun v hv => hn v (Finset.mem_union_right _ hv)
  have himg : φ '' ((K ∪ L) ∩ U) = (star dK ∪ star dL) ∩ φ '' U := by
    rw [union_inter_distrib_right, image_union, hK, hL, union_inter_distrib_right]
  ext x
  by_cases hxD : x ∈ U ∩ φ ⁻¹' closedBall 0 1
  · obtain ⟨hxU, hx1⟩ := hxD
    have hx1' : ‖φ x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx1
    have key : x ∈ X ↔ φ x ∈ H '' (φ '' ((K ∪ L) ∩ U)) := by
      rw [← hXφ]
      exact ⟨fun hx => mem_image_of_mem φ ⟨hx, hxU⟩, fun ⟨x', hx', he⟩ => hφ hx'.2 hxU he ▸ hx'.1⟩
    have hKx : x ∈ K ↔ φ x ∈ star dK := by
      constructor
      · intro hx
        exact (hK ▸ mem_image_of_mem φ (⟨hx, hxU⟩ : x ∈ K ∩ U) : φ x ∈ star dK ∩ φ '' U).1
      · intro hx
        obtain ⟨x', hx', he⟩ : φ x ∈ φ '' (K ∩ U) := hK ▸ ⟨hx, mem_image_of_mem φ hxU⟩
        exact hφ hx'.2 hxU he ▸ hx'.1
    rw [key, himg]
    constructor
    · rintro ⟨w, hw, hwx⟩
      have hw1 : w ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 ((norm_apply_le_one_iff hH).1 (hwx ▸ hx1'))
      rcases hw.1 with hwK | hwL
      · have hw' : w ∈ ⋃ u ∈ dK, segment ℝ 0 u := star_inter_closedBall hnK ▸ ⟨hwK, hw1⟩
        obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hw'
        have : φ x ∈ segment ℝ 0 u := hHK u hu ▸ hwx ▸ mem_image_of_mem H hwu
        exact Or.inl (hKx.2 (segment_subset_star hnK hu this))
      · have hw' : w ∈ ⋃ v ∈ dL, segment ℝ 0 v := star_inter_closedBall hnL ▸ ⟨hwL, hw1⟩
        obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 hw'
        obtain ⟨x', hx', he⟩ : φ x ∈ φ '' arc v := hHL v hv ▸ hwx ▸ mem_image_of_mem H hwv
        have hx'' := arc_subset hL' hv hx'
        exact Or.inr (hφ hx''.2.1 hxU he ▸ hx''.1)
    · rintro (hxK | hxL')
      · have hx' : φ x ∈ ⋃ u ∈ dK, segment ℝ 0 u :=
          star_inter_closedBall hnK ▸ ⟨hKx.1 hxK, hx1⟩
        obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx'
        obtain ⟨w, hw, hwx⟩ : φ x ∈ H '' segment ℝ 0 u := (hHK u hu).symm ▸ hxu
        exact ⟨w, ⟨Or.inl (segment_subset_star hnK hu hw),
          hseg u (Finset.mem_union_left _ hu) hw⟩, hwx⟩
      · have hx' : x ∈ ⋃ v ∈ dL, arc v := hL' ▸ ⟨hxL', hxU, hx1⟩
        obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx'
        obtain ⟨w, hw, hwx⟩ : φ x ∈ H '' segment ℝ 0 v :=
          (hHL v hv).symm ▸ mem_image_of_mem φ hxv
        exact ⟨w, ⟨Or.inr (segment_subset_star hnL hv hw),
          hseg v (Finset.mem_union_right _ hv) hw⟩, hwx⟩
  · have hxA : x ∉ A := fun hxA => hxD (hA hxA)
    have h1 : x ∈ X ↔ x ∈ K ∪ L :=
      ⟨fun hx => ((hX ▸ ⟨hx, hxD⟩ : x ∈ (K ∪ L) \ (U ∩ φ ⁻¹' closedBall 0 1))).1,
        fun hx => ((hX.symm ▸ ⟨hx, hxD⟩ : x ∈ X \ (U ∩ φ ⁻¹' closedBall 0 1))).1⟩
    have h2 : x ∈ L ↔ x ∈ L' :=
      ⟨fun hx => ((hLA.symm ▸ ⟨hx, hxA⟩ : x ∈ L' \ A)).1,
        fun hx => ((hLA ▸ ⟨hx, hxA⟩ : x ∈ L \ A)).1⟩
    rw [h1, mem_union, mem_union, h2]

end Picture

/-! ### The planar case -/

/-- **A cone move in a planar chart that creates no crossing is an ambient isotopy.** -/
theorem ambientIsotopic_union_of_planar [T2Space S] {K L L' : Set S} {m : S} {dK dL : Finset ℂ}
    (hdd : Disjoint dK dL) (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (e : OpenPartialHomeomorph S ℂ)
    (hm : e m = 0) (hball : closedBall 0 1 ⊆ e.target)
    (hM : e.source ∩ M = {m}) (hK : e '' (K ∩ e.source) = star dK ∩ e.target)
    (hL : e '' (L ∩ e.source) = star dL ∩ e.target) {A : Set ℂ} (hA : A ⊆ ball 0 1)
    (hLA : L' \ e.symm '' A = L \ e.symm '' A) {arc : ℂ → Set S}
    (harc : ∀ v ∈ dL, Jordan.IsArc (arc v) m (e.symm v))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ e.symm '' closedBall 0 1 = ⋃ v ∈ dL, arc v) (h : K ∩ L' = K ∩ L) :
    AmbientIsotopic M (K ∪ L) (K ∪ L') := by
  classical
  have hD : e.symm '' closedBall 0 1 = e.source ∩ e ⁻¹' closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hball hz), by rwa [mem_preimage, e.right_inv (hball hz)]⟩
    · rintro ⟨hx, hx1⟩
      exact ⟨e x, hx1, e.left_inv hx⟩
  have hAs : e.symm '' A ⊆ e.source ∩ e ⁻¹' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt : z ∈ e.target := hball (ball_subset_closedBall (hA hz))
    exact ⟨e.map_target hzt, by rw [mem_preimage, e.right_inv hzt]; exact hA hz⟩
  rw [hD] at hL'
  rw [← e.image_source_eq_target] at hK hL
  obtain ⟨a, haK, haL⟩ : ∃ a : ℂ → Set ℂ, (∀ u ∈ dK, a u = segment ℝ 0 u) ∧
      ∀ v ∈ dL, a v = e '' arc v :=
    ⟨fun v => if v ∈ dK then segment ℝ 0 v else e '' arc v, fun u hu => if_pos hu,
      fun v hv => if_neg (Finset.disjoint_right.1 hdd hv)⟩
  obtain ⟨ha, had⟩ := isArc_conePicture hdd hn e.continuousOn e.injOn hm hK hL
    (hAs.trans inter_subset_right) hLA
    (fun v hv => ⟨e.symm v, e.map_target (hball (mem_closedBall_zero_iff.2 (hn v
        (Finset.mem_union_right _ hv)).le)),
      e.right_inv (hball (mem_closedBall_zero_iff.2 (hn v (Finset.mem_union_right _ hv)).le)),
      harc v hv⟩)
    hdisj hL' h haK haL
  obtain ⟨H, hH, hH0, hHa⟩ := exists_homeomorph_cone
    (fun j : {v // v ∈ dK ∪ dL} => (j : ℂ)) (fun j => hn j j.2) Subtype.val_injective
    (fun j => a j) (fun j => (ha j j.2).1) (fun j => (ha j j.2).2)
    (fun i j hij => had i i.2 j j.2 fun hv => hij (Subtype.ext hv))
  obtain ⟨X, hiso, hX, hXe⟩ := ambientIsotopic_implant_closedBall (M := M) e hball
    (fun x hx _ => by rw [mem_singleton_iff.1 (hM ▸ hx : x ∈ ({m} : Set S)), hm]) H hH hH0
    (K ∪ L)
  rw [hD] at hX
  have hXeq : X = K ∪ L' := eq_union_of_conePicture hn e.injOn hK hL
    (fun v hv z hz => by
      rw [e.image_source_eq_target]
      rcases HalfCone.segment_subset_ball_union (hn v hv) hz with hz | hz
      · exact hball (ball_subset_closedBall hz)
      · rw [mem_singleton_iff.1 hz]
        exact hball (mem_closedBall_zero_iff.2 (hn v hv).le))
    (hAs.trans (inter_subset_inter_right _ (preimage_mono ball_subset_closedBall))) hLA hL' hH
    (fun u hu => (hHa ⟨u, Finset.mem_union_left _ hu⟩).trans (haK u hu))
    (fun v hv => (hHa ⟨v, Finset.mem_union_right _ hv⟩).trans (haL v hv)) hX hXe
  rw [← hXeq]
  exact hiso

/-! ### The half-planar case -/

/-- An open subset of the plane that contains a point of the real axis is not contained in the
closed upper half-plane. -/
theorem not_subset_halfPlane_of_isOpen_of_im_eq_zero {W : Set ℂ} (hW : IsOpen W) {w : ℂ}
    (hw : w ∈ W) (hw0 : w.im = 0) : ¬ W ⊆ halfPlane := fun hsub =>
  not_subset_halfPlane_of_isOpen (hW.preimage (continuous_add_const w))
    (by rwa [mem_preimage, zero_add]) fun z hz => by
      have h : 0 ≤ (z + w).im := hsub hz
      rwa [Complex.add_im, hw0, add_zero] at h

/-- A point of a curve diagram in the domain of a half-planar chart, other than a marked point,
is mapped by the chart off the bounding line of the half-plane. -/
theorem IsCurveDiagram.im_pos_of_notMem {K : Set S} (hK : IsCurveDiagram M K)
    (e : OpenPartialHomeomorph S halfPlane) {x : S} (hx : x ∈ K) (hxe : x ∈ e.source)
    (hxM : x ∉ M) : 0 < (e x : ℂ).im := by
  refine lt_of_le_of_ne (e x).2 fun h0 => ?_
  obtain ⟨f, hxf, -⟩ : ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source ∧ True := by
    rcases hK.unmarked x hx hxM with ⟨f, hxf, -⟩ | ⟨f, hxf, -⟩
    · exact ⟨f, hxf, trivial⟩
    · exact ⟨f, hxf, trivial⟩
  refine not_subset_halfPlane_of_isOpen_of_im_eq_zero (isOpen_image_halfPlane_of_charts f e)
    ⟨x, ⟨hxe, hxf⟩, rfl⟩ h0.symm ?_
  rintro _ ⟨y, -, rfl⟩
  exact (e y).2

/-- **A cone move in a half-planar chart that creates no crossing is an ambient isotopy.** -/
theorem ambientIsotopic_union_of_halfPlanar [T2Space S] {K L L' : Set S} {m : S}
    {dK dL : Finset ℂ} (hL's : IsCurveDiagram M L') (hdd : Disjoint dK dL)
    (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (e : OpenPartialHomeomorph S halfPlane)
    (hm : (e m : ℂ) = 0)
    (hball : {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ e.target) (hM : e.source ∩ M = {m})
    (him : ∀ v ∈ dK ∪ dL, 0 < v.im)
    (hK : e '' (K ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dK ∩ e.target)
    (hL : e '' (L ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dL ∩ e.target)
    {A : Set halfPlane} (hA : A ⊆ {z : halfPlane | ‖(z : ℂ)‖ < 1})
    (hLA : L' \ e.symm '' A = L \ e.symm '' A) {arc : ℂ → Set S}
    (harc : ∀ v ∈ dL, ∃ z : halfPlane, (z : ℂ) = v ∧ Jordan.IsArc (arc v) m (e.symm z))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} = ⋃ v ∈ dL, arc v)
    (h : K ∩ L' = K ∩ L) : AmbientIsotopic M (K ∪ L) (K ∪ L') := by
  classical
  obtain ⟨φ, hφdef⟩ : ∃ φ : S → ℂ, φ = fun x => (e x : ℂ) := ⟨_, rfl⟩
  have hφc : ContinuousOn φ e.source := by
    rw [hφdef]
    exact continuous_subtype_val.comp_continuousOn e.continuousOn
  have hφ : InjOn φ e.source := fun x hx y hy hxy => by
    rw [hφdef] at hxy
    exact e.injOn hx hy (Subtype.ext hxy)
  have hφU : φ '' e.source = (fun z : halfPlane => (z : ℂ)) '' e.target := by
    rw [← e.image_source_eq_target, image_image, hφdef]
  have hstar : ∀ (T : Set S) (d : Finset ℂ),
      e '' (T ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star d ∩ e.target →
      φ '' (T ∩ e.source) = star d ∩ φ '' e.source := fun T d hT => by
    rw [hφU, ← image_preimage_inter, ← hT, image_image, hφdef]
  have hD : e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} = e.source ∩ φ ⁻¹' closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hball hz), ?_⟩
      rw [mem_preimage, hφdef, mem_closedBall_zero_iff]
      simp only [e.right_inv (hball hz)]
      exact hz
    · rintro ⟨hx, hx1⟩
      rw [mem_preimage, hφdef, mem_closedBall_zero_iff] at hx1
      exact ⟨e x, hx1, e.left_inv hx⟩
  have hAs : e.symm '' A ⊆ e.source ∩ φ ⁻¹' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt : z ∈ e.target := hball (le_of_lt (hA hz) : ‖(z : ℂ)‖ ≤ 1)
    refine ⟨e.map_target hzt, ?_⟩
    rw [mem_preimage, hφdef, mem_ball_zero_iff]
    simp only [e.right_inv hzt]
    exact hA hz
  have hmφ : φ m = 0 := by rw [hφdef]; exact hm
  rw [hD] at hL'
  have hK' := hstar K dK hK
  have hL'' := hstar L dL hL
  obtain ⟨a, haK, haL⟩ : ∃ a : ℂ → Set ℂ, (∀ u ∈ dK, a u = segment ℝ 0 u) ∧
      ∀ v ∈ dL, a v = φ '' arc v :=
    ⟨fun v => if v ∈ dK then segment ℝ 0 v else φ '' arc v, fun u hu => if_pos hu,
      fun v hv => if_neg (Finset.disjoint_right.1 hdd hv)⟩
  obtain ⟨ha, had⟩ := isArc_conePicture hdd hn hφc hφ hmφ hK' hL''
    (hAs.trans inter_subset_right) hLA
    (fun v hv => by
      obtain ⟨z, hzv, hz⟩ := harc v hv
      have hzt : z ∈ e.target :=
        hball (show ‖(z : ℂ)‖ ≤ 1 from hzv ▸ (hn v (Finset.mem_union_right _ hv)).le)
      refine ⟨e.symm z, e.map_target hzt, ?_, hz⟩
      rw [hφdef]
      simp only [e.right_inv hzt]
      exact hzv)
    hdisj hL' h haK haL
  -- the arcs of the cone meet the real axis in the centre only
  have hpos : ∀ v ∈ dK ∪ dL, ∀ z ∈ a v, 0 < z.im ∨ z = 0 := by
    intro v hv z hz
    rcases Finset.mem_union.1 hv with hvK | hvL
    · rw [haK v hvK, HalfCone.mem_segment_zero] at hz
      obtain ⟨s, hs0, -, rfl⟩ := hz
      rcases hs0.eq_or_lt with rfl | hs
      · exact Or.inr (zero_smul ℝ v)
      · refine Or.inl ?_
        rw [Complex.smul_im, smul_eq_mul]
        exact mul_pos hs (him v hv)
    · rw [haL v hvL] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hx' := arc_subset hL' hvL hx
      by_cases hxm : x = m
      · exact Or.inr (hxm ▸ hmφ)
      · refine Or.inl ?_
        rw [hφdef]
        exact hL's.im_pos_of_notMem e hx'.1 hx'.2.1 fun hxM =>
          hxm (mem_singleton_iff.1 (hM ▸ (⟨hx'.2.1, hxM⟩ : x ∈ e.source ∩ M)))
  obtain ⟨H, hH, hHa⟩ := exists_homeomorph_halfCone
    (fun j : {v // v ∈ dK ∪ dL} => (j : ℂ)) (fun j => hn j j.2) (fun j => him j j.2)
    Subtype.val_injective (fun j => a j) (fun j => (ha j j.2).1)
    (fun j z hz => by
      rcases hpos j j.2 z hz with hz0 | hz0
      · rcases (ha j j.2).2 hz with hz1 | hz1
        · exact Or.inl ⟨mem_ball_zero_iff.1 hz1, hz0⟩
        · exact Or.inr (Or.inr hz1)
      · exact Or.inr (Or.inl hz0))
    (fun i j hij => had i i.2 j j.2 fun hv => hij (Subtype.ext hv))
  obtain ⟨X, hiso, hX, hXe⟩ := ambientIsotopic_implant_halfDisc_image (M := M) e
    (fun z hz => hball hz)
    (fun x hx _ => by rw [mem_singleton_iff.1 (hM ▸ hx : x ∈ ({m} : Set S)), hm]) H hH (K ∪ L)
  rw [hD] at hX
  rw [← hφdef] at hXe
  have hXeq : X = K ∪ L' := eq_union_of_conePicture hn hφ hK' hL''
    (fun v hv z hz => by
      rw [hφU]
      obtain ⟨s, hs0, hs1, rfl⟩ := HalfCone.mem_segment_zero.1 hz
      have him' : 0 ≤ (s • v).im := by
        rw [Complex.smul_im, smul_eq_mul]
        exact mul_nonneg hs0 (him v hv).le
      refine ⟨⟨s • v, him'⟩, hball (show ‖s • v‖ ≤ 1 from ?_), rfl⟩
      rw [norm_smul, hn v hv, mul_one, Real.norm_of_nonneg hs0]
      exact hs1)
    (hAs.trans (inter_subset_inter_right _ (preimage_mono ball_subset_closedBall))) hLA hL'
    (fun z hz => hH z (Or.inl hz))
    (fun u hu => (hHa ⟨u, Finset.mem_union_left _ hu⟩).trans (haK u hu))
    (fun v hv => (hHa ⟨v, Finset.mem_union_right _ hv⟩).trans (haL v hv)) hX hXe
  rw [← hXeq]
  exact hiso

/-! ### The cone move -/

/-- **A cone move that creates no crossing is an ambient isotopy of the union.**  If `L'` comes
from `L` by a cone move relative to `K`, is a curve diagram, and meets `K` exactly where `L`
does, then `K ∪ L'` is ambient isotopic to `K ∪ L`. -/
theorem IsConeMove.ambientIsotopic_union [T2Space S] {K L L' : Set S} {m : S}
    (hL' : IsCurveDiagram M L') (hmove : IsConeMove M K L L' m) (h : K ∩ L' = K ∩ L) :
    AmbientIsotopic M (K ∪ L) (K ∪ L') := by
  obtain ⟨-, dK, dL, hdd, hn, hcase⟩ := hmove
  rcases hcase with ⟨e, -, hm, hball, hM, hK, hL, ⟨A, -, hA, hLA⟩, arc, harc, hdisj, hLarc⟩ |
    ⟨e, -, hm, hball, hM, him, hK, hL, ⟨A, -, hA, hLA⟩, arc, harc, hdisj, hLarc⟩
  · exact ambientIsotopic_union_of_planar hdd hn e hm hball hM hK hL hA hLA harc hdisj hLarc h
  · exact ambientIsotopic_union_of_halfPlanar hL' hdd hn e hm hball hM him hK hL hA hLA harc
      hdisj hLarc h

end MarkedSurface

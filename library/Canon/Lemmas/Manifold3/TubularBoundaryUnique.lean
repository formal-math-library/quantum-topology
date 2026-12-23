/-
Any two tubular neighbourhoods of a surface are carried to each other by a homeomorphism.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.TubularBoundaryFlow
import Canon.Lemmas.TopManifold.LocalConnectivity
import Mathlib.Topology.ExtendFrom

/-!
# Uniqueness of tubular neighbourhoods

Let `D₀` and `D` be boundaries of tubular neighbourhoods of the same surface `S`.  The flow across
`D₀` collapses the first neighbourhood onto `S` and maps its outside onto the complement of `S`;
the flow across `D` expands the complement of `S` to the outside of the second neighbourhood.  One
after the other, they carry the outside of the first neighbourhood to that of the second one.
This map extends to `D₀`: the outside is connected near a point of `D₀`, so it is carried to
one side of `S`.  Along the segments it extends to the neighbourhoods.

## Main results

* `Manifold3.IsTubularBoundary.exists_homeomorph`: any two boundaries of tubular neighbourhoods of
  a properly embedded surface of a 3-manifold are carried to each other by a homeomorphism of the
  3-manifold that fixes the surface.
-/

open Set Topology Filter

namespace Manifold3

namespace TubularBoundary

variable {M : Type*} [TopologicalSpace M] {S D : Set M}

namespace Flow

variable (T : Flow S D)

/-- The collapse of the neighbourhood onto `S`. -/
noncomputable def collapse : M → M := T.move fun s => max 0 (2 * s - 2)

/-- The inverse of the collapse, off `S`. -/
noncomputable def expand : M → M := T.move fun s => 1 + s / 2

/-- The collapse is continuous. -/
theorem continuous_collapse : Continuous T.collapse :=
  continuousOn_univ.1 (T.continuousOn_move (by fun_prop) (by norm_num) (Or.inl (by norm_num)))

/-- The expansion is continuous off `S`. -/
theorem continuousOn_expand : ContinuousOn T.expand Sᶜ :=
  T.continuousOn_move (by fun_prop) (by norm_num) (Or.inr disjoint_compl_left)

/-- The collapse along a segment. -/
theorem collapse_apply {x : D} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    T.collapse (T.k (x, s)) = T.k (x, max 0 (2 * s - 2)) :=
  T.move_apply hs fun _ => by norm_num

/-- The expansion along a segment. -/
theorem expand_apply {x : D} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 2) :
    T.expand (T.k (x, s)) = T.k (x, 1 + s / 2) :=
  T.move_apply (Ioc_subset_Icc_self hs) fun h => absurd h hs.1.ne'

/-- A point off the neighbourhood lies on a segment after the time `1`, or on no segment before its
end. -/
theorem exists_of_notMem_nhd {m : M} (hm : m ∉ T.nhd) :
    (∃ (x : D) (s : ℝ), s ∈ Ioc (1 : ℝ) 2 ∧ T.k (x, s) = m) ∨ m ∉ T.k '' univ ×ˢ Ico 0 2 := by
  by_cases h : m ∈ T.k '' univ ×ˢ Ico 0 2
  · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
    exact Or.inl ⟨x, s, ⟨not_le.1 fun h => hm ⟨_, ⟨mem_univ _, hs.1, h⟩, rfl⟩, hs.2.le⟩, rfl⟩
  · exact Or.inr h

/-- A point off `S` lies on a segment after the time `0`, or on no segment before its end. -/
theorem exists_of_notMem {m : M} (hm : m ∉ S) :
    (∃ (x : D) (s : ℝ), s ∈ Ioc (0 : ℝ) 2 ∧ T.k (x, s) = m) ∨ m ∉ T.k '' univ ×ˢ Ico 0 2 := by
  by_cases h : m ∈ T.k '' univ ×ˢ Ico 0 2
  · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
    refine Or.inl ⟨x, s, ⟨lt_of_le_of_ne hs.1 fun h => hm ?_, hs.2.le⟩, rfl⟩
    exact (T.apply_mem_iff ⟨hs.1, hs.2.le⟩).2 h.symm
  · exact Or.inr h

/-- The flow covers `S`. -/
theorem subset_flow : S ⊆ T.k '' univ ×ˢ Ico 0 2 := fun _ hm => by
  obtain ⟨x, rfl⟩ := T.range_zero.superset hm
  exact ⟨_, ⟨mem_univ _, le_rfl, two_pos⟩, rfl⟩

/-- The flow covers the neighbourhood. -/
theorem nhd_subset_flow : T.nhd ⊆ T.k '' univ ×ˢ Ico 0 2 :=
  image_mono (prod_mono subset_rfl fun _ h => ⟨h.1, h.2.trans_lt one_lt_two⟩)

/-- The collapse maps the outside of the neighbourhood to the complement of `S`, and the
expansion brings it back. -/
theorem collapse_notMem {m : M} (hm : m ∉ T.nhd) :
    T.collapse m ∉ S ∧ T.expand (T.collapse m) = m := by
  rcases T.exists_of_notMem_nhd hm with ⟨x, s, hs, rfl⟩ | h
  · have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hs.1], hs.2⟩
    have h1 : max 0 (2 * s - 2) = 2 * s - 2 := max_eq_right (by linarith [hs.1])
    have h2 : 2 * s - 2 ∈ Ioc (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [T.collapse_apply hs', h1, T.apply_mem_iff (Ioc_subset_Icc_self h2), T.expand_apply h2]
    exact ⟨h2.1.ne', by ring_nf⟩
  · have h1 : T.collapse m = m := T.move_of_notMem (by norm_num) h
    have h2 : T.expand m = m := T.move_of_notMem (by norm_num) h
    rw [h1, h2]
    exact ⟨fun hS => h (T.subset_flow hS), rfl⟩

/-- The expansion maps the complement of `S` to the outside of the neighbourhood, and the collapse
brings it back. -/
theorem expand_notMem {m : M} (hm : m ∉ S) :
    T.expand m ∉ T.nhd ∧ T.collapse (T.expand m) = m := by
  rcases T.exists_of_notMem hm with ⟨x, s, hs, rfl⟩ | h
  · have h2 : 1 + s / 2 ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [T.expand_apply hs, T.apply_mem_nhd_iff h2, T.collapse_apply h2,
      max_eq_right (by linarith [hs.1])]
    exact ⟨by linarith [hs.1], by ring_nf⟩
  · have h1 : T.collapse m = m := T.move_of_notMem (by norm_num) h
    have h2 : T.expand m = m := T.move_of_notMem (by norm_num) h
    rw [h2, h1]
    exact ⟨fun hS => h (T.nhd_subset_flow hS), rfl⟩

/-- Near a point of `S` the expansion is near one of the two points of `D` over it. -/
theorem tendsto_expand (y : D) :
    Tendsto T.expand (𝓝[Sᶜ] T.k (y, 0)) (𝓝 (y : M) ⊔ 𝓝 (T.τ y : M)) := by
  rintro V ⟨hV1, hV2⟩
  set K : Set (D × ℝ) := univ ×ˢ Icc 0 2 ∩ {p | T.k (p.1, 1 + p.2 / 2) ∉ interior V}
  have hK : IsClosed (T.k '' K) := T.isClosed_image _ inter_subset_left
    ((isClosed_univ.prod isClosed_Icc).inter (isOpen_interior.isClosed_compl.preimage
      (T.continuous.comp (by fun_prop))))
  refine mem_nhdsWithin.2 ⟨(T.k '' univ ×ˢ Ico 0 2) ∩ (T.k '' K)ᶜ,
    T.isOpen_image.inter hK.isOpen_compl, ⟨⟨_, ⟨mem_univ _, le_rfl, two_pos⟩, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨⟨z, s⟩, ⟨⟨-, hs⟩, hz⟩, h⟩
    obtain ⟨rfl, h'⟩ := (T.eq_iff _ _ _ hs _ ⟨le_rfl, zero_le_two⟩).1 h
    refine hz ?_
    show T.k (z, 1 + 0 / 2) ∈ interior V
    rw [zero_div, add_zero, T.apply_one]
    rcases (T.eq_iff _ _ _ ⟨le_rfl, zero_le_two⟩ _ hs).1 h.symm with ⟨-, rfl | ⟨-, rfl⟩⟩
    · exact mem_interior_iff_mem_nhds.2 hV1
    · exact mem_interior_iff_mem_nhds.2 hV2
  · rintro m ⟨⟨⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩, hm⟩, hmS⟩
    have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.le⟩
    have hs0 : s ≠ 0 := fun h => hmS ((T.apply_mem_iff hs').2 h)
    rw [mem_preimage, T.expand_apply ⟨lt_of_le_of_ne hs.1 hs0.symm, hs.2.le⟩]
    by_contra hn
    exact hm ⟨(z, s), ⟨⟨mem_univ _, hs'⟩, fun h => hn (interior_subset h)⟩, rfl⟩

/-- The side of `D` away from the neighbourhood is connected near every point of `D`. -/
theorem exists_isPreconnected [LocallyConnectedSpace D] (x : D) {V : Set M} (hV : V ∈ 𝓝 (x : M)) :
    ∃ Q ∈ 𝓝[T.nhdᶜ] (x : M), Q ⊆ V ∩ T.nhdᶜ ∧ IsPreconnected Q := by
  have hpre : T.k ⁻¹' interior V ∈ 𝓝 (x, (1 : ℝ)) := by
    refine (isOpen_interior.preimage T.continuous).mem_nhds ?_
    rw [mem_preimage, T.apply_one]
    exact mem_interior_iff_mem_nhds.2 hV
  obtain ⟨B, hB, J, hJ, hBJ⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨B', hB'B, hB', hxB', hB'c⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x B hB
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1 hJ
  set η := min δ 1
  have hη : 0 < η := lt_min hδ one_pos
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  set K : Set (D × ℝ) := univ ×ˢ Icc 0 2 ∩ {p | p.1 ∉ B' ∨ 1 + η ≤ p.2}
  have hK : IsClosed (T.k '' K) := T.isClosed_image _ inter_subset_left
    ((isClosed_univ.prod isClosed_Icc).inter ((hB'.isClosed_compl.preimage continuous_fst).union
      (isClosed_le continuous_const continuous_snd)))
  refine ⟨T.k '' B' ×ˢ Ioo 1 (1 + η), mem_nhdsWithin.2 ⟨(T.k '' univ ×ˢ Ico 0 2) ∩ (T.k '' K)ᶜ,
    T.isOpen_image.inter hK.isOpen_compl, ⟨⟨(x, 1), ⟨mem_univ _, zero_le_one, one_lt_two⟩,
      T.apply_one x⟩, ?_⟩, ?_⟩, ?_, (hB'c.isPreconnected.prod isPreconnected_Ioo).image _
        T.continuous.continuousOn⟩
  · rintro ⟨⟨z, s⟩, ⟨⟨-, hs⟩, hz⟩, h⟩
    rw [← T.apply_one x] at h
    obtain ⟨rfl, rfl | ⟨h0, -⟩⟩ := (T.eq_iff _ _ _ hs _ ⟨zero_le_one, one_le_two⟩).1 h
    · rcases hz with hz | hz
      · exact hz hxB'
      · have : 1 + η ≤ 1 := hz
        linarith
    · exact one_ne_zero h0
  · rintro m ⟨⟨⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩, hm⟩, hmN⟩
    have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.le⟩
    refine ⟨(z, s), ⟨?_, ?_, ?_⟩, rfl⟩
    · by_contra hz
      exact hm ⟨(z, s), ⟨⟨mem_univ _, hs'⟩, Or.inl hz⟩, rfl⟩
    · exact not_le.1 fun h => hmN ((T.apply_mem_nhd_iff hs').2 h)
    · exact not_le.1 fun h => hm ⟨(z, s), ⟨⟨mem_univ _, hs'⟩, Or.inr h⟩, rfl⟩
  · rintro _ ⟨⟨z, s⟩, ⟨hz, hs1, hs2⟩, rfl⟩
    refine ⟨interior_subset (hBJ ⟨hB'B hz, hδJ ?_⟩), fun h => ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    · exact not_le.2 hs1 ((T.apply_mem_nhd_iff ⟨by linarith, by linarith⟩).1 h)

variable {D₀ : Set M} (T₀ : Flow S D₀)

/-- Across a point of `D₀` there is exactly one side of `S`: outside the first neighbourhood, the
collapse of the first followed by the expansion of the second has a limit at the points of `D₀`. -/
theorem exists_tendsto [T2Space M] [LocallyConnectedSpace D₀] (x : D₀) :
    ∃ y : D, T.k (y, 0) = T₀.k (x, 0) ∧
      Tendsto (fun m => T.expand (T₀.collapse m)) (𝓝[T₀.nhdᶜ] (x : M)) (𝓝 (y : M)) := by
  obtain ⟨y, hy⟩ := T.range_zero.superset (T₀.apply_zero_mem x)
  have hy : T.k (y, 0) = T₀.k (x, 0) := hy
  have hy' : T.k (T.τ y, 0) = T₀.k (x, 0) := by
    rw [← hy, eq_comm, T.eq_iff _ _ _ ⟨le_rfl, zero_le_two⟩ _ ⟨le_rfl, zero_le_two⟩]
    exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hx : T₀.collapse x = T.k (y, 0) := by
    rw [hy, ← T₀.apply_one x, T₀.collapse_apply ⟨zero_le_one, one_le_two⟩]
    norm_num [T₀.apply_one x]
  set F : M → M := fun m => T.expand (T₀.collapse m)
  have hF : ContinuousOn F T₀.nhdᶜ := T.continuousOn_expand.comp T₀.continuous_collapse.continuousOn
    fun m hm => (T₀.collapse_notMem hm).1
  have hlim : Tendsto F (𝓝[T₀.nhdᶜ] (x : M)) (𝓝 (y : M) ⊔ 𝓝 (T.τ y : M)) := by
    refine (T.tendsto_expand y).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← hx]
      exact T₀.continuous_collapse.continuousAt.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun m hm => (T₀.collapse_notMem hm).1
  by_cases he : T.τ y = y
  · rw [he, sup_idem] at hlim
    exact ⟨y, hy, hlim⟩
  obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation (fun h => he (Subtype.ext h.symm) :
    (y : M) ≠ T.τ y)
  -- a connected piece of the outside goes to one side
  obtain ⟨O, hO, hOsub⟩ : ∃ O ∈ 𝓝 (x : M), O ∩ T₀.nhdᶜ ⊆ F ⁻¹' (U ∪ V) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hlim ⟨mem_of_superset (hU.mem_nhds hyU)
      subset_union_left, mem_of_superset (hV.mem_nhds hyV) subset_union_right⟩)
  obtain ⟨Q, hQ, hQsub, hQc⟩ := T₀.exists_isPreconnected x hO
  have hFQ : IsPreconnected (F '' Q) := hQc.image _ (hF.mono fun m hm => (hQsub hm).2)
  have hside := hFQ.subset_or_subset hU hV hUV (image_subset_iff.2 (hQsub.trans hOsub))
  -- so the limit is the point of that side
  have key : ∀ (z z' : D) (U V : Set M), IsOpen V → Disjoint U V → (z' : M) ∈ V → F '' Q ⊆ U →
      Tendsto F (𝓝[T₀.nhdᶜ] (x : M)) (𝓝 (z : M) ⊔ 𝓝 (z' : M)) →
      Tendsto F (𝓝[T₀.nhdᶜ] (x : M)) (𝓝 (z : M)) := by
    intro z z' U V hV hUV hz' hQU hlim W hW
    rw [mem_map]
    filter_upwards [hQ, hlim (show W ∪ V ∈ 𝓝 (z : M) ⊔ 𝓝 (z' : M) from
      ⟨mem_of_superset hW subset_union_left,
        mem_of_superset (hV.mem_nhds hz') subset_union_right⟩)] with m hm hm'
    exact hm'.resolve_right fun h => disjoint_left.1 hUV (hQU ⟨m, hm, rfl⟩) h
  rcases hside with h | h
  · exact ⟨y, hy, key y _ U V hV hUV hyV h hlim⟩
  · exact ⟨T.τ y, hy', key _ y V U hU hUV.symm hyU h (sup_comm (𝓝 (y : M)) _ ▸ hlim)⟩

section Matching

variable [T2Space M] [LocallyConnectedSpace D₀]

/-- The point of `D` on the same side of `S` as a point of `D₀`. -/
noncomputable def foot (x : D₀) : D := (T.exists_tendsto T₀ x).choose

/-- A point and its partner on the same side lie over the same point of `S`. -/
theorem foot_apply_zero (x : D₀) : T.k (T.foot T₀ x, 0) = T₀.k (x, 0) :=
  (T.exists_tendsto T₀ x).choose_spec.1

/-- The partner of a point is the limit of the images of the points outside. -/
theorem tendsto_foot (x : D₀) : Tendsto (fun m => T.expand (T₀.collapse m))
    (𝓝[T₀.nhdᶜ] (x : M)) (𝓝 (T.foot T₀ x : M)) :=
  (T.exists_tendsto T₀ x).choose_spec.2

open Classical in
/-- The map that carries the first neighbourhood to the second one. -/
noncomputable def carry (m : M) : M :=
  if h : ∃ p ∈ (univ : Set D₀) ×ˢ Icc (0 : ℝ) 1, T₀.k p = m then
    T.k (T.foot T₀ h.choose.1, h.choose.2) else T.expand (T₀.collapse m)

/-- Outside the neighbourhood the map is the collapse followed by the expansion. -/
theorem carry_of_notMem {m : M} (hm : m ∉ T₀.nhd) :
    T.carry T₀ m = T.expand (T₀.collapse m) := dif_neg hm

/-- Along the segments the map follows the partners. -/
theorem carry_apply {x : D₀} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.carry T₀ (T₀.k (x, s)) = T.k (T.foot T₀ x, s) := by
  have h : ∃ p ∈ (univ : Set D₀) ×ˢ Icc (0 : ℝ) 1, T₀.k p = T₀.k (x, s) :=
    ⟨_, ⟨mem_univ _, hs⟩, rfl⟩
  rw [carry, dif_pos h]
  have h2 := h.choose_spec.1.2
  obtain ⟨e, e' | ⟨e', e''⟩⟩ := (T₀.eq_iff _ _ _ ⟨h2.1, h2.2.trans one_le_two⟩ _
    ⟨hs.1, hs.2.trans one_le_two⟩).1 h.choose_spec.2
  · exact congrArg₂ (fun a b => T.k (T.foot T₀ a, b)) e' e
  · have hs0 : s = 0 := e.symm.trans e'
    have h3 : T.k (T.foot T₀ h.choose.1, h.choose.2) = T.k (T.foot T₀ h.choose.1, 0) :=
      congrArg (fun b => T.k (T.foot T₀ h.choose.1, b)) e'
    refine h3.trans ?_
    subst hs0
    rw [foot_apply_zero, foot_apply_zero, T₀.eq_iff _ _ _ ⟨le_rfl, zero_le_two⟩ _
      ⟨le_rfl, zero_le_two⟩]
    exact ⟨rfl, Or.inr ⟨rfl, e''⟩⟩

/-- The map sends a point of `D₀` to its partner. -/
theorem carry_coe (x : D₀) : T.carry T₀ x = T.foot T₀ x := by
  have h := T.carry_apply T₀ (x := x) (s := 1) ⟨zero_le_one, le_rfl⟩
  rwa [T₀.apply_one, T.apply_one] at h

omit [T2Space M] [LocallyConnectedSpace D₀] in
/-- The points of `D₀` are limits of points outside the neighbourhood. -/
theorem coe_mem_closure (x : D₀) : (x : M) ∈ closure T₀.nhdᶜ := by
  have ht : Tendsto (fun s : ℝ => T₀.k (x, s)) (𝓝[>] 1) (𝓝 (x : M)) := by
    have h : Continuous fun s : ℝ => T₀.k (x, s) := T₀.continuous.comp (by fun_prop)
    have h1 := h.tendsto 1
    rw [T₀.apply_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs h
  exact not_le.2 hs.1 ((T₀.apply_mem_nhd_iff ⟨by linarith [hs.1], hs.2.le⟩).1 h)

/-- The map that carries one neighbourhood to the other is continuous. -/
theorem continuous_carry [RegularSpace M] : Continuous (T.carry T₀) := by
  -- the outside together with `D₀` is closed
  set E : Set M := (T₀.k '' univ ×ˢ Ico 0 1)ᶜ
  have hE : IsClosed E := by
    have h : T₀.k '' univ ×ˢ Ico 0 1 =
        (T₀.k '' univ ×ˢ Ico 0 2) ∩ (T₀.k '' univ ×ˢ Icc 1 2)ᶜ := by
      ext m
      constructor
      · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
        refine ⟨⟨_, ⟨mem_univ _, hs.1, hs.2.trans one_lt_two⟩, rfl⟩, ?_⟩
        rintro ⟨⟨y, t⟩, ⟨-, ht⟩, h⟩
        have := ((T₀.eq_iff _ _ _ ⟨by linarith [ht.1], ht.2⟩ _
          ⟨hs.1, by linarith [hs.2]⟩).1 h).1
        linarith [hs.2, ht.1]
      · rintro ⟨⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩, hm⟩
        exact ⟨(x, s), ⟨mem_univ _, hs.1, not_le.1 fun h => hm ⟨_, ⟨mem_univ _, h, hs.2.le⟩, rfl⟩⟩,
          rfl⟩
    refine isOpen_compl_iff.1 ?_
    rw [compl_compl, h]
    exact T₀.isOpen_image.inter (T₀.isClosed_image _ (prod_mono subset_rfl
      (Icc_subset_Icc_left zero_le_one)) (isClosed_univ.prod isClosed_Icc)).isOpen_compl
  have hEcases : ∀ m ∈ E, m ∉ T₀.nhd ∨ m ∈ D₀ := fun m hm => by
    by_cases h : m ∈ T₀.nhd
    · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
      obtain rfl : s = 1 := le_antisymm hs.2
        (not_lt.1 fun h => hm ⟨_, ⟨mem_univ _, hs.1, h⟩, rfl⟩)
      exact Or.inr (by rw [T₀.apply_one]; exact x.2)
    · exact Or.inl h
  have hF : ContinuousOn (fun m => T.expand (T₀.collapse m)) T₀.nhdᶜ :=
    T.continuousOn_expand.comp T₀.continuous_collapse.continuousOn
      fun m hm => (T₀.collapse_notMem hm).1
  have hlim : ∀ m ∈ E, Tendsto (fun m => T.expand (T₀.collapse m)) (𝓝[T₀.nhdᶜ] m)
      (𝓝 (T.carry T₀ m)) := fun m hm => by
    by_cases h : m ∈ T₀.nhd
    · have hD := (hEcases m hm).resolve_left (not_not.2 h)
      rw [show T.carry T₀ m = T.foot T₀ ⟨m, hD⟩ from T.carry_coe T₀ ⟨m, hD⟩]
      exact T.tendsto_foot T₀ ⟨m, hD⟩
    · rw [T.carry_of_notMem T₀ h]
      exact hF m h
  have hEcl : E ⊆ closure T₀.nhdᶜ := fun m hm => (hEcases m hm).elim (fun h => subset_closure h)
    fun h => T₀.coe_mem_closure ⟨m, h⟩
  have hcE : ContinuousOn (T.carry T₀) E :=
    (continuousOn_extendFrom hEcl fun m hm => ⟨_, hlim m hm⟩).congr fun m hm =>
      (extendFrom_eq (hEcl hm) (hlim m hm)).symm
  have hDE : ∀ x : D₀, (x : M) ∈ E := fun x => by
    rintro ⟨⟨y, t⟩, ⟨-, ht⟩, h⟩
    rw [← T₀.apply_one x] at h
    have := ((T₀.eq_iff _ _ _ ⟨ht.1, by linarith [ht.2]⟩ _ ⟨zero_le_one, one_le_two⟩).1 h).1
    exact ht.2.ne this
  have hfoot : Continuous (T.foot T₀) := by
    refine continuous_induced_rng.2 ((hcE.comp_continuous continuous_subtype_val hDE).congr
      fun x => T.carry_coe T₀ x)
  have hcN : ContinuousOn (T.carry T₀) T₀.nhd := by
    rw [continuousOn_iff_isClosed]
    intro K hK
    refine ⟨T₀.k '' (univ ×ˢ Icc 0 1 ∩ {p | T.k (T.foot T₀ p.1, p.2) ∈ K}),
      T₀.isClosed_image _ (inter_subset_left.trans (prod_mono subset_rfl
        (Icc_subset_Icc_right one_le_two)))
          ((isClosed_univ.prod isClosed_Icc).inter (hK.preimage
            (T.continuous.comp ((hfoot.comp continuous_fst).prodMk continuous_snd)))), ?_⟩
    ext m
    constructor
    · rintro ⟨hm, ⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      rw [mem_preimage, T.carry_apply T₀ hs] at hm
      exact ⟨⟨_, ⟨⟨mem_univ _, hs⟩, hm⟩, rfl⟩, ⟨_, ⟨mem_univ _, hs⟩, rfl⟩⟩
    · rintro ⟨⟨⟨x, s⟩, ⟨⟨-, hs⟩, hm⟩, rfl⟩, h⟩
      refine ⟨?_, h⟩
      rw [mem_preimage, T.carry_apply T₀ hs]
      exact hm
  have huniv : T₀.nhd ∪ E = univ := eq_univ_of_forall fun m => by
    by_cases h : m ∈ T₀.nhd
    · exact Or.inl h
    · exact Or.inr fun ⟨p, hp, hpm⟩ => h ⟨p, ⟨mem_univ _, hp.2.1, hp.2.2.le⟩, hpm⟩
  rw [← continuousOn_univ, ← huniv]
  exact hcN.union_of_isClosed hcE T₀.isClosed_nhd hE

/-- The two maps between the neighbourhoods are inverse to each other. -/
theorem carry_carry [RegularSpace M] [LocallyConnectedSpace D] (m : M) :
    T₀.carry T (T.carry T₀ m) = m := by
  have hout : ∀ m ∉ T₀.nhd, T₀.carry T (T.carry T₀ m) = m := fun m hm => by
    obtain ⟨h1, h2⟩ := T₀.collapse_notMem hm
    obtain ⟨h3, h4⟩ := T.expand_notMem h1
    rw [T.carry_of_notMem T₀ hm, T₀.carry_of_notMem T h3, h4, h2]
  have hcl : ∀ x : D₀, T₀.carry T (T.carry T₀ x) = x := fun x => by
    have h : IsClosed {m | T₀.carry T (T.carry T₀ m) = m} :=
      isClosed_eq ((T₀.continuous_carry T).comp (T.continuous_carry T₀)) continuous_id
    exact h.closure_subset_iff.2 hout (T₀.coe_mem_closure x)
  by_cases hm : m ∈ T₀.nhd
  · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hm
    have h := hcl x
    rw [T.carry_coe, T₀.carry_coe] at h
    rw [T.carry_apply T₀ hs, T₀.carry_apply T hs, Subtype.ext h]
  · exact hout m hm

end Matching

end Flow

/-- The boundary of a tubular neighbourhood of a locally path-connected set is locally
path-connected. -/
theorem locallyPathConnectedSpace [T2Space M] [LocallyPathConnectedSpace S]
    (h : IsTubularBoundary S D) : LocallyPathConnectedSpace D := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, -⟩ := h
  exact (isLocalHomeomorph_proj hτ hfix hh hcl hinj hS).locallyPathConnectedSpace

end TubularBoundary

variable {M : Type*} [TopologicalSpace M] {S D₀ D : Set M}

/-- **Tubular neighbourhoods are unique.**  Any two boundaries of tubular neighbourhoods of a
properly embedded surface `S` of a 3-manifold `M` are carried to each other by a homeomorphism
of `M` that fixes `S`. -/
theorem IsTubularBoundary.exists_homeomorph (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h₀ : IsTubularBoundary S D₀)
    (h : IsTubularBoundary S D) : ∃ e : M ≃ₜ M, e '' D₀ = D ∧ ∀ x ∈ S, e x = x := by
  have := hM.metrizableSpace
  have := (hS.isTopologicalManifold hM).locallyPathConnectedSpace
  have := TubularBoundary.locallyPathConnectedSpace h₀
  have := TubularBoundary.locallyPathConnectedSpace h
  obtain ⟨T₀⟩ := TubularBoundary.nonempty_flow h₀
  obtain ⟨T⟩ := TubularBoundary.nonempty_flow h
  let e : M ≃ₜ M :=
    { toFun := T.carry T₀
      invFun := T₀.carry T
      left_inv := T.carry_carry T₀
      right_inv := T₀.carry_carry T
      continuous_toFun := T.continuous_carry T₀
      continuous_invFun := T₀.continuous_carry T }
  refine ⟨e, Subset.antisymm ?_ fun y hy => ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    show T.carry T₀ x ∈ D
    rw [T.carry_coe T₀ ⟨x, hx⟩]
    exact Subtype.coe_prop _
  · refine ⟨T₀.carry T y, ?_, T₀.carry_carry T y⟩
    rw [T₀.carry_coe T ⟨y, hy⟩]
    exact Subtype.coe_prop _
  · obtain ⟨x, rfl⟩ := T₀.range_zero.superset hx
    show T.carry T₀ (T₀.k (x, 0)) = T₀.k (x, 0)
    rw [T.carry_apply T₀ ⟨le_rfl, zero_le_one⟩, T.foot_apply_zero]

end Manifold3

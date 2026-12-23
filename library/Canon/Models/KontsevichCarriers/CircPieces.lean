import Canon.Models.KontsevichCarriers.ArcPieces

noncomputable section

namespace SliceCutting

open Set Filter Topology

variable {f : ℝ → ℝ} {a b u v : ℝ} {F : Finset ℝ}

open scoped Classical in
/-- A slice point that is not isolated lies in a nondegenerate slice interval of the boundary
cut points. -/
theorem mem_pieces_of_notIsolated (hf : Continuous f) (hu : u ∈ F) (hv : v ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc u v) (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∈ F) {t : ℝ}
    (hacc : NotIsolated f a b u v t) :
    ∃ p ∈ (consecutivePairs (boundaryCuts f a b u v F)).filter
      (fun p => f ((p.1 + p.2) / 2) ∈ Icc a b), t ∈ Icc p.1 p.2 := by
  set G := boundaryCuts f a b u v F with hGdef
  have hdec := sliceSet_eq_biUnion_boundary hf hu hv hF hlev
  set N : Set ℝ := ⋃ p ∈ (consecutivePairs G).filter
    (fun p => f ((p.1 + p.2) / 2) ∈ Icc a b), Icc p.1 p.2 with hNdef
  by_contra hno
  have htN : t ∉ N := fun h => hno (by simpa only [hNdef, mem_iUnion₂, exists_prop] using h)
  have hNc : IsClosed N := isClosed_biUnion_finset fun p _ => isClosed_Icc
  have hDc : IsClosed ((G.erase t : Finset ℝ) : Set ℝ) := (G.erase t).finite_toSet.isClosed
  have htND : t ∉ N ∪ ((G.erase t : Finset ℝ) : Set ℝ) := by
    rintro (h | h)
    · exact htN h
    · simp at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((hNc.union hDc).isOpen_compl.mem_nhds htND)
  obtain ⟨x, hxI, hfx, hxt, hxd⟩ := hacc ε hε
  have hxmem : x ∈ {t ∈ Icc u v | f t ∈ Icc a b} := ⟨hxI, hfx⟩
  rw [hdec] at hxmem
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxmem
  have hxball : x ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hxd
  apply hball hxball
  rcases mem_slicePairs.1 hq with ⟨hqG, -, hq2⟩ | ⟨hqc, hqm⟩
  · right
    have hxq1 : x = q.1 := le_antisymm (hxq.2.trans_eq hq2) hxq.1
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨hxt, hxq1 ▸ hqG⟩
  · left
    exact mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hqc, hqm⟩, hxq⟩

/-- A right-side property of a `c`-periodic function moves from `t + c` back to `t`. -/
theorem eventually_right_of_periodic {g : ℝ → ℝ} {S : Set ℝ} {c t : ℝ}
    (hper : ∀ y, g (y + c) = g y) (h : ∀ᶠ x in 𝓝[>] (t + c), g x ∈ S) :
    ∀ᶠ y in 𝓝[>] t, g y ∈ S := by
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨w - c, ?_, fun y hy => ?_⟩
  · have : t + c < w := hw
    show t < w - c
    linarith
  · have hm : g (y + c) ∈ S := hsub (show y + c ∈ Ioo (t + c) w from
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [hper] at hm
    exact hm

/-- A left-side property of a `c`-periodic function moves from `t` to `t + c`. -/
theorem eventually_left_of_periodic {g : ℝ → ℝ} {S : Set ℝ} {c t : ℝ}
    (hper : ∀ y, g (y + c) = g y) (h : ∀ᶠ x in 𝓝[<] t, g x ∈ S) :
    ∀ᶠ x in 𝓝[<] (t + c), g x ∈ S := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  refine mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨l + c, ?_, fun x hx => ?_⟩
  · have : l < t := hl
    show l + c < t + c
    linarith
  · have hm : g (x - c) ∈ S := hsub (show x - c ∈ Ioo l t from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [← hper (x - c), sub_add_cancel] at hm
    exact hm

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- The height of a circle is continuous. -/
theorem continuous_circHeight (i : Fin X₀.circles) : Continuous (circHeight K i) :=
  continuous_height.comp (K.circ_contDiff i).continuous

/-- The height of a circle is `2π`-periodic. -/
theorem circHeight_add_two_pi (i : Fin X₀.circles) (y : ℝ) :
    circHeight K i (y + 2 * Real.pi) = circHeight K i y := by
  simp only [circHeight, Circle.exp_add_two_pi]

/-- At an admissible slice point of a circle the slice lies on at least one side. -/
theorem circ_side {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b) (hab : a < b)
    (i : Fin X₀.circles) {t : ℝ} (hft : circHeight K i t ∈ Icc a b) :
    (∀ᶠ x in 𝓝[>] t, circHeight K i x ∈ Icc a b) ∨
      ∀ᶠ x in 𝓝[<] t, circHeight K i x ∈ Icc a b := by
  have hc := continuous_circHeight K i
  by_cases hta : circHeight K i t = a
  · have := (h.1 i).1 t (mem_univ t) hta
    simp only [if_true] at this
    exact side_of_level_lower hc hab hta this
  by_cases htb : circHeight K i t = b
  · have := (h.1 i).2 t (mem_univ t) htb
    simp only [Bool.false_eq_true, if_false] at this
    exact side_of_level_upper hc hab htb this
  have hIoo : circHeight K i t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hft.1 (Ne.symm hta), lt_of_le_of_ne hft.2 htb⟩
  left
  filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage hc).mem_nhds hIoo)] with x hx
  exact Ioo_subset_Icc_self hx

/-- Every slice point of the window of a cut circle lies, after a turn of `0` or `± 2π`, in one
of the maximal pieces of the circle. -/
theorem circ_slice_mem_pieces {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b)
    (hab : a < b) (i : CutCircle K h) {t : ℝ}
    (ht : t ∈ Icc (windowStart K h i) (windowStart K h i + 2 * Real.pi))
    (hft : circHeight K i.1 t ∈ Icc a b) :
    ∃ p ∈ circPieces K h i, t ∈ Icc p.1 p.2 ∨
      t + 2 * Real.pi ∈ Icc p.1 p.2 ∨ t - 2 * Real.pi ∈ Icc p.1 p.2 := by
  set u := windowStart K h i with hu_def
  have hc := continuous_circHeight K i.1
  have hper := circHeight_add_two_pi K i.1
  have h2pi : 0 < 2 * Real.pi := by positivity
  have key : ∀ s, NotIsolated (circHeight K i.1) a b u (u + 2 * Real.pi) s →
      ∃ p ∈ circPieces K h i, s ∈ Icc p.1 p.2 := by
    intro s hacc
    refine mem_pieces_of_notIsolated hc (by simp [circCutPoints]) (by simp [circCutPoints])
      ?_ ?_ hacc
    · intro x hx
      simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
        mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl | rfl
      · exact hx.1
      · exact hx.1
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    · intro t ht hl
      simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
        mem_ofPred_eq]
      exact Or.inl (hl.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)
  rcases circ_side K h hab i.1 hft with hr | hl
  · rcases lt_or_eq_of_le ht.2 with htv | htv
    · obtain ⟨p, hp, htp⟩ := key t (notIsolated_of_right ht.1 htv hr)
      exact ⟨p, hp, Or.inl htp⟩
    · have hr' : ∀ᶠ y in 𝓝[>] (t - 2 * Real.pi), circHeight K i.1 y ∈ Icc a b :=
        eventually_right_of_periodic hper (by rwa [sub_add_cancel])
      obtain ⟨p, hp, htp⟩ := key (t - 2 * Real.pi)
        (notIsolated_of_right (by linarith) (by linarith) hr')
      exact ⟨p, hp, Or.inr (Or.inr htp)⟩
  · rcases lt_or_eq_of_le ht.1 with hut | hut
    · obtain ⟨p, hp, htp⟩ := key t (notIsolated_of_left hut ht.2 hl)
      exact ⟨p, hp, Or.inl htp⟩
    · have hl' := eventually_left_of_periodic hper hl
      obtain ⟨p, hp, htp⟩ := key (t + 2 * Real.pi)
        (notIsolated_of_left (by linarith) (by linarith) hl')
      exact ⟨p, hp, Or.inr (Or.inl htp)⟩

/-- Distinct maximal pieces of a cut circle are disjoint. -/
theorem circPieces_disjoint {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b)
    (i : CutCircle K h) {p q : ℝ × ℝ} (hp : p ∈ circPieces K h i) (hq : q ∈ circPieces K h i)
    (hpq : p ≠ q) : Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
  classical
  have hp' := Finset.mem_filter.1 hp
  have hq' := Finset.mem_filter.1 hq
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine disjoint_of_mem_boundary (continuous_circHeight K i.1) ?_ ?_ hp'.1 hq'.1 hp'.2 hq'.2
    hpq
  · intro x hx
    simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
      mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact hx.1
    · exact hx.1
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  · intro t ht hl
    simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
      mem_ofPred_eq]
    exact Or.inl (hl.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- A cut point of an arc whose height lies in `[a, b]` has height `a` or `b`, for levels
`0 ≤ a` and `b ≤ h`. -/
theorem arcCutPoints_level {a b : ℝ} (h : SliceLevelsAdmissible K a b) (ha : 0 ≤ a)
    (hb : b ≤ K.height) (j : Fin X₀.arcs) {s : ℝ} (hs : s ∈ arcCutPoints K h j)
    (hin : arcHeight K j s ∈ Icc a b) : arcHeight K j s = a ∨ arcHeight K j s = b := by
  simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
    mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with (hs | hs) | rfl | rfl
  · exact Or.inl hs.2
  · exact Or.inr hs.2
  · have h0 : arcHeight K j 0 = 0 ∨ arcHeight K j 0 = K.height := by
      simpa [arcHeight] using arc_end_height K j false
    rcases h0 with h0 | h0
    · left
      rw [h0] at hin ⊢
      linarith [hin.1]
    · right
      rw [h0] at hin ⊢
      linarith [hin.2]
  · have h1 : arcHeight K j 1 = 0 ∨ arcHeight K j 1 = K.height := by
      simpa [arcHeight] using arc_end_height K j true
    rcases h1 with h1 | h1
    · left
      rw [h1] at hin ⊢
      linarith [hin.1]
    · right
      rw [h1] at hin ⊢
      linarith [hin.2]

/-- Both ends of a maximal piece of an arc have height `a` or `b`. -/
theorem arcPieces_end_level {a b : ℝ} (h : SliceLevelsAdmissible K a b) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ K.height) (j : Fin X₀.arcs) {p : ℝ × ℝ}
    (hp : p ∈ arcPieces K h j) :
    (arcHeight K j p.1 = a ∨ arcHeight K j p.1 = b) ∧
      (arcHeight K j p.2 = a ∨ arcHeight K j p.2 = b) := by
  classical
  obtain ⟨hpc, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨⟨h1, h2⟩, hlt, -⟩ := mem_consecutivePairs.1 hpc
  have hin : ∀ t ∈ Icc p.1 p.2, arcHeight K j t ∈ Icc a b := by
    intro t ht
    have hmem : t ∈ ⋃ q ∈ arcPieces K h j, Icc q.1 q.2 := mem_iUnion₂.2 ⟨p, hp, ht⟩
    rw [← arc_sliceSet_eq_pieces K h ha hab hb j] at hmem
    exact hmem.2
  exact ⟨arcCutPoints_level K h ha hb j (mem_boundaryCuts.1 h1).1 (hin _ ⟨le_rfl, hlt.le⟩),
    arcCutPoints_level K h ha hb j (mem_boundaryCuts.1 h2).1 (hin _ ⟨hlt.le, le_rfl⟩)⟩

open scoped Classical in
/-- The `arc_end` field for the pieces of arcs: cut and lowered by `a`, an end of a maximal
piece lies on the level `b - a` when it is a top end, and on the level `0` otherwise. -/
theorem arcPiece_end {a b : ℝ} (h : SliceLevelsAdmissible K a b) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ K.height) (x : Σ j : Fin X₀.arcs, {p // p ∈ arcPieces K h j}) (e : Bool) :
    (cutPiece (K.arc x.1) a x.2.1.1 x.2.1.2 (if e then 1 else 0)) 2 =
      if IsTopEnd K h (Sum.inl x, e) then b - a else 0 := by
  have hl := arcPieces_end_level K h ha hab hb x.1 x.2.2
  have hE : arcHeight K x.1 (if e then x.2.1.2 else x.2.1.1) = a ∨
      arcHeight K x.1 (if e then x.2.1.2 else x.2.1.1) = b := by
    cases e
    · exact hl.1
    · exact hl.2
  obtain ⟨ha', hb'⟩ := cutPiece_end_on_levels (K.arc x.1) a b x.2.1.1 x.2.1.2 e
  by_cases ht : IsTopEnd K h (Sum.inl x, e)
  · rw [if_pos ht]
    exact hb' ht
  · rw [if_neg ht]
    apply ha'
    rcases hE with hE | hE
    · exact hE
    · exact absurd hE ht

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set Filter Topology

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- A whole circle of the slice lies in the slice at every angle. -/
theorem wholeCircle_mem_slice {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b)
    (i : WholeCircle K h) (t : ℝ) : circHeight K i.1 t ∈ Icc a b := by
  classical
  have hc := continuous_circHeight K i.1
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hint : ∀ s ∈ Icc 0 (2 * Real.pi), circHeight K i.1 s ∈ Icc a b →
      s ∈ interior (sliceSet (circHeight K i.1) a b) := by
    intro s hs hfs
    by_cases hl : circHeight K i.1 s = a ∨ circHeight K i.1 s = b
    · by_contra hni
      have hmem : s ∈ circBoundary K h i.1 := by
        simp only [circBoundary, Finset.mem_filter, Set.Finite.mem_toFinset, mem_union,
          mem_ofPred_eq]
        exact ⟨hl.imp (fun e => ⟨hs, e⟩) fun e => ⟨hs, e⟩, hni⟩
      rw [i.2.1] at hmem
      simp at hmem
    · rw [not_or] at hl
      have hI : circHeight K i.1 s ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hfs.1 (Ne.symm hl.1), lt_of_le_of_ne hfs.2 hl.2⟩
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset ((isOpen_Ioo.preimage hc).mem_nhds hI)
        fun y hy => Ioo_subset_Icc_self hy)
  have h0 := hint 0 ⟨le_rfl, h2pi.le⟩ i.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set x := min ε Real.pi / 2 with hx_def
  have hxpos : 0 < x := by positivity
  have hxε : x < ε := by
    have := min_le_left ε Real.pi
    linarith
  have hxpi : x < 2 * Real.pi := by
    have := min_le_right ε Real.pi
    linarith [Real.pi_pos]
  have hxs : circHeight K i.1 x ∈ Icc a b := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxpos]
    exact hxε)
  have hlev : ∀ s ∈ Icc 0 (2 * Real.pi), circHeight K i.1 s = a ∨ circHeight K i.1 s = b →
      s ∉ (∅ : Finset ℝ) → s ∈ interior (sliceSet (circHeight K i.1) a b) := by
    intro s hs hl _
    have hab : a ≤ b := i.2.2.1.trans i.2.2.2
    refine hint s hs ?_
    rcases hl with e | e
    · rw [e]
      exact ⟨le_rfl, hab⟩
    · rw [e]
      exact ⟨hab, le_rfl⟩
  have hIoo : Ioo 0 (2 * Real.pi) ⊆ sliceSet (circHeight K i.1) a b :=
    Ioo_subset_sliceSet hc hlev subset_rfl (by simp) ⟨hxpos, hxpi⟩ hxs
  have hIcc : Icc 0 (2 * Real.pi) ⊆ sliceSet (circHeight K i.1) a b := by
    rw [← closure_Ioo h2pi.ne]
    exact closure_minimal hIoo (isClosed_Icc.preimage hc)
  obtain ⟨y, hy, hty⟩ := Function.Periodic.exists_mem_Ico₀
    (fun y => circHeight_add_two_pi K i.1 y) h2pi t
  rw [hty]
  exact hIcc (Ico_subset_Icc_self hy)

end SliceCutting

end


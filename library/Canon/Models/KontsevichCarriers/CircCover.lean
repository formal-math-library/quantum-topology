import Canon.Models.KontsevichCarriers.CircPieces

noncomputable section

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- The window of a cut circle starts on one of the two levels. -/
theorem windowStart_level {a b : ℝ} (h : SliceLevelsAdmissible K a b) (i : CutCircle K h) :
    circHeight K i.1 (windowStart K h i) = a ∨ circHeight K i.1 (windowStart K h i) = b := by
  classical
  have hm := Finset.min'_mem (circBoundary K h i.1) i.2
  have hm' := (Finset.mem_filter.1 hm).1
  simp only [Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq] at hm'
  rcases hm' with hm' | hm'
  · exact Or.inl hm'.2
  · exact Or.inr hm'.2

/-- Every cut point of the window of a cut circle lies on one of the two levels. -/
theorem circCutPoints_level {a b : ℝ} (h : SliceLevelsAdmissible K a b) (i : CutCircle K h)
    {s : ℝ} (hs : s ∈ circCutPoints K h i.1 (windowStart K h i)
      (windowStart K h i + 2 * Real.pi)) :
    circHeight K i.1 s = a ∨ circHeight K i.1 s = b := by
  simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
    mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with (hs | hs) | rfl | rfl
  · exact Or.inl hs.2
  · exact Or.inr hs.2
  · exact windowStart_level K h i
  · rw [circHeight_add_two_pi]
    exact windowStart_level K h i

/-- Both ends of a maximal piece of a cut circle have height `a` or `b`. -/
theorem circPieces_end_level {a b : ℝ} (h : SliceLevelsAdmissible K a b) (i : CutCircle K h)
    {p : ℝ × ℝ} (hp : p ∈ circPieces K h i) :
    (circHeight K i.1 p.1 = a ∨ circHeight K i.1 p.1 = b) ∧
      (circHeight K i.1 p.2 = a ∨ circHeight K i.1 p.2 = b) := by
  classical
  obtain ⟨hpc, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨⟨h1, h2⟩, -, -⟩ := mem_consecutivePairs.1 hpc
  exact ⟨circCutPoints_level K h i (mem_boundaryCuts.1 h1).1,
    circCutPoints_level K h i (mem_boundaryCuts.1 h2).1⟩

open scoped Classical in
/-- The `arc_end` field for the pieces of cut circles: cut and lowered by `a`, an end of a
maximal piece lies on the level `b - a` when it is a top end, and on the level `0` otherwise. -/
theorem circPiece_end {a b : ℝ} (h : SliceLevelsAdmissible K a b)
    (x : Σ i : CutCircle K h, {p // p ∈ circPieces K h i}) (e : Bool) :
    (cutPiece (fun θ => K.circ x.1.1 (Circle.exp θ)) a x.2.1.1 x.2.1.2 (if e then 1 else 0)) 2 =
      if IsTopEnd K h (Sum.inr x, e) then b - a else 0 := by
  have hl := circPieces_end_level K h x.1 x.2.2
  have hE : circHeight K x.1.1 (if e then x.2.1.2 else x.2.1.1) = a ∨
      circHeight K x.1.1 (if e then x.2.1.2 else x.2.1.1) = b := by
    cases e
    · exact hl.1
    · exact hl.2
  obtain ⟨ha', hb'⟩ :=
    cutPiece_end_on_levels (fun θ => K.circ x.1.1 (Circle.exp θ)) a b x.2.1.1 x.2.1.2 e
  by_cases ht : IsTopEnd K h (Sum.inr x, e)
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

open Set Filter Topology KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ} (h : SliceLevelsAdmissible K a b)

/-- The cut points of the window of a cut circle lie in the window. -/
theorem circCutPoints_mem_window (i : CutCircle K h) {x : ℝ}
    (hx : x ∈ circCutPoints K h i.1 (windowStart K h i) (windowStart K h i + 2 * Real.pi)) :
    x ∈ Icc (windowStart K h i) (windowStart K h i + 2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
    mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (hx | hx) | rfl | rfl
  · exact hx.1
  · exact hx.1
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩

/-- A piece of a cut circle lies in its window and is nondegenerate. -/
theorem circPieces_window (i : CutCircle K h) {p : ℝ × ℝ} (hp : p ∈ circPieces K h i) :
    windowStart K h i ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ windowStart K h i + 2 * Real.pi := by
  classical
  obtain ⟨hpc, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨⟨h1, h2⟩, hlt, -⟩ := mem_consecutivePairs.1 hpc
  exact ⟨(circCutPoints_mem_window K h i (mem_boundaryCuts.1 h1).1).1, hlt,
    (circCutPoints_mem_window K h i (mem_boundaryCuts.1 h2).1).2⟩

/-- A piece of a cut circle lies in the slice. -/
theorem circPiece_subset_slice (i : CutCircle K h) {p : ℝ × ℝ} (hp : p ∈ circPieces K h i) :
    Icc p.1 p.2 ⊆ sliceSet (circHeight K i.1) a b := by
  classical
  obtain ⟨hpc, hpm⟩ := Finset.mem_filter.1 hp
  refine Icc_subset_sliceSet (continuous_circHeight K i.1) (fun t ht hl htG => ?_)
    (fun x hx => circCutPoints_mem_window K h i (mem_boundaryCuts.1 hx).1) hpc hpm
  by_contra hint
  refine htG (mem_boundaryCuts.2 ⟨?_, Or.inr (Or.inr hint)⟩)
  simp only [circCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq]
  exact Or.inl (hl.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)

/-- No piece of a cut circle starts at the window start while a piece ends at the window end. -/
theorem not_start_and_end (i : CutCircle K h) {p q : ℝ × ℝ} (hp : p ∈ circPieces K h i)
    (hq : q ∈ circPieces K h i) (hp1 : p.1 = windowStart K h i)
    (hq2 : q.2 = windowStart K h i + 2 * Real.pi) : False := by
  classical
  set u := windowStart K h i with hu
  have hpw := circPieces_window K h i hp
  have hqw := circPieces_window K h i hq
  have hsub : Ioo (q.1 - 2 * Real.pi) p.2 ⊆ sliceSet (circHeight K i.1) a b := by
    intro x hx
    rcases le_or_gt u x with hux | hux
    · exact circPiece_subset_slice K h i hp ⟨hp1 ▸ hux, hx.2.le⟩
    · have hm := circPiece_subset_slice K h i hq
        (show x + 2 * Real.pi ∈ Icc q.1 q.2 from ⟨by linarith [hx.1], by linarith⟩)
      simp only [sliceSet, mem_ofPred_eq, circHeight_add_two_pi] at hm
      exact hm
  have hint : u ∈ interior (sliceSet (circHeight K i.1) a b) :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset
      (Ioo_mem_nhds (by linarith [hqw.2.1]) (by linarith [hpw.2.1])) hsub)
  have hmem := Finset.min'_mem (circBoundary K h i.1) i.2
  exact (Finset.mem_filter.1 hmem).2 hint

/-- A piece of a cut circle is shorter than a turn. -/
theorem circPiece_length (i : CutCircle K h) {p : ℝ × ℝ} (hp : p ∈ circPieces K h i) :
    p.2 - p.1 < 2 * Real.pi := by
  have hpw := circPieces_window K h i hp
  by_contra hc
  exact not_start_and_end K h i hp hp (by linarith) (by linarith)

/-- Two distinct pieces `p` before `q` of a cut circle lie within one turn of `p.1`. -/
theorem circPieces_turn (i : CutCircle K h) {p q : ℝ × ℝ} (hp : p ∈ circPieces K h i)
    (hq : q ∈ circPieces K h i) : q.2 < p.1 + 2 * Real.pi := by
  have hpw := circPieces_window K h i hp
  have hqw := circPieces_window K h i hq
  by_contra hc
  exact not_start_and_end K h i hp hq (by linarith) (by linarith)

/-- Distinct pieces of a cut circle have disjoint sets of points on the circle. -/
theorem circPieces_exp_disjoint (i : CutCircle K h) {p q : ℝ × ℝ}
    (hp : p ∈ circPieces K h i) (hq : q ∈ circPieces K h i) (hpq : p ≠ q) :
    Disjoint (Circle.exp '' Icc p.1 p.2) (Circle.exp '' Icc q.1 q.2) := by
  classical
  have hd := circPieces_disjoint K h i hp hq hpq
  have hpw := circPieces_window K h i hp
  have hqw := circPieces_window K h i hq
  rcases consecutivePairs_le_or_le (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hpq
    with hle | hle
  · have hlt : p.2 < q.1 := lt_of_le_of_ne hle fun he =>
      hd.ne_of_mem ⟨hpw.2.1.le, le_rfl⟩ ⟨he.ge, he.le.trans hqw.2.1.le⟩ rfl
    exact circle_exp_image_disjoint (circPieces_turn K h i hp hq) hlt
  · have hlt : q.2 < p.1 := lt_of_le_of_ne hle fun he =>
      hd.symm.ne_of_mem ⟨hqw.2.1.le, le_rfl⟩ ⟨he.ge, he.le.trans hpw.2.1.le⟩ rfl
    exact (circle_exp_image_disjoint (circPieces_turn K h i hq hp) hlt).symm

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- A circle of `K`, read through `θ ↦ exp (i θ)`, is `2π`-periodic. -/
theorem circ_periodic (i : Fin X₀.circles) :
    Function.Periodic (fun θ => K.circ i (Circle.exp θ)) (2 * Real.pi) := fun θ => by
  simp only [Circle.exp_add_two_pi]

/-- The unit tangent of a circle of `K` is `2π`-periodic. -/
theorem unitTangent_circ_periodic (i : Fin X₀.circles) :
    Function.Periodic (Tangle.unitTangent fun θ => K.circ i (Circle.exp θ)) (2 * Real.pi) :=
  fun θ => by
  have hd : deriv (fun θ => K.circ i (Circle.exp θ)) (θ + 2 * Real.pi) =
      deriv (fun θ => K.circ i (Circle.exp θ)) θ := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g θ) (funext (circ_periodic K i))
  simp only [Tangle.unitTangent, hd, circ_periodic K i θ]

/-- The height of a circle of `K` is `2π`-periodic. -/
theorem circHeight_periodic (i : Fin X₀.circles) :
    Function.Periodic (circHeight K i) (2 * Real.pi) := circHeight_add_two_pi K i

/-- The unit tangents of a cut circle at its slice angles are those on its pieces. -/
theorem cutCircle_cover {a b : ℝ} (h : SliceLevelsAdmissible K a b) (hab : a < b)
    (c : CutCircle K h) :
    Tangle.unitTangent (fun θ => K.circ c.1 (Circle.exp θ)) ''
        {θ | (K.circ c.1 (Circle.exp θ)) 2 ∈ Icc a b} =
      ⋃ p ∈ circPieces K h c, Tangle.unitTangent (fun θ => K.circ c.1 (Circle.exp θ)) ''
        Icc p.1 p.2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hT := unitTangent_circ_periodic K c.1
  have hH := circHeight_periodic K c.1
  ext q
  simp only [mem_image, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    set u := windowStart K h c
    set θ' := toIcoMod h2pi u θ with hθ'
    have hmem := toIcoMod_mem_Ico h2pi u θ
    have hTe : Tangle.unitTangent (fun θ => K.circ c.1 (Circle.exp θ)) θ' =
        Tangle.unitTangent (fun θ => K.circ c.1 (Circle.exp θ)) θ := by
      rw [hθ', toIcoMod]
      exact hT.sub_zsmul_eq _
    have hHe : circHeight K c.1 θ' = circHeight K c.1 θ := by
      rw [hθ', toIcoMod]
      exact hH.sub_zsmul_eq _
    obtain ⟨p, hp, hin⟩ := circ_slice_mem_pieces K h hab c ⟨hmem.1, hmem.2.le⟩
      (by rw [hHe]; exact hθ)
    refine ⟨p, hp, ?_⟩
    rcases hin with hin | hin | hin
    · exact ⟨θ', hin, hTe⟩
    · exact ⟨θ' + 2 * Real.pi, hin, by rw [hT]; exact hTe⟩
    · refine ⟨θ' - 2 * Real.pi, hin, ?_⟩
      rw [← hTe, ← hT (θ' - 2 * Real.pi), sub_add_cancel]
  · rintro ⟨p, hp, θ, hθ, rfl⟩
    exact ⟨θ, circPiece_subset_slice K h c hp hθ, rfl⟩

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set KontsevichCarriers

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- A circle with no boundary point that has one angle in the slice has the angle `0` in it. -/
theorem uncut_mem_slice_zero {a b : ℝ} (h : SliceLevelsAdmissible K a b) (hab : a < b)
    (i : Fin X₀.circles) (hB : circBoundary K h i = ∅) {θ : ℝ}
    (hθ : circHeight K i θ ∈ Icc a b) : circHeight K i 0 ∈ Icc a b := by
  classical
  have hc := continuous_circHeight K i
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hint : ∀ s ∈ Icc 0 (2 * Real.pi), circHeight K i s ∈ Icc a b →
      s ∈ interior (sliceSet (circHeight K i) a b) := by
    intro s hs hfs
    by_cases hl : circHeight K i s = a ∨ circHeight K i s = b
    · by_contra hni
      have hmem : s ∈ circBoundary K h i := by
        simp only [circBoundary, Finset.mem_filter, Set.Finite.mem_toFinset, mem_union,
          mem_ofPred_eq]
        exact ⟨hl.imp (fun e => ⟨hs, e⟩) fun e => ⟨hs, e⟩, hni⟩
      rw [hB] at hmem
      simp at hmem
    · rw [not_or] at hl
      have hI : circHeight K i s ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hfs.1 (Ne.symm hl.1), lt_of_le_of_ne hfs.2 hl.2⟩
      exact mem_interior_iff_mem_nhds.2
        (Filter.mem_of_superset ((isOpen_Ioo.preimage hc).mem_nhds hI)
          fun y hy => Ioo_subset_Icc_self hy)
  have hlev : ∀ s ∈ Icc 0 (2 * Real.pi), circHeight K i s = a ∨ circHeight K i s = b →
      s ∉ (∅ : Finset ℝ) → s ∈ interior (sliceSet (circHeight K i) a b) := by
    intro s hs hl _
    refine hint s hs ?_
    rcases hl with e | e
    · rw [e]
      exact ⟨le_rfl, hab.le⟩
    · rw [e]
      exact ⟨hab.le, le_rfl⟩
  obtain ⟨y, hy, hty⟩ := Function.Periodic.exists_mem_Ico₀ (circHeight_periodic K i) h2pi θ
  have hy' : circHeight K i y ∈ Icc a b := by
    rw [← hty]
    exact hθ
  rcases eq_or_lt_of_le hy.1 with h0 | h0
  · rw [h0]
    exact hy'
  have hIoo : Ioo 0 (2 * Real.pi) ⊆ sliceSet (circHeight K i) a b :=
    Ioo_subset_sliceSet hc hlev subset_rfl (by simp) ⟨h0, hy.2⟩ hy'
  have hIcc : Icc 0 (2 * Real.pi) ⊆ sliceSet (circHeight K i) a b := by
    rw [← closure_Ioo h2pi.ne]
    exact closure_minimal hIoo (isClosed_Icc.preimage hc)
  exact hIcc ⟨le_rfl, h2pi.le⟩

end SliceCutting

end


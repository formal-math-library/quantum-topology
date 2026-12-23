import Canon.Models.KontsevichCarriers.SliceIndex
import Mathlib.Analysis.Calculus.DerivativeTest

noncomputable section

namespace SliceCutting

open Set Filter Topology

/-- An open interval to the right of `t` is a right neighbourhood of `t`. -/
theorem Ioo_mem_nhdsGT_of_lt {t c : ℝ} (h : t < c) : Ioo t c ∈ 𝓝[>] t :=
  mem_nhdsWithin.2 ⟨Iio c, isOpen_Iio, h, fun _ hx => ⟨hx.2, hx.1⟩⟩

/-- `t` is not an isolated point of the slice `a ≤ f ≤ b` in `[u, v]`. -/
def NotIsolated (f : ℝ → ℝ) (a b u v t : ℝ) : Prop :=
  ∀ ε > 0, ∃ x ∈ Icc u v, f x ∈ Icc a b ∧ x ≠ t ∧ |x - t| < ε

variable {g : ℝ → ℝ} {a b u v t : ℝ}

/-- A point with the slice on its right, inside `[u, v]`, is not isolated. -/
theorem notIsolated_of_right (htu : u ≤ t) (htv : t < v)
    (h : ∀ᶠ x in 𝓝[>] t, g x ∈ Icc a b) : NotIsolated g a b u v t := by
  intro ε hε
  obtain ⟨x, hx, hxI⟩ :=
    (h.and (Ioo_mem_nhdsGT_of_lt (lt_min htv (lt_add_of_pos_right t hε)))).exists
  refine ⟨x, ⟨htu.trans hxI.1.le, hxI.2.le.trans (min_le_left _ _)⟩, hx, ne_of_gt hxI.1, ?_⟩
  rw [abs_sub_lt_iff]
  constructor <;> linarith [hxI.1, hxI.2, min_le_right v (t + ε)]

/-- A point with the slice on its left, inside `[u, v]`, is not isolated. -/
theorem notIsolated_of_left (htu : u < t) (htv : t ≤ v)
    (h : ∀ᶠ x in 𝓝[<] t, g x ∈ Icc a b) : NotIsolated g a b u v t := by
  intro ε hε
  obtain ⟨x, hx, hxI⟩ := (h.and (Ioo_mem_nhdsLT (max_lt htu (sub_lt_self t hε)))).exists
  refine ⟨x, ⟨(le_max_left _ _).trans hxI.1.le, hxI.2.le.trans htv⟩, hx, ne_of_lt hxI.2, ?_⟩
  rw [abs_sub_lt_iff]
  constructor <;> linarith [hxI.1, hxI.2, le_max_right u (t - ε)]

/-- At an admissible point of the lower level, the slice lies on at least one side. -/
theorem side_of_level_lower (hc : Continuous g) (hab : a < b) (ht : g t = a)
    (hadm : deriv g t ≠ 0 ∨ 0 < deriv (deriv g) t) :
    (∀ᶠ x in 𝓝[>] t, g x ∈ Icc a b) ∨ ∀ᶠ x in 𝓝[<] t, g x ∈ Icc a b := by
  have hlt : ∀ᶠ x in 𝓝 t, g x < b :=
    hc.continuousAt.eventually_lt continuousAt_const (by rw [ht]; exact hab)
  by_cases hd : deriv g t = 0
  · have hmin : ∀ᶠ y in 𝓝 t, g t ≤ g y :=
      isLocalMin_of_deriv_deriv_pos (hadm.resolve_left (not_not.2 hd)) hd hc.continuousAt
    left
    filter_upwards [nhdsWithin_le_nhds hmin, nhdsWithin_le_nhds hlt] with x h1 h2
    exact ⟨ht ▸ h1, h2.le⟩
  have h0 : (fun x => g x - a) t = 0 := by simp [ht]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => g x - a)
      (by rw [deriv_sub_const]; exact hneg) h0
    right
    filter_upwards [nhdsWithin_le_nhds hs, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin]
      with x h1 h2 h3
    rw [sign_pos (sub_pos.2 (show x < t from h3)), sign_eq_one_iff, sub_pos] at h1
    exact ⟨h1.le, h2.le⟩
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x => g x - a)
      (by rw [deriv_sub_const]; exact hpos) h0
    left
    filter_upwards [nhdsWithin_le_nhds hs, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin]
      with x h1 h2 h3
    rw [sign_pos (sub_pos.2 (show t < x from h3)), sign_eq_one_iff, sub_pos] at h1
    exact ⟨h1.le, h2.le⟩

/-- At an admissible point of the upper level, the slice lies on at least one side. -/
theorem side_of_level_upper (hc : Continuous g) (hab : a < b) (ht : g t = b)
    (hadm : deriv g t ≠ 0 ∨ deriv (deriv g) t < 0) :
    (∀ᶠ x in 𝓝[>] t, g x ∈ Icc a b) ∨ ∀ᶠ x in 𝓝[<] t, g x ∈ Icc a b := by
  have hgt : ∀ᶠ x in 𝓝 t, a < g x :=
    continuousAt_const.eventually_lt hc.continuousAt (by rw [ht]; exact hab)
  by_cases hd : deriv g t = 0
  · have hmax : ∀ᶠ y in 𝓝 t, g y ≤ g t :=
      isLocalMax_of_deriv_deriv_neg (hadm.resolve_left (not_not.2 hd)) hd hc.continuousAt
    left
    filter_upwards [nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hgt] with x h1 h2
    exact ⟨h2.le, ht ▸ h1⟩
  have h0 : (fun x => g x - b) t = 0 := by simp [ht]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => g x - b)
      (by rw [deriv_sub_const]; exact hneg) h0
    left
    filter_upwards [nhdsWithin_le_nhds hs, nhdsWithin_le_nhds hgt, self_mem_nhdsWithin]
      with x h1 h2 h3
    rw [sign_neg (sub_neg.2 (show t < x from h3)), sign_eq_neg_one_iff, sub_neg] at h1
    exact ⟨h2.le, h1.le⟩
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x => g x - b)
      (by rw [deriv_sub_const]; exact hpos) h0
    right
    filter_upwards [nhdsWithin_le_nhds hs, nhdsWithin_le_nhds hgt, self_mem_nhdsWithin]
      with x h1 h2 h3
    rw [sign_neg (sub_neg.2 (show x < t from h3)), sign_eq_neg_one_iff, sub_neg] at h1
    exact ⟨h2.le, h1.le⟩

/-- Next to an end on a level of the box, with the inside of the box on the side `s`, the slice
lies on the side `s`. -/
theorem side_of_end {s : Set ℝ} {H : ℝ} (hc : Continuous g)
    (hI : ∀ᶠ x in 𝓝[s] t, g x ∈ Ioo 0 H) (ht : g t = 0 ∨ g t = H) (hmem : g t ∈ Icc a b)
    (ha : 0 ≤ a) (hb : b ≤ H) (hab : a < b) : ∀ᶠ x in 𝓝[s] t, g x ∈ Icc a b := by
  rcases ht with h0 | hH
  · have ha0 : a = 0 := le_antisymm (h0 ▸ hmem.1) ha
    have hlt : ∀ᶠ x in 𝓝 t, g x < b :=
      hc.continuousAt.eventually_lt continuousAt_const (by rw [h0, ← ha0]; exact hab)
    filter_upwards [hI, nhdsWithin_le_nhds hlt] with x h1 h2
    exact ⟨ha0 ▸ h1.1.le, h2.le⟩
  · have hbH : b = H := le_antisymm hb (hH ▸ hmem.2)
    have hgt : ∀ᶠ x in 𝓝 t, a < g x :=
      continuousAt_const.eventually_lt hc.continuousAt (by rw [hH, ← hbH]; exact hab)
    filter_upwards [hI, nhdsWithin_le_nhds hgt] with x h1 h2
    exact ⟨h2.le, hbH ▸ h1.2.le⟩

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set Filter Topology

variable {f : ℝ → ℝ} {a b u v : ℝ} {F : Finset ℝ}

open scoped Classical in
/-- With no isolated slice point, the slice set is the union of the nondegenerate slice
intervals of the boundary cut points. -/
theorem sliceSet_eq_biUnion_pieces (hf : Continuous f) (hu : u ∈ F) (hv : v ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc u v) (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∈ F)
    (hacc : ∀ t ∈ Icc u v, f t ∈ Icc a b → NotIsolated f a b u v t) :
    {t ∈ Icc u v | f t ∈ Icc a b} =
      ⋃ p ∈ (consecutivePairs (boundaryCuts f a b u v F)).filter
        (fun p => f ((p.1 + p.2) / 2) ∈ Icc a b), Icc p.1 p.2 := by
  set G := boundaryCuts f a b u v F with hGdef
  have hdec := sliceSet_eq_biUnion_boundary hf hu hv hF hlev
  have hG : ∀ x ∈ G, x ∈ Icc u v := fun x hx => hF x (mem_boundaryCuts.1 hx).1
  have hlev' : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∉ G → t ∈ interior (sliceSet f a b) := by
    intro t ht hl htG
    by_contra hint
    exact htG (mem_boundaryCuts.2 ⟨hlev t ht hl, Or.inr (Or.inr hint)⟩)
  set N : Set ℝ := ⋃ p ∈ (consecutivePairs G).filter
    (fun p => f ((p.1 + p.2) / 2) ∈ Icc a b), Icc p.1 p.2 with hNdef
  ext t
  constructor
  · intro ht
    by_contra htN
    have hNc : IsClosed N := isClosed_biUnion_finset fun p _ => isClosed_Icc
    have hDc : IsClosed ((G.erase t : Finset ℝ) : Set ℝ) := (G.erase t).finite_toSet.isClosed
    have htND : t ∉ N ∪ ((G.erase t : Finset ℝ) : Set ℝ) := by
      rintro (h | h)
      · exact htN h
      · simp at h
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.1 ((hNc.union hDc).isOpen_compl.mem_nhds htND)
    obtain ⟨x, hxI, hfx, hxt, hxd⟩ := hacc t ht.1 ht.2 ε hε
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
  · intro ht
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 ht
    obtain ⟨hpc, hpm⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨hsG, hs'G⟩, -, -⟩ := mem_consecutivePairs.1 hpc
    exact ⟨Icc_subset_Icc (hG _ hsG).1 (hG _ hs'G).2 htp,
      Icc_subset_sliceSet hf hlev' hG hpc hpm htp⟩

variable {X₀ : TangleSkeleton} (K : Tangle X₀)

/-- The height of an arc is continuous. -/
theorem continuous_arcHeight (j : Fin X₀.arcs) : Continuous (arcHeight K j) :=
  continuous_height.comp (K.arc_contDiff j).continuous

/-- For levels `0 ≤ a < b ≤ h` cutting `K` admissibly, no slice point of an arc is isolated. -/
theorem arc_notIsolated {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) (j : Fin X₀.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hft : arcHeight K j t ∈ Icc a b) :
    NotIsolated (arcHeight K j) a b 0 1 t := by
  have hc := continuous_arcHeight K j
  have hI : ∀ x ∈ Ioo (0 : ℝ) 1, arcHeight K j x ∈ Ioo 0 K.height := fun x hx =>
    arc_height_mem K j hx
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have hend : arcHeight K j 0 = 0 ∨ arcHeight K j 0 = K.height := by
      simpa [arcHeight] using arc_end_height K j false
    refine notIsolated_of_right le_rfl zero_lt_one (side_of_end hc ?_ hend hft ha hb hab)
    filter_upwards [Ioo_mem_nhdsGT_of_lt zero_lt_one] with x hx using hI x hx
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    have hend : arcHeight K j 1 = 0 ∨ arcHeight K j 1 = K.height := by
      simpa [arcHeight] using arc_end_height K j true
    refine notIsolated_of_left zero_lt_one le_rfl (side_of_end hc ?_ hend hft ha hb hab)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using hI x hx
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  have hside : (∀ᶠ x in 𝓝[>] t, arcHeight K j x ∈ Icc a b) ∨
      ∀ᶠ x in 𝓝[<] t, arcHeight K j x ∈ Icc a b := by
    by_cases hta : arcHeight K j t = a
    · have := (h.2 j).1 t htI hta
      simp only [if_true] at this
      exact side_of_level_lower hc hab hta this
    by_cases htb : arcHeight K j t = b
    · have := (h.2 j).2 t htI htb
      simp only [Bool.false_eq_true, if_false] at this
      exact side_of_level_upper hc hab htb this
    have hIoo : arcHeight K j t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hft.1 (Ne.symm hta), lt_of_le_of_ne hft.2 htb⟩
    left
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage hc).mem_nhds hIoo)] with x hx
    exact Ioo_subset_Icc_self hx
  rcases hside with hr | hl
  · exact notIsolated_of_right ht.1 h1 hr
  · exact notIsolated_of_left h0 ht.2 hl

/-- Steps (ii) and (iv) on an arc: for levels `0 ≤ a < b ≤ h` cutting `K` admissibly, the slice
parameters of an arc are the union of its maximal pieces. -/
theorem arc_sliceSet_eq_pieces {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ K.height) (j : Fin X₀.arcs) :
    {t ∈ Icc (0 : ℝ) 1 | arcHeight K j t ∈ Icc a b} =
      ⋃ p ∈ arcPieces K h j, Icc p.1 p.2 := by
  refine sliceSet_eq_biUnion_pieces (continuous_arcHeight K j) (by simp [arcCutPoints])
    (by simp [arcCutPoints]) ?_ ?_ fun t ht hft => arc_notIsolated K h ha hab hb j ht hft
  · intro x hx
    simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
      mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact hx.1
    · exact hx.1
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro t ht hl
    simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq]
    exact Or.inl (hl.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)

/-- Distinct maximal pieces of an arc are disjoint. -/
theorem arcPieces_disjoint {a b : ℝ} (h : KontsevichCarriers.SliceLevelsAdmissible K a b)
    (j : Fin X₀.arcs) {p q : ℝ × ℝ} (hp : p ∈ arcPieces K h j) (hq : q ∈ arcPieces K h j)
    (hpq : p ≠ q) : Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
  classical
  have hp' := Finset.mem_filter.1 hp
  have hq' := Finset.mem_filter.1 hq
  refine disjoint_of_mem_boundary (continuous_arcHeight K j) ?_ ?_ hp'.1 hq'.1 hp'.2 hq'.2 hpq
  · intro x hx
    simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union,
      mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact hx.1
    · exact hx.1
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro t ht hl
    simp only [arcCutPoints, Finset.mem_union, Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq]
    exact Or.inl (hl.imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩)

end SliceCutting

end


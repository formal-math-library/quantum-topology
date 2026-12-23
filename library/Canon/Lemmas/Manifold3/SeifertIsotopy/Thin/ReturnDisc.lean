/-
Discs cut off a periodic strip by returning arcs of a level.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Mathlib.Analysis.Complex.Convex

/-!
# Discs cut off a periodic strip

An arc of the strip `-1 ≤ re z ≤ 1` with its ends on one edge and its interior inside cuts off,
with the segment of the edge between its ends, a Jordan domain. The domain lies in the strip and
meets the boundary of the strip in the segment alone, so a second arc which starts inside the
segment and avoids the first ends inside it too.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsReturnArc`: such an arc, from one edge back to it.
* `Manifold3.SeifertIsotopy.Thin.edgeSegment`: the segment, parametrised on `[-1, 1]`.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsReturnArc.cell_subset_strip`
* `Manifold3.SeifertIsotopy.Thin.IsReturnArc.im_mem_of_mem_cell`
* `Manifold3.SeifertIsotopy.Thin.IsReturnArc.right_mem_of_left_mem`
-/

open Set Function Filter Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- An arc of the strip with ends on the edge `re = e` at heights `a < b`. -/
structure IsReturnArc (e a b : ℝ) (β : ℝ → ℂ) : Prop where
  edge : e = 1 ∨ e = -1
  lt : a < b
  continuousOn : ContinuousOn β (Icc (-1) 1)
  injOn : InjOn β (Icc (-1) 1)
  left : β (-1) = ⟨e, a⟩
  right : β 1 = ⟨e, b⟩
  interior_mem : ∀ y ∈ Ioo (-1 : ℝ) 1, (β y).re ∈ Ioo (-1 : ℝ) 1

/-- The segment of the edge from height `a` to height `b`. -/
def edgeSegment (e a b : ℝ) (y : ℝ) : ℂ :=
  ⟨e, a + (y + 1) / 2 * (b - a)⟩

/-- The boundary of the domain cut off by an arc. -/
def returnCurve (e a b : ℝ) (β : ℝ → ℂ) : Set ℂ :=
  edgeSegment e a b '' Icc (-1) 1 ∪ β '' Icc (-1) 1

namespace IsReturnArc

variable {e a b : ℝ} {β : ℝ → ℂ} (h : IsReturnArc e a b β)
include h

/-- The segment is injective. -/
theorem injOn_edgeSegment : InjOn (edgeSegment e a b) (Icc (-1) 1) := fun x _ y _ hxy => by
  have := congrArg Complex.im hxy
  simp only [edgeSegment] at this
  nlinarith [h.lt]

omit h in
/-- The segment is continuous. -/
theorem continuous_edgeSegment : Continuous (edgeSegment e a b) := by
  have : edgeSegment e a b = fun y => ((e : ℂ) + ((a + (y + 1) / 2 * (b - a) : ℝ) : ℂ) * Complex.I) := by
    funext y; apply Complex.ext <;> simp [edgeSegment]
  rw [this]
  fun_prop

omit h in
/-- The ends of the segment. -/
theorem edgeSegment_ends : edgeSegment e a b (-1) = ⟨e, a⟩ ∧ edgeSegment e a b 1 = ⟨e, b⟩ := by
  constructor <;> apply Complex.ext <;> simp [edgeSegment]

/-- The segment meets the arc in the ends only. -/
theorem edgeSegment_ne {x y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : edgeSegment e a b x ≠ β y :=
  fun he => by
    have := h.interior_mem y hy
    rw [← he] at this
    rcases h.edge with rfl | rfl <;> simp [edgeSegment] at this

/-- The boundary of the domain is a Jordan curve. -/
theorem isJordanCurve : Jordan.IsJordanCurve (returnCurve e a b β) := by
  obtain ⟨h₁, h₂⟩ := edgeSegment_ends (e := e) (a := a) (b := b)
  have A₁ : Jordan.IsArc (edgeSegment e a b '' Icc (-1) 1) ⟨e, a⟩ ⟨e, b⟩ := by
    rw [← h₁, ← h₂]
    exact Jordan.IsArc.of_Icc (by norm_num) continuous_edgeSegment.continuousOn h.injOn_edgeSegment
  have A₂ : Jordan.IsArc (β '' Icc (-1) 1) ⟨e, a⟩ ⟨e, b⟩ := by
    rw [← h.left, ← h.right]
    exact Jordan.IsArc.of_Icc (by norm_num) h.continuousOn h.injOn
  refine A₁.isJordanCurve_union A₂.symm (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨x, -, rfl⟩, y, hy, he⟩
    rcases hy.1.eq_or_lt with rfl | h1
    · exact Or.inl (he.symm.trans h.left)
    rcases hy.2.eq_or_lt with rfl | h2
    · exact Or.inr (he.symm.trans h.right)
    · exact absurd he.symm (h.edgeSegment_ne ⟨h1, h2⟩)
  · rintro _ (rfl | rfl)
    · exact ⟨A₁.left_mem, A₂.left_mem⟩
    · exact ⟨A₁.right_mem, A₂.right_mem⟩

/-- A point of the boundary lies on the segment or strictly inside the strip. -/
theorem mem_returnCurve {z : ℂ} (hz : z ∈ returnCurve e a b β) :
    (z.re = e ∧ z.im ∈ Icc a b) ∨ z.re ∈ Ioo (-1 : ℝ) 1 := by
  rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    simp only [edgeSegment, mem_Icc]
    constructor <;> nlinarith [h.lt, hx.1, hx.2]
  · rcases hy.1.eq_or_lt with rfl | h1
    · exact Or.inl ⟨by rw [h.left], by rw [h.left]; exact ⟨le_rfl, h.lt.le⟩⟩
    rcases hy.2.eq_or_lt with rfl | h2
    · exact Or.inl ⟨by rw [h.right], by rw [h.right]; exact ⟨h.lt.le, le_rfl⟩⟩
    · exact Or.inr (h.interior_mem y ⟨h1, h2⟩)

/-- A connected unbounded set off the boundary avoids the domain. -/
theorem notMem_cell_of_unbounded {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S (returnCurve e a b β)) (hu : ¬Bornology.IsBounded S) {z : ℂ} (hz : z ∈ S) :
    z ∉ Jordan.cell (returnCurve e a b β) := by
  have hzK : z ∉ returnCurve e a b β := hd.notMem_of_mem_left hz
  rintro (hin | hK)
  · exact hu ((Jordan.isBounded_inside h.isJordanCurve.isCompact).subset
      (Jordan.subset_inside_of_isPreconnected hS hd hz hin))
  · exact hzK hK

omit h in
/-- A set containing the points of a half line is unbounded. -/
theorem not_isBounded_of_ray {S : Set ℂ} {p v : ℂ} (hv : v ≠ 0)
    (hS : ∀ s : ℝ, 0 ≤ s → p + s • v ∈ S) : ¬Bornology.IsBounded S := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  set s : ℝ := (|R| + ‖p‖ + 1) / ‖v‖
  have h1 := mem_closedBall_zero_iff.1 (hR (hS s (div_nonneg (by positivity) (norm_nonneg v))))
  have h2 : ‖s • v‖ ≤ ‖p + s • v‖ + ‖p‖ := by
    simpa using norm_sub_le (p + s • v) p
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (norm_nonneg v)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at h2
  linarith [le_abs_self R]

/-- The domain lies in the strip. -/
theorem cell_subset_strip {z : ℂ} (hz : z ∈ Jordan.cell (returnCurve e a b β)) :
    z.re ∈ Icc (-1 : ℝ) 1 := by
  have hJ : ∀ w ∈ returnCurve e a b β, w.re ∈ Icc (-1 : ℝ) 1 := fun w hw => by
    rcases h.mem_returnCurve hw with ⟨he, -⟩ | hi
    · rw [he]; rcases h.edge with rfl | rfl <;> norm_num
    · exact Ioo_subset_Icc_self hi
  by_contra hout
  rw [mem_Icc, not_and_or, not_le, not_le] at hout
  rcases hout with hlt | hlt
  · exact h.notMem_cell_of_unbounded (S := {w : ℂ | w.re < -1})
      (convex_halfSpace_re_lt (-1)).isPreconnected
      (disjoint_left.2 fun w hw hwJ => absurd (hJ w hwJ).1 (not_le.2 hw))
      (not_isBounded_of_ray (p := z) (v := -1) (by norm_num)
        fun s hs => by simp; linarith) hlt hz
  · exact h.notMem_cell_of_unbounded (S := {w : ℂ | 1 < w.re})
      (convex_halfSpace_re_gt 1).isPreconnected
      (disjoint_left.2 fun w hw hwJ => absurd (hJ w hwJ).2 (not_le.2 hw))
      (not_isBounded_of_ray (p := z) (v := 1) (by norm_num)
        fun s hs => by simp; linarith) hlt hz

/-- The domain meets the boundary of the strip in the segment. -/
theorem im_mem_of_mem_cell {z : ℂ} (hz : z ∈ Jordan.cell (returnCurve e a b β))
    (hre : z.re = 1 ∨ z.re = -1) : z.re = e ∧ z.im ∈ Icc a b := by
  by_contra hcon
  have key : ∀ {S : Set ℂ}, IsPreconnected S → (∀ w ∈ S, w.re = z.re) →
      (∀ w ∈ S, w.re = e → w.im ∉ Icc a b) → ¬Bornology.IsBounded S → z ∈ S → False :=
    fun {S} hS hre' him hu hzS => h.notMem_cell_of_unbounded hS
      (disjoint_left.2 fun w hw hwJ => by
        rcases h.mem_returnCurve hwJ with ⟨he, hi⟩ | hi
        · exact him w hw he hi
        · rw [hre' w hw] at hi; rcases hre with h' | h' <;> simp [h'] at hi) hu hzS hz
  have hvert : ∀ {D : Set ℝ}, Convex ℝ D → IsPreconnected {w : ℂ | w.re = z.re ∧ w.im ∈ D} :=
    fun {D} hD => ((convex_hyperplane Complex.reLm.isLinear z.re).inter
      (hD.linear_preimage Complex.imLm)).isPreconnected
  by_cases hze : z.re = e
  · rcases not_and_or.1 hcon |>.resolve_left (not_not.2 hze) |> not_and_or.1 with hlo | hhi
    · exact key (hvert (convex_Iio a)) (fun w hw => hw.1)
        (fun w hw _ hi => absurd hi.1 (not_le.2 hw.2))
        (not_isBounded_of_ray (p := z) (v := -Complex.I) (by simp)
          fun s hs => ⟨by simp, by simp; linarith [not_le.1 hlo]⟩) ⟨rfl, not_le.1 hlo⟩
    · exact key (hvert (convex_Ioi b)) (fun w hw => hw.1)
        (fun w hw _ hi => absurd hi.2 (not_le.2 hw.2))
        (not_isBounded_of_ray (p := z) (v := Complex.I) (by simp)
          fun s hs => ⟨by simp, by simp; linarith [not_le.1 hhi]⟩) ⟨rfl, not_le.1 hhi⟩
  · exact key (hvert convex_univ) (fun w hw => hw.1) (fun w hw hwe => absurd (hw.1 ▸ hwe) hze)
      (not_isBounded_of_ray (p := z) (v := Complex.I) (by simp) fun s hs => ⟨by simp, trivial⟩)
      ⟨rfl, trivial⟩

/-- Near an inner point of the segment the strip lies inside the boundary curve. -/
theorem exists_ball_subset_inside {c : ℝ} (hc : c ∈ Ioo a b) :
    ∃ ρ > 0, ∀ z ∈ ball (⟨e, c⟩ : ℂ) ρ, z.re ∈ Ioo (-1 : ℝ) 1 →
      z ∈ Jordan.inside (returnCurve e a b β) := by
  have hβc : IsClosed (β '' Icc (-1) 1) :=
    (isCompact_Icc.image_of_continuousOn h.continuousOn).isClosed
  have hne : (⟨e, c⟩ : ℂ) ∉ β '' Icc (-1) 1 := by
    rintro ⟨y, hy, he⟩
    rcases hy.1.eq_or_lt with rfl | h1
    · rw [h.left] at he
      exact hc.1.ne (congrArg Complex.im he)
    rcases hy.2.eq_or_lt with rfl | h2
    · rw [h.right] at he
      exact hc.2.ne' (congrArg Complex.im he)
    · have := h.interior_mem y ⟨h1, h2⟩
      rw [he] at this
      rcases h.edge with rfl | rfl <;> simp at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hβc.isOpen_compl _ hne
  refine ⟨ρ, hρ, fun z hz hzs => ?_⟩
  set B : Set ℂ := ball (⟨e, c⟩ : ℂ) ρ ∩ {w | w.re ∈ Ioo (-1 : ℝ) 1}
  have hB : IsPreconnected B :=
    ((convex_ball _ _).inter ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm)).isPreconnected
  have hBd : Disjoint B (returnCurve e a b β) := by
    refine disjoint_left.2 fun w hw hwJ => ?_
    rcases hwJ with ⟨x, -, rfl⟩ | hw'
    · have := hw.2
      rcases h.edge with rfl | rfl <;> simp [edgeSegment] at this
    · exact hball hw.1 hw'
  have hcJ : (⟨e, c⟩ : ℂ) ∈ returnCurve e a b β := by
    refine Or.inl ⟨2 * (c - a) / (b - a) - 1, ⟨?_, ?_⟩, ?_⟩
    · have := div_nonneg (by linarith [hc.1] : (0 : ℝ) ≤ 2 * (c - a)) (sub_pos.2 h.lt).le
      linarith
    · have : 2 * (c - a) / (b - a) ≤ 2 :=
        (div_le_iff₀ (sub_pos.2 h.lt)).2 (by linarith [hc.2])
      linarith
    · refine Complex.ext rfl ?_
      simp only [edgeSegment]
      have := (sub_pos.2 h.lt).ne'
      field_simp
      ring
  rw [← h.isJordanCurve.frontier_inside] at hcJ
  obtain ⟨w, hw, hwin⟩ := mem_closure_iff.1 hcJ.1 _ isOpen_ball (mem_ball_self hρ)
  have hsub : Jordan.inside (returnCurve e a b β) ⊆ {w | w.re ∈ Ioo (-1 : ℝ) 1} := by
    intro u hu
    obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 h.isJordanCurve.isOpen_inside u hu
    have h1 : u + ((r / 2 : ℝ) : ℂ) ∈ ball u r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h2 : u - ((r / 2 : ℝ) : ℂ) ∈ ball u r := by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have := (h.cell_subset_strip (Or.inl (hru h1))).2
    have := (h.cell_subset_strip (Or.inl (hru h2))).1
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at *
    exact ⟨by linarith, by linarith⟩
  exact Jordan.subset_inside_of_isPreconnected hB hBd ⟨hw, hsub hwin⟩ hwin ⟨hz, hzs⟩

/-- An arc which starts at an inner point of the segment and avoids the given one returns to the
segment. -/
theorem right_mem_of_left_mem {β' : ℝ → ℂ} (hc' : ContinuousOn β' (Icc (-1) 1))
    (hin : ∀ y ∈ Ioo (-1 : ℝ) 1, (β' y).re ∈ Ioo (-1 : ℝ) 1)
    (hd : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, β' y ≠ β x) (h0 : (β' (-1)).re = e)
    (hi : (β' (-1)).im ∈ Ioo a b) (h1 : (β' 1).re = 1 ∨ (β' 1).re = -1) :
    (β' 1).re = e ∧ (β' 1).im ∈ Icc a b := by
  set J := returnCurve e a b β
  have hIcc : Icc (-1 : ℝ) 1 = closure (Ioo (-1 : ℝ) 1) := (closure_Ioo (by norm_num)).symm
  have hdJ : Disjoint (β' '' Ioo (-1) 1) J := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ (⟨x, -, hx⟩ | ⟨x, hx, hx'⟩)
    · have := hin y hy
      rw [← hx] at this
      rcases h.edge with rfl | rfl <;> simp [edgeSegment] at this
    · exact hd y hy x hx hx'.symm
  obtain ⟨ρ, hρ, hball⟩ := h.exists_ball_subset_inside hi
  obtain ⟨y₀, hy₀, hmem⟩ : ∃ y₀ ∈ Ioo (-1 : ℝ) 1, β' y₀ ∈ ball (⟨e, (β' (-1)).im⟩ : ℂ) ρ := by
    have hlim : Tendsto β' (𝓝[Ioo (-1) 1] (-1)) (𝓝 (β' (-1))) :=
      (hc' (-1) (left_mem_Icc.2 (by norm_num))).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    rw [show (⟨e, (β' (-1)).im⟩ : ℂ) = β' (-1) from Complex.ext h0.symm rfl]
    have : (𝓝[Ioo (-1 : ℝ) 1] (-1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hIcc ▸ left_mem_Icc.2 (by norm_num))
    obtain ⟨y₀, h₁, h₂⟩ :=
      ((hlim.eventually (ball_mem_nhds _ hρ)).and self_mem_nhdsWithin).exists
    exact ⟨y₀, h₂, h₁⟩
  have hsub : β' '' Ioo (-1) 1 ⊆ Jordan.inside J :=
    Jordan.subset_inside_of_isPreconnected
      (isPreconnected_Ioo.image _ (hc'.mono Ioo_subset_Icc_self)) hdJ ⟨y₀, hy₀, rfl⟩
      (hball _ hmem (hin y₀ hy₀))
  have hcell : β' 1 ∈ Jordan.cell J := by
    rw [h.isJordanCurve.cell_eq_closure]
    exact closure_mono hsub (ContinuousWithinAt.mem_closure_image
      ((hc' 1 (right_mem_Icc.2 (by norm_num))).mono Ioo_subset_Icc_self)
      (hIcc ▸ right_mem_Icc.2 (by norm_num)))
  exact h.im_mem_of_mem_cell hcell h1

end IsReturnArc

end Manifold3.SeifertIsotopy.Thin

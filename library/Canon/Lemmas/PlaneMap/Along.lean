import Canon.Lemmas.PlaneMap.Drawing

/-!
# The crossing count along an edge of a plane map

In the setting of `Canon.Lemmas.PlaneMap.Drawing`, this file shows that the signed crossing count
is the same at the point close to the tail of a dart `d` and slightly to its right and at the
point close to the head of `d` and slightly to the left of the opposite dart `α d`
(`PlaneMap.IsDrawing.eventually_rayCount_right_eq_left`).  The two points are joined by a segment
parallel to the edge, which meets no edge of the map when it is close enough to the edge.
-/

open Filter Topology

namespace PlaneMap

theorem isClosed_segment (a b : ℝ × ℝ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem quarter_neg (u : ℝ × ℝ) : quarter (-u) = -quarter u := by
  simp only [quarter, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]

/-- A segment parallel to the vector `u`, at a small distance from the line of `u` and starting
further away from the origin than that distance, does not meet the ray from the origin in any
direction `x`. -/
theorem eventually_offset_ne (u x : ℝ × ℝ) (hu : u ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s t : ℝ, 0 ≤ s → ε ≤ t →
      s • x ≠ t • u - ε ^ 2 • quarter u ∧ s • x ≠ t • u + ε ^ 2 • quarter u := by
  have hn : 0 < dot u u := dot_self_pos hu
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s t η : ℝ, 0 ≤ s → ε ≤ t → |η| = ε ^ 2 →
      s • x ≠ t • u + η • quarter u := by
    by_cases hc : cross u x = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε s t η hs ht hη heq
      have hε' : 0 < ε := hε
      have h1 := congrArg (cross u) heq
      rw [cross_smul_right, cross_add_right, cross_smul_right, cross_smul_right, cross_self,
        cross_quarter_self, hc] at h1
      have h2 : η * dot u u = 0 := by linarith
      have hη0 : η = 0 := by
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact h3
        · exact absurd h3 hn.ne'
      rw [hη0, abs_zero] at hη
      have h4 : 0 < ε ^ 2 := pow_pos hε' 2
      exact h4.not_ge hη.ge
    · have hlim : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * |dot u x| < |cross u x| := by
        have hcont : ContinuousAt (fun ε : ℝ => ε * |dot u x|) 0 := by fun_prop
        have h0 : (0 : ℝ) * |dot u x| < |cross u x| := by
          rw [zero_mul]
          exact abs_pos.2 hc
        exact (hcont.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hlim, self_mem_nhdsWithin] with ε hlim hε s t η hs ht hη heq
      have hε' : 0 < ε := hε
      have h1 := congrArg (cross u) heq
      rw [cross_smul_right, cross_add_right, cross_smul_right, cross_smul_right, cross_self,
        cross_quarter_self, mul_zero, zero_add] at h1
      have h2 := congrArg (dot u) heq
      rw [dot_smul_right, dot_add_right, dot_smul_right, dot_smul_right, dot_quarter_self,
        mul_zero, add_zero] at h2
      have h3 : s * |cross u x| = ε ^ 2 * dot u u := by
        have h3' : |s * cross u x| = |η * dot u u| := by rw [h1]
        rw [abs_mul, abs_mul, abs_of_nonneg hs, hη, abs_of_pos hn] at h3'
        exact h3'
      have h4 : t * dot u u ≤ s * |dot u x| := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hs
      have h5 : t * |cross u x| ≤ ε ^ 2 * |dot u x| := by
        have h6 : t * dot u u * |cross u x| ≤ s * |dot u x| * |cross u x| :=
          mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
        have h7 : s * |dot u x| * |cross u x| = ε ^ 2 * |dot u x| * dot u u := by
          rw [mul_right_comm, h3]
          exact mul_right_comm _ _ _
        have h8 : t * |cross u x| * dot u u ≤ ε ^ 2 * |dot u x| * dot u u := by
          rw [← h7]
          calc t * |cross u x| * dot u u = t * dot u u * |cross u x| := mul_right_comm _ _ _
            _ ≤ s * |dot u x| * |cross u x| := h6
        exact le_of_mul_le_mul_right h8 hn
      have h9 : ε * |cross u x| ≤ ε * (ε * |dot u x|) := by
        rw [← mul_assoc, ← sq]
        exact le_trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) h5
      have h10 := le_of_mul_le_mul_left h9 hε'
      exact hlim.not_ge h10
  filter_upwards [key] with ε hkey s t hs ht
  have hε2 : |ε ^ 2| = ε ^ 2 := abs_of_nonneg (sq_nonneg ε)
  refine ⟨?_, hkey s t (ε ^ 2) hs ht hε2⟩
  have h1 := hkey s t (-ε ^ 2) hs ht (by rw [abs_neg, hε2])
  rwa [neg_smul, ← sub_eq_add_neg] at h1

/-- The offset segment along the vector `u` from `v` does not meet a segment that starts at
`v`. -/
theorem eventually_offset_not_mem_left (v u q : ℝ × ℝ) (hu : u ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ε ≤ t →
      v + t • u - ε ^ 2 • quarter u ∉ segment ℝ v q := by
  filter_upwards [eventually_offset_ne u (q - v) hu] with ε hε t ht hmem
  have hq : q = v + (q - v) := by abel
  rw [hq] at hmem
  obtain ⟨s, hs0, _, hs⟩ := exists_eq_add_smul_of_mem_segment hmem
  rw [add_sub_assoc] at hs
  exact (hε s t hs0 ht).1 (add_left_cancel hs).symm

/-- The offset segment along the vector `u` from `v` does not meet a segment that starts at
`v + u`. -/
theorem eventually_offset_not_mem_right (v u q : ℝ × ℝ) (hu : u ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ, t ≤ 1 - ε →
      v + t • u - ε ^ 2 • quarter u ∉ segment ℝ (v + u) q := by
  filter_upwards [eventually_offset_ne (-u) (q - (v + u)) (neg_ne_zero.2 hu)] with ε hε t ht hmem
  have hq : q = v + u + (q - (v + u)) := by abel
  rw [hq] at hmem
  obtain ⟨s, hs0, _, hs⟩ := exists_eq_add_smul_of_mem_segment hmem
  refine (hε s (1 - t) hs0 (le_sub_comm.1 ht)).2 ?_
  have h1 : v + t • u - ε ^ 2 • quarter u =
      v + u + ((1 - t) • -u + ε ^ 2 • quarter (-u)) := by
    simp only [quarter_neg, sub_smul, one_smul, smul_neg]
    abel
  rw [h1] at hs
  exact (add_left_cancel hs).symm

/-- The offset segment along the vector `u` from `v` does not meet a closed set that is disjoint
from the segment from `v` to `v + u`. -/
theorem eventually_offset_not_mem_of_isClosed (v u : ℝ × ℝ) {F : Set (ℝ × ℝ)} (hF : IsClosed F)
    (hd : ∀ p ∈ segment ℝ v (v + u), p ∉ F) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      v + t • u - ε ^ 2 • quarter u ∉ F := by
  have hg : Continuous fun z : ℝ × ℝ => v + z.2 • u - z.1 ^ 2 • quarter u := by fun_prop
  have hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
      v + z.2 • u - z.1 ^ 2 • quarter u ∉ F := by
    intro t ht
    have h0 : v + t • u - (0 : ℝ) ^ 2 • quarter u ∈ Fᶜ := by
      rw [zero_pow two_ne_zero, zero_smul, sub_zero]
      exact hd _ (add_smul_mem_segment v u ht.1 ht.2)
    exact hg.continuousAt.eventually (hF.isOpen_compl.mem_nhds h0)
  have h1 := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (ε t : ℝ) => v + t • u - ε ^ 2 • quarter u ∉ F) hP
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with ε hε t ht0 ht1
  exact hε t ⟨ht0, ht1⟩

namespace IsDrawing

variable {X : Type*} {σ α : Equiv.Perm X} {pos : X → ℝ × ℝ}

/-- The offset segment along a dart `d`, on its right, meets no edge of the map when it is close
to `d`. -/
theorem eventually_offset_not_mem (h : IsDrawing σ α pos) (d e : X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ε ≤ t → t ≤ 1 - ε →
      pos d + t • (pos (α d) - pos d) - ε ^ 2 • quarter (pos (α d) - pos d) ∉
        segment ℝ (pos e) (pos (α e)) := by
  have hu : pos (α d) - pos d ≠ 0 := h.dir_ne_zero d
  have hw : pos d + (pos (α d) - pos d) = pos (α d) := by abel
  by_cases h1 : pos e = pos d
  · filter_upwards [eventually_offset_not_mem_left (pos d) _ (pos (α e)) hu] with ε hε t ht _
    rw [h1]
    exact hε t ht
  by_cases h2 : pos (α e) = pos d
  · filter_upwards [eventually_offset_not_mem_left (pos d) _ (pos e) hu] with ε hε t ht _
    rw [segment_symm, h2]
    exact hε t ht
  by_cases h3 : pos e = pos (α d)
  · filter_upwards [eventually_offset_not_mem_right (pos d) _ (pos (α e)) hu] with ε hε t _ ht
    rw [h3]
    have h4 := hε t ht
    rwa [hw] at h4
  by_cases h4 : pos (α e) = pos (α d)
  · filter_upwards [eventually_offset_not_mem_right (pos d) _ (pos e) hu] with ε hε t _ ht
    rw [segment_symm, h4]
    have h5 := hε t ht
    rwa [hw] at h5
  have hd : ∀ p ∈ segment ℝ (pos d) (pos d + (pos (α d) - pos d)),
      p ∉ segment ℝ (pos e) (pos (α e)) := by
    rw [hw]
    intro p hp hp'
    have hed : e ≠ d := fun hed => h1 (by rw [hed])
    have hed' : e ≠ α d := fun hed => h3 (by rw [hed])
    rcases h.disjoint d e hed hed' p hp hp' with h5 | h5
    · rw [h5] at hp'
      exact h.not_mem_segment h1 h2 hp'
    · rw [h5] at hp'
      exact h.not_mem_segment h3 h4 hp'
  filter_upwards [eventually_offset_not_mem_of_isClosed (pos d) _ (isClosed_segment _ _) hd,
    self_mem_nhdsWithin] with ε hε hpos t ht ht'
  have hε' : 0 < ε := hpos
  exact hε t (hε'.le.trans ht) (ht'.trans (sub_le_self _ hε'.le))

/-- The points close to a dart and slightly to its right or to its left do not lie on the
vertical line through any vertex, if different vertices have different abscissas. -/
theorem eventually_fst_ne_side (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) (d e : X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (pos e).1 ≠ (rightPt α pos d ε).1 ∧ (pos e).1 ≠ (leftPt α pos d ε).1 := by
  by_cases he : pos e = pos d
  · filter_upwards [eventually_side_fst_ne_zero (h.dir_fst_ne_zero hG d), self_mem_nhdsWithin]
      with ε hS hε
    have hε' : 0 < ε := hε
    rw [he, rightPt, leftPt, Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      smul_eq_mul, smul_eq_mul]
    constructor
    · intro h1
      exact mul_ne_zero hε'.ne' hS.2 (by linarith)
    · intro h1
      exact mul_ne_zero hε'.ne' hS.1 (by linarith)
  · have hne : (pos d).1 ≠ (pos e).1 := hG d e (Ne.symm he)
    have hR : Tendsto (fun ε : ℝ => (rightPt α pos d ε).1) (𝓝[>] 0) (𝓝 (pos d).1) := by
      have h1 := (tendsto_smul_sideR (pos (α d) - pos d)).const_add (pos d)
      rw [add_zero] at h1
      exact (continuous_fst.tendsto _).comp h1
    have hL : Tendsto (fun ε : ℝ => (leftPt α pos d ε).1) (𝓝[>] 0) (𝓝 (pos d).1) := by
      have h1 := (tendsto_smul_sideL (pos (α d) - pos d)).const_add (pos d)
      rw [add_zero] at h1
      exact (continuous_fst.tendsto _).comp h1
    filter_upwards [hR.eventually_ne hne, hL.eventually_ne hne] with ε h1 h2
    exact ⟨h1.symm, h2.symm⟩

variable [Fintype X]

open Classical in
/-- **The crossing count on the right of a dart, near its tail, is the count on the left of the
opposite dart, near the tail of that dart.** -/
theorem eventually_rayCount_right_eq_left (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) {z : X → ℤ} (hz : ∀ d, z (α d) = -z d)
    (hflow : ∀ s : Set (ℝ × ℝ), ∑ d, (if pos d ∈ s then z d else 0) = 0) (d : X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rayCount α pos z (rightPt α pos d ε) = rayCount α pos z (leftPt α pos (α d) ε) := by
  have hu1 := h.dir_fst_ne_zero hG d
  have hdis : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ∀ t : ℝ, ε ≤ t → t ≤ 1 - ε →
      pos d + t • (pos (α d) - pos d) - ε ^ 2 • quarter (pos (α d) - pos d) ∉
        segment ℝ (pos e) (pos (α e)) :=
    eventually_all.2 fun e => h.eventually_offset_not_mem d e
  have hgenR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, (pos e).1 ≠ (rightPt α pos d ε).1 :=
    eventually_all.2 fun e => (h.eventually_fst_ne_side hG d e).mono fun ε hε => hε.1
  have hgenL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, (pos e).1 ≠ (leftPt α pos (α d) ε).1 :=
    eventually_all.2 fun e => (h.eventually_fst_ne_side hG (α d) e).mono fun ε hε => hε.2
  have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 2 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hdis, hgenR, hgenL, hhalf, self_mem_nhdsWithin]
    with ε hdis hgenR hgenL hhalf hε
  have hε' : 0 < ε := hε
  obtain ⟨u, hu⟩ : ∃ u, pos (α d) = pos d + u := ⟨pos (α d) - pos d, by abel⟩
  have e1 : pos (α d) - pos d = u := by rw [hu, add_sub_cancel_left]
  have ha : rightPt α pos d ε = pos d + ε • u - ε ^ 2 • quarter u := by
    rw [rightPt, e1, sideR, smul_sub, smul_smul, ← sq, add_sub_assoc]
  have hb : leftPt α pos (α d) ε = pos d + (1 - ε) • u - ε ^ 2 • quarter u := by
    have e2 : pos (α (α d)) - pos (α d) = -u := by
      rw [h.alpha_alpha, hu]
      abel
    rw [leftPt, e2, sideL, quarter_neg, hu]
    simp only [smul_add, smul_neg, smul_smul, sub_smul, one_smul, ← sq]
    abel
  have hseg : ∀ p ∈ segment ℝ (rightPt α pos d ε) (leftPt α pos (α d) ε),
      ∃ t : ℝ, ε ≤ t ∧ t ≤ 1 - ε ∧ p = pos d + t • u - ε ^ 2 • quarter u := by
    intro p hp
    rw [segment_eq_image'] at hp
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hp
    refine ⟨ε + θ * (1 - 2 * ε), ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · rw [ha, hb]
      have h2 : pos d + (1 - ε) • u - ε ^ 2 • quarter u -
          (pos d + ε • u - ε ^ 2 • quarter u) = (1 - 2 * ε) • u := by
        rw [sub_smul, sub_smul, one_smul, two_mul, add_smul]
        abel
      beta_reduce
      rw [h2, smul_smul, add_smul]
      abel
  have hdisj : ∀ e, ∀ p ∈ segment ℝ (rightPt α pos d ε) (leftPt α pos (α d) ε),
      p ∉ segment ℝ (pos e) (pos (α e)) := by
    intro e p hp
    obtain ⟨t, ht0, ht1, rfl⟩ := hseg p hp
    have h3 := hdis e t ht0 ht1
    rwa [e1] at h3
  have hvert : ∀ e, (pos e).1 ≠ (pos (α e)).1 := fun e => hG _ _ (h.pos_alpha e).symm
  have hdiff : (leftPt α pos (α d) ε).1 - (rightPt α pos d ε).1 = (1 - 2 * ε) * u.1 := by
    rw [ha, hb]
    simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    ring
  rw [e1] at hu1
  rcases lt_or_gt_of_ne hu1 with hneg | hpos
  · have hlt : (leftPt α pos (α d) ε).1 < (rightPt α pos d ε).1 := by
      have h4 : (1 - 2 * ε) * u.1 < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      exact sub_neg.1 (hdiff.trans_lt h4)
    exact (rayCount_eq_of_disjoint h.alpha_alpha hz hflow hvert hlt hgenL hgenR
      fun e p hp => hdisj e p (by rwa [segment_symm])).symm
  · have hlt : (rightPt α pos d ε).1 < (leftPt α pos (α d) ε).1 := by
      have h4 : 0 < (1 - 2 * ε) * u.1 := mul_pos (by linarith) hpos
      exact sub_pos.1 (h4.trans_eq hdiff.symm)
    exact rayCount_eq_of_disjoint h.alpha_alpha hz hflow hvert hlt hgenR hgenL hdisj

end IsDrawing

end PlaneMap

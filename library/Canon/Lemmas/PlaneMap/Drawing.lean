import Canon.Lemmas.PlaneMap.Local
import Canon.Lemmas.PlaneMap.Sector
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Maps drawn in the plane with straight edges

A combinatorial map is a type `X` of darts with a permutation `σ` (the rotation of the darts
around each vertex) and an involution `α` (the two darts of each edge).  This file says what it
means for a map to be drawn in the plane with straight edges, `PlaneMap.IsDrawing`, and studies
the signed crossing count of `Canon.Lemmas.PlaneMap.RayCount` at points close to a vertex and
slightly to the left or to the right of a dart:

* `PlaneMap.IsDrawing.eventually_rayCount_right_sub_left`: across a dart the count jumps by the
  weight of the dart;
* `PlaneMap.IsDrawing.eventually_rayCount_left_eq_right`: the count on the left of a dart is the
  count on the right of the next dart around the vertex.
-/

open Filter Topology

namespace PlaneMap

variable {X : Type*} {σ α : Equiv.Perm X} {pos : X → ℝ × ℝ}

/-- The map with vertex rotation `σ` and edge involution `α` is drawn in the plane with straight
edges: the dart `d` leaves the point `pos d` along the segment to `pos (α d)`.

* The darts of one vertex, and only they, leave the same point.
* The end points of an edge are different, and two different edges meet at most in a common end
  point.
* Around every vertex the rotation `σ` takes a dart to the next dart counterclockwise: no other
  dart of the vertex leaves it in a direction between those of `d` and `σ d`. -/
structure IsDrawing (σ α : Equiv.Perm X) (pos : X → ℝ × ℝ) : Prop where
  /-- The map `α` is an involution. -/
  alpha_alpha : ∀ d, α (α d) = d
  /-- The darts of a vertex leave the same point. -/
  pos_sigma : ∀ d, pos (σ d) = pos d
  /-- Darts that leave the same point belong to the same vertex. -/
  sameCycle : ∀ d e, pos d = pos e → σ.SameCycle d e
  /-- The end points of an edge are different. -/
  pos_alpha : ∀ d, pos (α d) ≠ pos d
  /-- Different edges meet at most in a common end point. -/
  disjoint : ∀ d e, e ≠ d → e ≠ α d → ∀ p, p ∈ segment ℝ (pos d) (pos (α d)) →
    p ∈ segment ℝ (pos e) (pos (α e)) → p = pos d ∨ p = pos (α d)
  /-- The rotation takes a dart to the next dart counterclockwise. -/
  ccw : ∀ d e, pos e = pos d → e ≠ d → e ≠ σ d →
    ¬ Ccw3 (pos (α d) - pos d) (pos (α e) - pos e) (pos (α (σ d)) - pos (σ d))

/-- The point at the fraction `t` of the way from `v` to `v + u` lies on the segment. -/
theorem add_smul_mem_segment (v u : ℝ × ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    v + t • u ∈ segment ℝ v (v + u) := by
  rw [segment_eq_image']
  exact ⟨t, ⟨h0, h1⟩, by rw [add_sub_cancel_left]⟩

/-- A point of the segment from `v` to `v + u` is `v + t • u` with `t` between `0` and `1`. -/
theorem exists_eq_add_smul_of_mem_segment {v u p : ℝ × ℝ} (h : p ∈ segment ℝ v (v + u)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = v + t • u := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, by rw [add_sub_cancel_left]⟩

namespace IsDrawing

theorem dir_ne_zero (h : IsDrawing σ α pos) (d : X) : pos (α d) - pos d ≠ 0 :=
  sub_ne_zero.2 (h.pos_alpha d)

/-- Two different darts of a vertex do not leave it in the same direction. -/
theorem not_parallel (h : IsDrawing σ α pos) {d e : X} (hde : e ≠ d) (hpos : pos e = pos d) :
    ¬ (cross (pos (α d) - pos d) (pos (α e) - pos e) = 0 ∧
      0 < dot (pos (α d) - pos d) (pos (α e) - pos e)) := by
  rintro ⟨hc, hd⟩
  obtain ⟨u, hu⟩ : ∃ u, pos (α d) = pos d + u := ⟨pos (α d) - pos d, by abel⟩
  obtain ⟨x, hx⟩ : ∃ x, pos (α e) = pos d + x := ⟨pos (α e) - pos d, by abel⟩
  rw [hpos, hu, hx, add_sub_cancel_left, add_sub_cancel_left] at hc hd
  have hu0 : u ≠ 0 := by
    have := h.dir_ne_zero d
    rwa [hu, add_sub_cancel_left] at this
  have hn : 0 < dot u u := dot_self_pos hu0
  have hxu : x = (dot u x / dot u u) • u := by
    have h1 := dot_self_smul u x
    rw [hc, zero_smul, add_zero] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = dot u x / dot u u := ⟨_, rfl⟩
  rw [← hlam] at hxu
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos hd hn
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 lam / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact half_pos (lt_min one_pos hlam0)
  have ht1 : t ≤ 1 / 2 := by
    rw [ht]
    exact div_le_div_of_nonneg_right (min_le_left 1 lam) zero_le_two
  have ht2 : t ≤ lam / 2 := by
    rw [ht]
    exact div_le_div_of_nonneg_right (min_le_right 1 lam) zero_le_two
  have hm1 : pos d + t • u ∈ segment ℝ (pos d) (pos (α d)) := by
    rw [hu]
    exact add_smul_mem_segment _ _ ht0.le (ht1.trans (by norm_num))
  have hm2 : pos d + t • u ∈ segment ℝ (pos e) (pos (α e)) := by
    rw [hpos, hx]
    have h2 : t • u = (t / lam) • x := by
      rw [hxu, smul_smul, div_mul_cancel₀ t hlam0.ne']
    rw [h2]
    refine add_smul_mem_segment _ _ (div_nonneg ht0.le hlam0.le) ?_
    rw [div_le_one hlam0]
    linarith
  have hne : e ≠ α d := by
    rintro rfl
    exact h.pos_alpha d hpos
  rcases h.disjoint d e hde hne _ hm1 hm2 with h3 | h3
  · have h4 : t • u = 0 := by
      have h5 : pos d + t • u = pos d + 0 := by rw [add_zero]; exact h3
      exact add_left_cancel h5
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact ht0.ne' h5
    · exact hu0 h5
  · rw [hu] at h3
    have h4 : t • u = (1 : ℝ) • u := by
      rw [one_smul]
      exact add_left_cancel h3
    have h5 : (t - 1) • u = 0 := by rw [sub_smul, h4, sub_self]
    rcases smul_eq_zero.1 h5 with h6 | h6
    · exact ht1.not_gt (sub_pos.1 (h6.symm.trans_lt (sub_lt_sub_left (by norm_num) _)))
    · exact hu0 h6

/-- A vertex does not lie on an edge of which it is not an end point. -/
theorem not_mem_segment (h : IsDrawing σ α pos) {e f : X} (h1 : pos e ≠ pos f)
    (h2 : pos (α e) ≠ pos f) : pos f ∉ segment ℝ (pos e) (pos (α e)) := by
  intro hmem
  have hfe : f ≠ e := fun hfe => h1 (by rw [hfe])
  have hfe' : f ≠ α e := fun hfe => h2 (by rw [hfe])
  rcases h.disjoint e f hfe hfe' _ hmem (left_mem_segment ℝ _ _) with h3 | h3
  · exact h1 h3.symm
  · exact h2 h3.symm

/-- If a vertex has more than one dart, the rotation moves its darts. -/
theorem sigma_ne (h : IsDrawing σ α pos) {d f : X} (hf : f ≠ d) (hpos : pos f = pos d) :
    σ d ≠ d := by
  intro hσ
  obtain ⟨i, hi⟩ := h.sameCycle d f hpos.symm
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hσ] at hi
  exact hf hi.symm

end IsDrawing

/-- The point close to the tail of the dart `d` and slightly to the right of `d`. -/
def rightPt (α : Equiv.Perm X) (pos : X → ℝ × ℝ) (d : X) (ε : ℝ) : ℝ × ℝ :=
  pos d + ε • sideR (pos (α d) - pos d) ε

/-- The point close to the tail of the dart `d` and slightly to the left of `d`. -/
def leftPt (α : Equiv.Perm X) (pos : X → ℝ × ℝ) (d : X) (ε : ℝ) : ℝ × ℝ :=
  pos d + ε • sideL (pos (α d) - pos d) ε

theorem tendsto_smul_sideR (u : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => ε • sideR u ε) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun ε : ℝ => ε • sideR u ε := by
    unfold sideR
    fun_prop
  exact (hc.tendsto' 0 0 (zero_smul ℝ _)).mono_left nhdsWithin_le_nhds

theorem tendsto_smul_sideL (u : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => ε • sideL u ε) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun ε : ℝ => ε • sideL u ε := by
    unfold sideL
    fun_prop
  exact (hc.tendsto' 0 0 (zero_smul ℝ _)).mono_left nhdsWithin_le_nhds

namespace IsDrawing

/-- No edge is vertical, if different vertices have different abscissas. -/
theorem dir_fst_ne_zero (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) (d : X) :
    (pos (α d) - pos d).1 ≠ 0 := by
  rw [Prod.fst_sub, sub_ne_zero]
  exact hG _ _ (h.pos_alpha d)

variable [Fintype X]

open Classical in
/-- The weights of the darts leaving a vertex add up to zero, if the weights of the darts with
tail in any given set do. -/
theorem sum_ite_pos_eq_zero {z : X → ℤ}
    (hflow : ∀ s : Set (ℝ × ℝ), ∑ d, (if pos d ∈ s then z d else 0) = 0) (v : ℝ × ℝ) :
    ∑ f, (if pos f = v then z f else 0) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) (hflow {v})
  by_cases hf : pos f = v
  · rw [if_pos hf, if_pos (Set.mem_singleton_iff.2 hf)]
  · rw [if_neg hf, if_neg fun h' => hf (Set.mem_singleton_iff.1 h')]

/-- The small multiples of the sides of a direction are small displacements with respect to every
vertex, if different vertices have different abscissas. -/
theorem eventually_isNear_side (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) (d : X) (u : ℝ × ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsNear α pos (pos d) (ε • sideR u ε) ∧ IsNear α pos (pos d) (ε • sideL u ε) := by
  have hN : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), IsNear α pos (pos d) w :=
    eventually_isNear h.pos_alpha (fun e he => hG e d he) fun e h1 h2 => h.not_mem_segment h1 h2
  exact ((tendsto_smul_sideR u).eventually hN).and ((tendsto_smul_sideL u).eventually hN)

open Classical in
/-- **Across a dart the crossing count jumps by the weight of the dart.** -/
theorem eventually_rayCount_right_sub_left (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) {z : X → ℤ} (hz : ∀ d, z (α d) = -z d)
    (hflow : ∀ s : Set (ℝ × ℝ), ∑ d, (if pos d ∈ s then z d else 0) = 0) (d : X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rayCount α pos z (rightPt α pos d ε) - rayCount α pos z (leftPt α pos d ε) = z d := by
  have hu : pos (α d) - pos d ≠ 0 := h.dir_ne_zero d
  have hgen : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f,
      cross (pos (α f) - pos f) (sideL (pos (α d) - pos d) ε) ≠ 0 ∧
        cross (pos (α f) - pos f) (sideR (pos (α d) - pos d) ε) ≠ 0 :=
    eventually_all.2 fun f => eventually_cross_side_ne_zero (h.dir_ne_zero f) hu
  have hsec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f, f ≠ d → pos f = pos d →
      ¬ Ccw3 (sideR (pos (α d) - pos d) ε) (pos (α f) - pos f) (sideL (pos (α d) - pos d) ε) := by
    rw [eventually_all]
    intro f
    by_cases hf : f ≠ d ∧ pos f = pos d
    · filter_upwards [eventually_not_ccw3_sideR_sideL hu (h.dir_ne_zero f)
        (h.not_parallel hf.1 hf.2)] with ε hε _ _ using hε
    · exact Eventually.of_forall fun ε h1 h2 => absurd ⟨h1, h2⟩ hf
  filter_upwards [h.eventually_isNear_side hG d (pos (α d) - pos d),
    eventually_side_fst_ne_zero (h.dir_fst_ne_zero hG d), hgen, hsec, self_mem_nhdsWithin]
    with ε hN hS hgen hsec hε
  have hε' : 0 < ε := hε
  have hflow0 := sum_ite_pos_eq_zero hflow (pos d)
  have hX : cross (sideR (pos (α d) - pos d) ε) (sideL (pos (α d) - pos d) ε) ≠ 0 := by
    rw [cross_comm, cross_sideL_sideR_self, neg_neg]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hε'.ne') (dot_self_pos hu).ne'
  rw [rightPt, leftPt, rayCount_add_smul_sub h.alpha_alpha hz h.pos_alpha hε' hflow0 hN.1 hN.2
    hS.2 hS.1 hX (fun f _ => (hgen f).2) (fun f _ => (hgen f).1), Finset.sum_eq_single d]
  · rw [if_pos ⟨rfl, ccw3_sideR_self_sideL hu hε'⟩]
  · intro f _ hf
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hsec f hf h1 h2
  · intro hd
    exact absurd (Finset.mem_univ d) hd

open Classical in
/-- **The crossing count on the left of a dart is the count on the right of the next dart around
the vertex.** -/
theorem eventually_rayCount_left_eq_right (h : IsDrawing σ α pos)
    (hG : ∀ d e, pos d ≠ pos e → (pos d).1 ≠ (pos e).1) {z : X → ℤ} (hz : ∀ d, z (α d) = -z d)
    (hflow : ∀ s : Set (ℝ × ℝ), ∑ d, (if pos d ∈ s then z d else 0) = 0) (d : X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rayCount α pos z (leftPt α pos d ε) = rayCount α pos z (rightPt α pos (σ d) ε) := by
  have hσ : pos (σ d) = pos d := h.pos_sigma d
  have hu : pos (α d) - pos d ≠ 0 := h.dir_ne_zero d
  have hu' : pos (α (σ d)) - pos (σ d) ≠ 0 := h.dir_ne_zero (σ d)
  have hgen : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f,
      cross (pos (α f) - pos f) (sideL (pos (α d) - pos d) ε) ≠ 0 ∧
        cross (pos (α f) - pos f) (sideR (pos (α d) - pos d) ε) ≠ 0 :=
    eventually_all.2 fun f => eventually_cross_side_ne_zero (h.dir_ne_zero f) hu
  have hgen' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f,
      cross (pos (α f) - pos f) (sideL (pos (α (σ d)) - pos (σ d)) ε) ≠ 0 ∧
        cross (pos (α f) - pos f) (sideR (pos (α (σ d)) - pos (σ d)) ε) ≠ 0 :=
    eventually_all.2 fun f => eventually_cross_side_ne_zero (h.dir_ne_zero f) hu'
  have hsec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f, pos f = pos d →
      ¬ Ccw3 (sideL (pos (α d) - pos d) ε) (pos (α f) - pos f)
        (sideR (pos (α (σ d)) - pos (σ d)) ε) := by
    rw [eventually_all]
    intro f
    by_cases hf : pos f = pos d
    swap
    · exact Eventually.of_forall fun ε h1 => absurd h1 hf
    by_cases hfd : f = d
    · subst hfd
      filter_upwards [eventually_not_ccw3_sideL_sideR_left hu hu'] with ε hε _ using hε
    by_cases hfσ : f = σ d
    · subst hfσ
      filter_upwards [eventually_not_ccw3_sideL_sideR_right hu hu'] with ε hε _ using hε
    have h0 := h.ccw d f hf hfd hfσ
    have h1 := h.not_parallel hfd hf
    have h2 := h.not_parallel hfσ (hf.trans hσ.symm)
    have h3 := h.not_parallel (h.sigma_ne hfd hf) hσ
    filter_upwards [eventually_not_ccw3_sideL_sideR hu hu' (h.dir_ne_zero f) h0 h1 h2 h3]
      with ε hε _ using hε
  have hN' := h.eventually_isNear_side hG d (pos (α (σ d)) - pos (σ d))
  filter_upwards [h.eventually_isNear_side hG d (pos (α d) - pos d), hN',
    eventually_side_fst_ne_zero (h.dir_fst_ne_zero hG d),
    eventually_side_fst_ne_zero (h.dir_fst_ne_zero hG (σ d)),
    eventually_cross_sideL_sideR_ne_zero hu hu', hgen, hgen', hsec, self_mem_nhdsWithin]
    with ε hN hN' hS hS' hX hgen hgen' hsec hε
  have hε' : 0 < ε := hε
  have hflow0 := sum_ite_pos_eq_zero hflow (pos d)
  have key := rayCount_add_smul_sub h.alpha_alpha hz h.pos_alpha hε' hflow0 hN.2 hN'.1
    hS.1 hS'.2 hX (fun f _ => (hgen f).1) (fun f _ => (hgen' f).2)
  rw [Finset.sum_eq_zero] at key
  · rw [leftPt, rightPt, hσ]
    rw [hσ] at key
    exact sub_eq_zero.1 key
  · intro f _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hsec f h1 h2

end IsDrawing

end PlaneMap

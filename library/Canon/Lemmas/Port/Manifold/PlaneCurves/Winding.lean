import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.PathConnected

/-!
# Winding of a closed polygon

The winding of a closed polygon at a point off it is the sum of the angles under which its edges
are seen from there, a multiple of `2π`. It is constant along connected sets off the polygon and
vanishes at the points from which a ray reaches infinity without meeting the polygon.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace Port.PlanePolygon

/-- The point at the fraction `s` of the edge `i`. -/
def pt (P : ℤ → ℂ) (i : ℤ) (s : ℝ) : ℂ := P i + (s : ℂ) * (P (i + 1) - P i)

/-- The edge from the vertex `i` to the next one. -/
def edge (P : ℤ → ℂ) (i : ℤ) : Set ℂ := pt P i '' Icc 0 1

/-- The union of the first `n` edges. -/
def boundary (n : ℕ) (P : ℤ → ℂ) : Set ℂ := ⋃ i ∈ Finset.Ico (0 : ℤ) n, edge P i

/-- An edge is the segment between its ends. -/
lemma edge_eq_segment (P : ℤ → ℂ) (i : ℤ) : edge P i = segment ℝ (P i) (P (i + 1)) := by
  rw [segment_eq_image']
  refine image_congr fun s _ => ?_
  simp [pt, Complex.real_smul]

/-- Membership of the boundary in terms of its edges. -/
lemma mem_boundary {n : ℕ} {P : ℤ → ℂ} {q : ℂ} :
    q ∈ boundary n P ↔ ∃ i, (0 ≤ i ∧ i < (n : ℤ)) ∧ q ∈ edge P i := by
  simp [boundary]

/-- A point at a parameter in the unit interval lies on the edge. -/
lemma pt_mem_edge (P : ℤ → ℂ) (i : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : pt P i s ∈ edge P i :=
  mem_image_of_mem _ hs

/-- An edge contains its first end. -/
lemma left_mem_edge (P : ℤ → ℂ) (i : ℤ) : P i ∈ edge P i :=
  ⟨0, by simp, by simp [pt]⟩

/-- An edge contains its last end. -/
lemma right_mem_edge (P : ℤ → ℂ) (i : ℤ) : P (i + 1) ∈ edge P i :=
  ⟨1, by simp, by simp [pt]⟩

/-- An edge is compact. -/
lemma isCompact_edge (P : ℤ → ℂ) (i : ℤ) : IsCompact (edge P i) :=
  isCompact_Icc.image (by unfold pt; fun_prop)

/-- The boundary of a polygon is closed. -/
lemma isClosed_boundary (n : ℕ) (P : ℤ → ℂ) : IsClosed (boundary n P) :=
  (Finset.finite_toSet _).isClosed_biUnion fun i _ => (isCompact_edge P i).isClosed

/-- The angle under which the segment from `a` to `b` is seen from `q`. -/
def angle (a b q : ℂ) : ℝ := arg ((b - q) / (a - q))

/-- Seen from off a segment the ratio of the directions to its ends avoids the negative axis. -/
lemma div_mem_slitPlane {a b q : ℂ} (h : q ∉ segment ℝ a b) :
    (b - q) / (a - q) ∈ slitPlane := by
  have ha : a - q ≠ 0 := sub_ne_zero.2 fun e => h (e ▸ left_mem_segment ℝ a b)
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set c := (b - q) / (a - q) with hcdef
  have hcr : c = (c.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hb : b - q = (c.re : ℂ) * (a - q) := by rw [← hcr, hcdef, div_mul_cancel₀ _ ha]
  refine h ?_
  rw [segment_eq_image']
  have hpos : (0 : ℝ) < 1 - c.re := by linarith
  refine ⟨1 / (1 - c.re), ⟨by positivity, by rw [div_le_one hpos]; linarith⟩, ?_⟩
  simp only [Complex.real_smul]
  have h1 : b - a = ((c.re : ℂ) - 1) * (a - q) := by linear_combination hb
  rw [h1]
  push_cast
  have h2 : (1 : ℂ) - (c.re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
  ring

/-- The angle of a segment is continuous off it. -/
lemma continuousAt_angle {a b q : ℂ} (h : q ∉ segment ℝ a b) :
    ContinuousAt (angle a b) q := by
  have ha : a - q ≠ 0 := sub_ne_zero.2 fun e => h (e ▸ left_mem_segment ℝ a b)
  refine ContinuousAt.comp (f := fun q => (b - q) / (a - q))
    (continuousAt_arg (div_mem_slitPlane h)) ?_
  exact ((continuous_const.sub continuous_id).continuousAt).div
    ((continuous_const.sub continuous_id).continuousAt) ha

/-- Seen from a point off a segment, the angle changes sign with the direction. -/
lemma angle_swap {a b q : ℂ} (h : q ∉ segment ℝ a b) : angle b a q = -angle a b q := by
  rw [angle, angle, ← inv_div (b - q) (a - q), arg_inv,
    if_neg (slitPlane_arg_ne_pi (div_mem_slitPlane h))]

/-- The winding of the closed polygon with the vertices `P 0, …, P (n - 1)`, times `2π`. -/
def winding (n : ℕ) (P : ℤ → ℂ) (q : ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, angle (P i) (P ((i : ℤ) + 1)) q

/-- A point off the boundary is off each edge. -/
lemma notMem_segment_of_notMem {n : ℕ} {P : ℤ → ℂ} {q : ℂ} (h : q ∉ boundary n P) {i : ℕ}
    (hi : i < n) : q ∉ segment ℝ (P i) (P ((i : ℤ) + 1)) := fun hs =>
  h (mem_boundary.2 ⟨i, ⟨by positivity, by exact_mod_cast hi⟩, by rwa [edge_eq_segment]⟩)

/-- The winding is continuous off the boundary. -/
lemma continuousOn_winding (n : ℕ) (P : ℤ → ℂ) :
    ContinuousOn (winding n P) (boundary n P)ᶜ :=
  continuousOn_finsetSum _ fun _ hi => fun _ hq =>
    (continuousAt_angle (notMem_segment_of_notMem hq
      (Finset.mem_range.1 hi))).continuousWithinAt

/-- The winding at a point off a closed polygon is a multiple of `2π`. -/
lemma exists_int_winding {n : ℕ} {P : ℤ → ℂ} (hP : P n = P 0) {q : ℂ} (h : q ∉ boundary n P) :
    ∃ k : ℤ, winding n P q = k * (2 * π) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact ⟨0, by simp [winding, hn]⟩
  have hne : ∀ i, i ≤ n → P i - q ≠ 0 := fun i hi e => by
    rcases hi.lt_or_eq with h' | h'
    · exact notMem_segment_of_notMem h h'
        (sub_eq_zero.1 e ▸ left_mem_segment ℝ _ _)
    · subst h'
      exact notMem_segment_of_notMem h hn
        ((sub_eq_zero.1 (hP ▸ e)) ▸ left_mem_segment ℝ _ _)
  have hprod : ∀ m, m ≤ n → ∏ i ∈ Finset.range m,
      ((P ((i : ℤ) + 1) - q) / (P i - q)) = (P m - q) / (P 0 - q) := by
    intro m
    induction m with
    | zero => intro _; simp [div_self (by simpa using hne 0 (Nat.zero_le _))]
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ih (by omega)]
      have := hne m (by omega)
      push_cast
      field_simp
  have h1 := hprod n le_rfl
  rw [hP, div_self (by simpa using hne 0 (Nat.zero_le _))] at h1
  have hexp : exp ((winding n P q : ℂ) * I) = 1 := by
    rw [winding, ofReal_sum, Finset.sum_mul, exp_sum]
    have : ∀ i ∈ Finset.range n, exp ((angle (P i) (P ((i : ℤ) + 1)) q : ℂ) * I) =
        (P ((i : ℤ) + 1) - q) / (P i - q) /
          (‖(P ((i : ℤ) + 1) - q) / (P i - q)‖ : ℂ) := by
      intro i hi
      have hz : (P ((i : ℤ) + 1) - q) / (P i - q) ≠ 0 :=
        slitPlane_ne_zero (div_mem_slitPlane (notMem_segment_of_notMem h (Finset.mem_range.1 hi)))
      rw [angle, eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm]
      exact norm_mul_exp_arg_mul_I _
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, ← ofReal_prod, ← norm_prod, h1]
    simp
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hexp
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simpa using this

/-- The winding is the same at all points of a connected set off the polygon. -/
lemma winding_eq_of_isPreconnected {n : ℕ} {P : ℤ → ℂ} (hP : P n = P 0) {S : Set ℂ}
    (hS : IsPreconnected S) (hd : Disjoint S (boundary n P)) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    winding n P x = winding n P y := by
  obtain ⟨k, hk⟩ := exists_int_winding hP (disjoint_left.1 hd hx)
  obtain ⟨l, hl⟩ := exists_int_winding hP (disjoint_left.1 hd hy)
  by_contra hne
  have hcont : ContinuousOn (winding n P) S :=
    (continuousOn_winding n P).mono fun z hz => disjoint_left.1 hd hz
  have key : ∀ {a b : ℂ} {k l : ℤ}, a ∈ S → b ∈ S → winding n P a = k * (2 * π) →
      winding n P b = l * (2 * π) → k < l → False := fun {a b k l} ha hb hk hl hkl => by
    have hπ := Real.pi_pos
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    obtain ⟨z, hz, hzv⟩ := hS.intermediate_value ha hb hcont
      (show (k : ℝ) * (2 * π) + π ∈ Icc _ _ from ⟨by rw [hk]; linarith,
        by rw [hl]; nlinarith⟩)
    obtain ⟨m, hm⟩ := exists_int_winding hP (disjoint_left.1 hd hz)
    rw [hzv] at hm
    have h1 : (2 * (m : ℝ) - 2 * k - 1) * π = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have : (2 * m - 2 * k - 1 : ℤ) = 0 := by exact_mod_cast h2
      omega
    · exact hπ.ne' h2
  rcases lt_trichotomy k l with h | h | h
  · exact key hx hy hk hl h
  · exact hne (by rw [hk, hl, h])
  · exact key hy hx hl hk h

/-- The winding vanishes where a ray misses the polygon. -/
lemma winding_eq_zero_of_ray {n : ℕ} {P : ℤ → ℂ} (hP : P n = P 0) {q e : ℂ} (he : e ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → q + t * e ∉ boundary n P) : winding n P q = 0 := by
  have hconst : ∀ t : ℝ, 0 ≤ t → winding n P (q + t * e) = winding n P q := fun t ht => by
    refine winding_eq_of_isPreconnected hP (S := (fun t : ℝ => q + t * e) '' Ici 0)
      (isPreconnected_Ici.image _ (by fun_prop)) ?_ ⟨t, ht, rfl⟩ ⟨0, self_mem_Ici, by simp⟩
    exact disjoint_left.2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)
  have hlim : Tendsto (fun t : ℝ => winding n P (q + t * e)) atTop (𝓝 0) := by
    have hterm : ∀ a b : ℂ, Tendsto (fun t : ℝ => angle a b (q + t * e)) atTop (𝓝 0) := by
      intro a b
      have h0 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      have hr : Tendsto (fun t : ℝ => (((t⁻¹ : ℝ) : ℂ) * (b - q) - e) /
          (((t⁻¹ : ℝ) : ℂ) * (a - q) - e)) atTop (𝓝 1) := by
        have := ((h0.mul_const (b - q)).sub_const e).div ((h0.mul_const (a - q)).sub_const e)
          (by simpa using he)
        simpa [div_self he, neg_div_neg_eq] using! this
      have hc : ContinuousAt arg 1 := continuousAt_arg one_mem_slitPlane
      have := hc.tendsto.comp hr
      rw [arg_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      show arg _ = arg _
      congr 1
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [← mul_div_mul_left (b - (q + t * e)) (a - (q + t * e))
        (inv_ne_zero ht')]
      push_cast
      congr 1 <;> field_simp <;> ring
    unfold winding
    simpa using tendsto_finsetSum (Finset.range n) fun i _ =>
      hterm (P i) (P ((i : ℤ) + 1))
  exact (tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hconst t ht).symm))).symm

end Port.PlanePolygon

end

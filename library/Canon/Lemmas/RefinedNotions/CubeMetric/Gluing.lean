/-
Gluing CAT(0) sets along a convex set.
-/
import Canon.Lemmas.Geometry.CATZero.Segments

/-!
# Gluing CAT(0) sets

Two CAT(0) sets whose intersection is convex and meets a shortest path between any point of the one
and any point of the other have a CAT(0) union.  This is the gluing theorem of Reshetnyak for
subsets of a metric space.  Its proof adds up inequalities for the squares of the distances; angles
do not occur.

## Main results

* `RefinedNotions.CubeMetric.IsCATZeroRegion.union`
-/

open Set Metric

namespace RefinedNotions.CubeMetric

variable {X : Type*} [MetricSpace X] {s t : Set X}

/-- The point `q` divides a segment from `y` to `z` in the ratio `r : 1 - r`. -/
def Divides (r : ℝ) (q y z : X) : Prop :=
  dist y q = r * dist y z ∧ dist q z = (1 - r) * dist y z

/-- The set is convex: it contains, for any two of its points and any ratio, a point that divides a
segment between them in this ratio. -/
def HasDivisions (s : Set X) : Prop :=
  ∀ y ∈ s, ∀ z ∈ s, ∀ r ∈ Icc (0 : ℝ) 1, ∃ q ∈ s, Divides r q y z

/-- The set is compact and CAT(0). -/
structure IsCATZeroRegion (s : Set X) : Prop where
  isCompact : IsCompact s
  isCATZeroSet : IsCATZeroSet s

/-- Any two points of the region are joined by a geodesic in it. -/
theorem IsCATZeroRegion.exists_geodesic (hs : IsCATZeroRegion s) {y z : X} (hy : y ∈ s)
    (hz : z ∈ s) : ∃ γ : ℝ → X, γ 0 = y ∧ γ 1 = z ∧ (∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ s) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist (γ a) (γ b) = dist y z * |a - b| := by
  have : CompleteSpace s := hs.isCompact.isComplete.completeSpace_coe
  obtain ⟨γ, h₀, h₁, -, hγ⟩ := exists_segment (X := s) isClosed_univ (fun y _ z _ => by
    obtain ⟨m, hm, h⟩ := hs.isCATZeroSet.exists_midpoint y y.2 z z.2
    exact ⟨⟨m, hm⟩, mem_univ _, h⟩) (mem_univ ⟨y, hy⟩) (mem_univ ⟨z, hz⟩)
  exact ⟨fun r => γ r, congrArg Subtype.val h₀, congrArg Subtype.val h₁, fun r _ => (γ r).2, hγ⟩

/-- Segments in the region are divided in every ratio. -/
theorem IsCATZeroRegion.hasDivisions (hs : IsCATZeroRegion s) : HasDivisions s := by
  intro y hy z hz r hr
  obtain ⟨γ, rfl, rfl, hγs, hγ⟩ := hs.exists_geodesic hy hz
  refine ⟨γ r, hγs r hr, ?_, ?_⟩
  · rw [hγ 0 (by simp) r hr, zero_sub, abs_neg, abs_of_nonneg hr.1, mul_comm]
  · rw [hγ r hr 1 (by simp), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2), mul_comm]

/-- The CAT(0) inequality for a point that divides a segment. -/
theorem IsCATZeroRegion.sq_dist_le (hs : IsCATZeroRegion s) {x y z q : X} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hq : q ∈ s)
    (hd : Divides r q y z) :
    dist x q ^ 2 ≤ (1 - r) * dist x y ^ 2 + r * dist x z ^ 2 - r * (1 - r) * dist y z ^ 2 := by
  obtain ⟨γ, rfl, rfl, hγs, hγ⟩ := hs.exists_geodesic hy hz
  have h := fun x (hx : x ∈ s) => hs.isCATZeroSet.sq_dist_geodesic_le hx dist_nonneg hγs hγ hr
  have h0 := h q hq
  rw [dist_comm q (γ 0), hd.1, hd.2] at h0
  rw [dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (h0.trans_eq (by ring)) (sq_nonneg (dist q (γ r)))))]
  exact h x hx

/-- A segment is divided in each ratio by one point only. -/
theorem IsCATZeroRegion.eq_of_divides (hs : IsCATZeroRegion s) {y z q q' : X} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hy : y ∈ s) (hz : z ∈ s) (hq : q ∈ s) (hq' : q' ∈ s)
    (h : Divides r q y z) (h' : Divides r q' y z) : q = q' := by
  have h1 := hs.sq_dist_le hr hq hy hz hq' h'
  rw [dist_comm q y, h.1, h.2] at h1
  have h2 : dist q q' ^ 2 ≤ 0 := h1.trans_eq (by ring)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))

/-- **The inequality of a quadrilateral**: the squares of the diagonals are bounded by those of
the sides, with the weights with which two crossing diagonals divide each other. -/
theorem IsCATZeroRegion.sq_dist_add_le (hs : IsCATZeroRegion s) {a b c d : X} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) {α α' β β' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (h : α + α' = β + β') :
    α * α' * dist a c ^ 2 + β * β' * dist b d ^ 2 ≤
      β' * (α' * dist a b ^ 2 + α * dist b c ^ 2) + β * (α' * dist a d ^ 2 + α * dist c d ^ 2) := by
  rcases eq_or_lt_of_le (add_nonneg hα hα') with h0 | h0
  · obtain rfl : α = 0 := by linarith
    obtain rfl : α' = 0 := by linarith
    obtain rfl : β = 0 := by linarith
    obtain rfl : β' = 0 := by linarith
    simp
  obtain ⟨T, hT⟩ : ∃ T, T = α + α' := ⟨_, rfl⟩
  rw [← hT] at h0 h
  obtain ⟨k, hk⟩ : ∃ k, T * k = α := ⟨α / T, mul_div_cancel₀ _ h0.ne'⟩
  have hr : k ∈ Icc (0 : ℝ) 1 := by
    constructor <;> refine le_of_mul_le_mul_left ?_ h0 <;> linarith
  obtain ⟨z, hz, hzd⟩ := hs.hasDivisions a ha c hc k hr
  have key : ∀ w ∈ s, T ^ 2 * dist w z ^ 2 ≤
      T * (α' * dist w a ^ 2 + α * dist w c ^ 2) - α * α' * dist a c ^ 2 := fun w hw => by
    have h1 := mul_le_mul_of_nonneg_left (hs.sq_dist_le hr hw ha hc hz hzd)
      (sq_nonneg T)
    refine h1.trans_eq ?_
    obtain rfl : α' = T - α := by linarith
    linear_combination (-T * dist w a ^ 2 + T * dist w c ^ 2 +
      dist a c ^ 2 * (T * k + α - T)) * hk
  have h1 := mul_le_mul_of_nonneg_left (key b hb) hβ'
  have h2 := mul_le_mul_of_nonneg_left (key d hd) hβ
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right b d z) 2)
    (mul_nonneg h0.le (mul_nonneg hβ hβ'))
  have h4 : T * (β * β' * (dist b z + dist d z) ^ 2) ≤
      β' * (T ^ 2 * dist b z ^ 2) + β * (T ^ 2 * dist d z ^ 2) := by
    have := mul_nonneg h0.le (sq_nonneg (β' * dist b z - β * dist d z))
    subst h
    linarith
  rw [dist_comm b a] at h1
  rw [dist_comm d a, dist_comm d c] at h2
  refine le_of_mul_le_mul_left ?_ h0
  subst h
  linarith

/-- A point on a shortest path divides a segment in some ratio. -/
theorem exists_divides {y z q : X} (h : dist y q + dist q z = dist y z) :
    ∃ r ∈ Icc (0 : ℝ) 1, Divides r q y z := by
  have h1 := dist_nonneg (x := y) (y := q)
  have h2 := dist_nonneg (x := q) (y := z)
  rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := z)) with h0 | h0
  · exact ⟨0, left_mem_Icc.2 zero_le_one, by linarith, by linarith⟩
  · refine ⟨dist y q / dist y z, ⟨by positivity, (div_le_one h0).2 (by linarith)⟩,
      (div_mul_cancel₀ _ h0.ne').symm, ?_⟩
    rw [sub_mul, div_mul_cancel₀ _ h0.ne']
    linarith

/-- The CAT(0) inequality, multiplied by the length of the segment. -/
theorem Divides.mul_sq_dist_le {x y z q : X} {r : ℝ} (hd : Divides r q y z)
    (h : dist x q ^ 2 ≤ (1 - r) * dist x y ^ 2 + r * dist x z ^ 2 - r * (1 - r) * dist y z ^ 2) :
    dist y z * dist x q ^ 2 ≤ dist q z * dist x y ^ 2 + dist y q * dist x z ^ 2 -
      dist y q * dist q z * dist y z := by
  rw [hd.1, hd.2]
  linarith [mul_le_mul_of_nonneg_left h (dist_nonneg (x := y) (y := z))]

/-- The CAT(0) inequality follows when it holds after multiplication by the length. -/
theorem Divides.sq_dist_le {x y z q : X} {r : ℝ} (hd : Divides r q y z)
    (h : dist y z * dist x q ^ 2 ≤ dist q z * dist x y ^ 2 + dist y q * dist x z ^ 2 -
      dist y q * dist q z * dist y z) :
    dist x q ^ 2 ≤ (1 - r) * dist x y ^ 2 + r * dist x z ^ 2 - r * (1 - r) * dist y z ^ 2 := by
  rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := z)) with h0 | h0
  · obtain rfl := dist_eq_zero.1 h0.symm
    rw [dist_eq_zero.1 (hd.1.trans (by rw [dist_self, mul_zero]))]
    simp
    linarith
  · rw [hd.1, hd.2] at h
    refine le_of_mul_le_mul_left ?_ h0
    linarith

/-- If the inequality holds at `b` and, for the rest of the segment, at `q`, it holds at `q`. -/
theorem mul_sq_dist_le_trans {x y z q b : X} (hb : dist y b + dist b z = dist y z)
    (hq : dist b q + dist q z = dist b z)
    (h₁ : dist y z * dist x b ^ 2 ≤ dist b z * dist x y ^ 2 + dist y b * dist x z ^ 2 -
      dist y b * dist b z * dist y z)
    (h₂ : dist b z * dist x q ^ 2 ≤ dist q z * dist x b ^ 2 + dist b q * dist x z ^ 2 -
      dist b q * dist q z * dist b z) :
    dist y z * dist x q ^ 2 ≤ dist q z * dist x y ^ 2 + dist y q * dist x z ^ 2 -
      dist y q * dist q z * dist y z := by
  have hyq : dist y q = dist y b + dist b q := by
    linarith [dist_triangle y b q, dist_triangle y q z]
  rcases eq_or_lt_of_le (dist_nonneg (x := b) (y := z)) with h0 | h0
  · have h3 := dist_nonneg (x := b) (y := q)
    have h4 := dist_nonneg (x := q) (y := z)
    obtain rfl := dist_eq_zero.1 (show dist b q = 0 by linarith)
    exact h₁
  refine le_of_mul_le_mul_left ?_ h0
  have h3 := mul_le_mul_of_nonneg_left h₁ (dist_nonneg (x := q) (y := z))
  have h4 := mul_le_mul_of_nonneg_left h₂ (dist_nonneg (x := y) (y := z))
  rw [hyq]
  rw [← hb, ← hq] at h3 h4 ⊢
  linear_combination h3 + h4

section Union

variable (hs : IsCATZeroRegion s) (ht : IsCATZeroRegion t) (hst : HasDivisions (s ∩ t))
  (h : ∀ x ∈ s, ∀ y ∈ t, ∃ a ∈ s ∩ t, dist x a + dist a y = dist x y) {x y z q : X} {r : ℝ}
  (hr : r ∈ Icc (0 : ℝ) 1)
include ht hst hr

/-- The intersection contains the segments between its points. -/
theorem mem_of_divides (hy : y ∈ s ∩ t) (hz : z ∈ s ∩ t) (hq : q ∈ t) (hd : Divides r q y z) :
    q ∈ s := by
  obtain ⟨q', hq', hd'⟩ := hst y hy z hz r hr
  rw [ht.eq_of_divides hr hy.2 hz.2 hq hq'.2 hd hd']
  exact hq'.1

include hs h

/-- The CAT(0) inequality for a segment of one set and a point of the other. -/
theorem sq_dist_le_of_mem_right (hx : x ∈ s) (hy : y ∈ t) (hz : z ∈ t) (hq : q ∈ t)
    (hd : Divides r q y z) :
    dist x q ^ 2 ≤ (1 - r) * dist x y ^ 2 + r * dist x z ^ 2 - r * (1 - r) * dist y z ^ 2 := by
  by_cases hxt : x ∈ t
  · exact ht.sq_dist_le hr hxt hy hz hq hd
  by_cases hyz : y ∈ s ∧ z ∈ s
  · exact hs.sq_dist_le hr hx hyz.1 hyz.2
      (mem_of_divides ht hst hr ⟨hyz.1, hy⟩ ⟨hyz.2, hz⟩ hq hd) hd
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [dist_eq_zero.1 (hd.1.trans (zero_mul _))]
    simp
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [dist_eq_zero.1 (hd.2.trans (by ring))]
    simp
  obtain ⟨a₀, ha₀, h₀⟩ := h x hx y hy
  obtain ⟨a₁, ha₁, h₁⟩ := h x hx z hz
  have hu₀ : 0 < dist x a₀ := dist_pos.2 fun e => hxt (e ▸ ha₀.2)
  have hu₁ : 0 < dist x a₁ := dist_pos.2 fun e => hxt (e ▸ ha₁.2)
  obtain ⟨B₀, hB₀⟩ : ∃ B, dist a₀ y = B * dist x a₀ := ⟨_, (div_mul_cancel₀ _ hu₀.ne').symm⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B, dist a₁ z = B * dist x a₁ := ⟨_, (div_mul_cancel₀ _ hu₁.ne').symm⟩
  have hB₀' : 0 ≤ B₀ := le_of_mul_le_mul_right (by rw [← hB₀, zero_mul]; exact dist_nonneg) hu₀
  have hB₁' : 0 ≤ B₁ := le_of_mul_le_mul_right (by rw [← hB₁, zero_mul]; exact dist_nonneg) hu₁
  have hr1' : 0 < 1 - r := sub_pos.2 hr1
  obtain ⟨N, hN⟩ : ∃ N, N = (1 - r) * B₀ + r * B₁ := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    refine lt_of_le_of_ne (by positivity) fun e => hyz ?_
    have e₀ : B₀ = 0 := by
      by_contra hne
      have := lt_of_le_of_ne hB₀' (Ne.symm hne)
      exact absurd e (by positivity)
    have e₁ : B₁ = 0 := by
      by_contra hne
      have := lt_of_le_of_ne hB₁' (Ne.symm hne)
      exact absurd e (by positivity)
    rw [e₀, zero_mul, dist_eq_zero] at hB₀
    rw [e₁, zero_mul, dist_eq_zero] at hB₁
    exact ⟨hB₀ ▸ ha₀.1, hB₁ ▸ ha₁.1⟩
  obtain ⟨k, hk⟩ : ∃ k, (1 + N) * k = r * (1 + B₁) :=
    ⟨_, mul_div_cancel₀ _ (by positivity : 1 + N ≠ 0)⟩
  have hk01 : k ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 < 1 + N := by positivity
    constructor <;> refine le_of_mul_le_mul_left ?_ h0
    · rw [hk, mul_zero]
      positivity
    · rw [hk, hN]
      linarith [mul_nonneg hr1'.le hB₀']
  obtain ⟨a, ha, had⟩ := hst _ ha₀ _ ha₁ k hk01
  -- the quadrilateral between the intersection and the segment
  have hquad : (1 + B₀) * dist a₀ z ^ 2 + (1 + B₁) * dist a₁ y ^ 2 ≤
      (1 + B₀) * (1 + B₁) * dist a₀ a₁ ^ 2 + B₀ * B₁ * ((1 + B₀) * dist x a₀ ^ 2 +
        (1 + B₁) * dist x a₁ ^ 2) + dist y z ^ 2 := by
    rcases eq_or_lt_of_le hB₀' with rfl | hB₀'
    · rw [zero_mul, dist_eq_zero] at hB₀
      rw [hB₀, dist_comm a₁ y]
      linarith
    rcases eq_or_lt_of_le hB₁' with rfl | hB₁'
    · rw [zero_mul, dist_eq_zero] at hB₁
      rw [hB₁, dist_comm z y]
      linarith
    have := ht.sq_dist_add_le ha₀.2 ha₁.2 hz hy hB₀'.le (α' := B₁ * (1 + B₀)) (by positivity)
      hB₁'.le (β' := B₀ * (1 + B₁)) (by positivity) (by ring)
    rw [hB₀, hB₁, dist_comm z y] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos hB₀' hB₁')
    linarith
  have h1 := hs.sq_dist_le hk01 hx ha₀.1 ha₁.1 ha.1 had
  have h2 := ht.sq_dist_le hr ha.2 hy hz hq hd
  have hy' := ht.sq_dist_le hk01 hy ha₀.2 ha₁.2 ha.2 had
  have hz' := ht.sq_dist_le hk01 hz ha₀.2 ha₁.2 ha.2 had
  rw [dist_comm y a₀, dist_comm y a₁, dist_comm y a, hB₀] at hy'
  rw [dist_comm z a₀, dist_comm z a₁, dist_comm z a, hB₁] at hz'
  have h4 : N * dist x q ^ 2 ≤ (1 + N) * (N * dist x a ^ 2 + dist a q ^ 2) := by
    have := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (dist_triangle x a q) 2) hN0.le
    linarith [sq_nonneg (N * dist x a - dist a q)]
  rw [← h₀, ← h₁, hB₀, hB₁]
  refine le_of_mul_le_mul_left ?_ hN0
  have hM : 0 ≤ 1 + N := by positivity
  have g1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hM hN0.le)
  have g2 := mul_le_mul_of_nonneg_left h2 hM
  have g3 := mul_le_mul_of_nonneg_left hy' (mul_nonneg hM hr1'.le)
  have g4 := mul_le_mul_of_nonneg_left hz' (mul_nonneg hM hr0.le)
  have g5 := mul_le_mul_of_nonneg_left hquad (mul_nonneg hr0.le hr1'.le)
  subst hN
  linear_combination h4 + g1 + g2 + g3 + g4 + g5 + ((1 - r) * dist a₁ y ^ 2 - r * dist a₀ z ^ 2 -
    ((1 - r) * (1 + B₀) - r * (1 + B₁) - ((1 + ((1 - r) * B₀ + r * B₁)) * k - r * (1 + B₁))) *
      dist a₀ a₁ ^ 2 - ((1 - r) * B₀ + r * B₁ + (1 - r) * B₀ ^ 2) * dist x a₀ ^ 2 +
      ((1 - r) * B₀ + r * B₁ + r * B₁ ^ 2) * dist x a₁ ^ 2) * hk

omit hr in
/-- The CAT(0) inequality at a point of the intersection for a segment that crosses there. -/
theorem mul_sq_dist_le (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ t) (hq : q ∈ s ∩ t)
    (hd : dist y q + dist q z = dist y z) :
    dist y z * dist x q ^ 2 ≤ dist q z * dist x y ^ 2 + dist y q * dist x z ^ 2 -
      dist y q * dist q z * dist y z := by
  rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := q)) with hU | hU
  · rw [dist_eq_zero.1 hU.symm]
    simp
  rcases eq_or_lt_of_le (dist_nonneg (x := q) (y := z)) with hV | hV
  · rw [dist_eq_zero.1 hV.symm]
    simp
  obtain ⟨c, hc, hxz⟩ := h x hx z hz
  -- the first variation of the length towards `c`
  have key : ∀ e ∈ Ioc (0 : ℝ) 1, 0 ≤ dist q z * dist y c ^ 2 + dist y q * dist c z ^ 2 -
      dist y q * dist q z * dist y z - dist y z * dist q c ^ 2 + e * (dist y z * dist q c ^ 2) := by
    intro e he
    obtain ⟨b, hb, hbd⟩ := hst q hq c hc e ⟨he.1.le, he.2⟩
    have h1 := mul_le_mul_of_nonneg_left
      (hs.sq_dist_le ⟨he.1.le, he.2⟩ hy hq.1 hc.1 hb.1 hbd) hV.le
    have h2 := mul_le_mul_of_nonneg_left
      (ht.sq_dist_le ⟨he.1.le, he.2⟩ hz hq.2 hc.2 hb.2 hbd) hU.le
    rw [dist_comm z q, dist_comm z c, dist_comm z b] at h2
    have h3 := mul_le_mul_of_nonneg_left (dist_triangle y b z) (mul_nonneg hU.le hV.le)
    have h4 := mul_nonneg hV.le (sq_nonneg (dist y q - dist y b))
    have h5 := mul_nonneg hU.le (sq_nonneg (dist q z - dist b z))
    refine le_of_mul_le_mul_left ?_ he.1
    rw [← hd] at h3 ⊢
    linarith
  have hvar : 0 ≤ dist q z * dist y c ^ 2 + dist y q * dist c z ^ 2 -
      dist y q * dist q z * dist y z - dist y z * dist q c ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hB : 0 ≤ dist y z * dist q c ^ 2 := by positivity
    have he : 0 < min 1 (ε / (dist y z * dist q c ^ 2 + 1)) := by positivity
    refine (key _ ⟨he, min_le_left _ _⟩).trans (add_le_add_right ?_ _)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hB).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := c)) with hR | hR
  · obtain rfl := dist_eq_zero.1 hR.symm
    rw [dist_comm x q, dist_comm x y]
    linarith
  rcases eq_or_lt_of_le (dist_nonneg (x := c) (y := z)) with hW | hW
  · obtain rfl := dist_eq_zero.1 hW.symm
    have hL : 0 < dist y c := by rw [← hd]; positivity
    have h1 := mul_le_mul_of_nonneg_left (hs.sq_dist_le (r := dist y q / dist y c)
      ⟨by positivity, (div_le_one hL).2 (by linarith)⟩ hx hy hc.1 hq.1
      ⟨(div_mul_cancel₀ _ hL.ne').symm, by rw [← hd]; field_simp; ring⟩) hL.le
    refine h1.trans_eq ?_
    rw [← hd] at hL ⊢
    field_simp
    ring
  have h1 := hs.sq_dist_add_le hy hq.1 hc.1 hx (α := dist y q * dist x z)
    (α' := dist q z * dist x c) (β := dist c z * dist y q) (β' := dist x c * dist y z)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [← hxz, ← hd]; ring)
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hU.le hR.le) (dist_nonneg (x := x) (y := z))) hvar
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos hU hR) hW)
  rw [dist_comm q x, dist_comm y x, dist_comm c x] at h1
  rw [← hxz] at h1 h2 ⊢
  linear_combination h1 + h2

omit hs hr in
/-- The intersection contains the points of the one set on segments of the other. -/
theorem mem_of_dist_add_eq (hy : y ∈ s) (hz : z ∈ s) (hq : q ∈ t)
    (hd : dist y q + dist q z = dist y z) : q ∈ s := by
  obtain ⟨a, ha, hya⟩ := h y hy q hq
  obtain ⟨b, hb, hzb⟩ := h z hz q hq
  obtain ⟨r, hr, hab⟩ := exists_divides (show dist a q + dist q b = dist a b by
    have h1 := dist_triangle4 y a b z
    rw [dist_comm z b, dist_comm z q, dist_comm b q] at hzb
    linarith [dist_triangle a q b])
  exact mem_of_divides ht hst hr ha hb hq hab

/-- The CAT(0) inequality in the union for a point of the first set. -/
theorem sq_dist_le_of_mem_left (hx : x ∈ s) (hy : y ∈ s ∪ t) (hz : z ∈ s ∪ t) (hq : q ∈ s ∪ t)
    (hd : Divides r q y z) :
    dist x q ^ 2 ≤ (1 - r) * dist x y ^ 2 + r * dist x z ^ 2 - r * (1 - r) * dist y z ^ 2 := by
  have h' : ∀ x ∈ t, ∀ y ∈ s, ∃ a ∈ t ∩ s, dist x a + dist a y = dist x y := fun x hx y hy => by
    obtain ⟨a, ha, e⟩ := h y hy x hx
    exact ⟨a, ha.symm, by rw [dist_comm x a, dist_comm a y, dist_comm x y, add_comm, e]⟩
  have hst' : HasDivisions (t ∩ s) := inter_comm s t ▸ hst
  -- a segment that crosses from the first set to the second
  have cross : ∀ y ∈ s, ∀ z ∈ t, dist y q + dist q z = dist y z →
      dist y z * dist x q ^ 2 ≤ dist q z * dist x y ^ 2 + dist y q * dist x z ^ 2 -
        dist y q * dist q z * dist y z := fun y hy z hz hd => by
    rcases hq with hq | hq
    · obtain ⟨b, hb, hqb⟩ := h q hq z hz
      have hby : dist b q + dist q y = dist b y := by
        rw [dist_comm b q, dist_comm q y, dist_comm b y]
        linarith [dist_triangle y b z, dist_triangle y q b]
      have hzy : dist z b + dist b y = dist z y := by
        rw [dist_comm z b, dist_comm z y, ← hby, dist_comm b q, dist_comm q y]
        linarith
      obtain ⟨r', hr', hd'⟩ := exists_divides hby
      have h1 := mul_sq_dist_le hs ht hst h hx hy hz hb (by
        rw [dist_comm y b, dist_comm b z, dist_comm y z, ← hzy, add_comm])
      have h2 := mul_sq_dist_le_trans (x := x) hzy hby
        (by rw [dist_comm z y, dist_comm z b, dist_comm b y]; linarith)
        (hd'.mul_sq_dist_le (hs.sq_dist_le hr' hx hb.1 hy hq hd'))
      rw [dist_comm z y, dist_comm q y, dist_comm z q] at h2
      linarith
    · obtain ⟨b, hb, hyb⟩ := h y hy q hq
      have hbz : dist b q + dist q z = dist b z := by
        linarith [dist_triangle y b z, dist_triangle b q z]
      have hyz : dist y b + dist b z = dist y z := by linarith
      obtain ⟨r', hr', hd'⟩ := exists_divides hbz
      exact mul_sq_dist_le_trans hyz hbz (mul_sq_dist_le hs ht hst h hx hy hz hb hyz)
        (hd'.mul_sq_dist_le (sq_dist_le_of_mem_right hs ht hst h hr' hx hb.2 hz hq hd'))
  have hyz : dist y q + dist q z = dist y z := by rw [hd.1, hd.2]; ring
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hs.sq_dist_le hr hx hy hz (hq.elim id fun hq => mem_of_dist_add_eq ht hst h hy hz hq hyz)
      hd
  · exact hd.sq_dist_le (cross y hy z hz hyz)
  · refine hd.sq_dist_le ?_
    have := cross z hz y hy (by rw [dist_comm z q, dist_comm q y, dist_comm z y, ← hyz, add_comm])
    rw [dist_comm z y, dist_comm q y, dist_comm z q] at this
    linarith
  · exact sq_dist_le_of_mem_right hs ht hst h hr hx hy hz
      (hq.elim (fun hq => mem_of_dist_add_eq hs hst' h' hy hz hq hyz) id) hd

omit hst hr in
/-- Segments that cross are divided in every ratio. -/
theorem exists_divides_union (hy : y ∈ s) (hz : z ∈ t) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ s ∪ t, Divides r q y z := by
  obtain ⟨a, ha, hd⟩ := h y hy z hz
  have hL := dist_nonneg (x := y) (y := z)
  rcases le_or_gt (r * dist y z) (dist y a) with hle | hlt
  · rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := a)) with h0 | h0
    · have h1 : r * dist y z = 0 := le_antisymm (by linarith) (mul_nonneg hr.1 hL)
      exact ⟨y, Or.inl hy, by rw [dist_self, h1], by rw [sub_mul, h1]; ring⟩
    obtain ⟨q, hq, hq₁, hq₂⟩ := hs.hasDivisions y hy a ha.1 (r * dist y z / dist y a)
      ⟨div_nonneg (mul_nonneg hr.1 hL) h0.le, (div_le_one h0).2 hle⟩
    rw [sub_mul] at hq₂
    rw [div_mul_cancel₀ _ h0.ne'] at hq₁ hq₂
    exact ⟨q, Or.inl hq, hq₁, by linarith [dist_triangle q a z, dist_triangle y q z]⟩
  · have hV : r * dist y z ≤ dist y z := mul_le_of_le_one_left hL hr.2
    have h0 : 0 < dist a z := by linarith
    obtain ⟨q, hq, hq₁, hq₂⟩ := ht.hasDivisions a ha.2 z hz ((r * dist y z - dist y a) / dist a z)
      ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩
    rw [sub_mul] at hq₂
    rw [div_mul_cancel₀ _ h0.ne'] at hq₁ hq₂
    exact ⟨q, Or.inr hq, by linarith [dist_triangle y a q, dist_triangle y q z], by linarith⟩

omit hr in
/-- **The gluing theorem.**  Two CAT(0) regions whose intersection is convex and meets a shortest
path between any point of the one and any point of the other have a CAT(0) union. -/
theorem IsCATZeroRegion.union : IsCATZeroRegion (s ∪ t) := by
  have h' : ∀ x ∈ t, ∀ y ∈ s, ∃ a ∈ t ∩ s, dist x a + dist a y = dist x y := fun x hx y hy => by
    obtain ⟨a, ha, e⟩ := h y hy x hx
    exact ⟨a, ha.symm, by rw [dist_comm x a, dist_comm a y, dist_comm x y, add_comm, e]⟩
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hmid : ∀ {m y z : X}, IsMidpoint m y z ↔ Divides (1 / 2) m y z := fun {m y z} => by
    rw [IsMidpoint, Divides]
    norm_num [div_eq_inv_mul]
  refine ⟨hs.isCompact.union ht.isCompact, fun y hy z hz => ?_, fun x hx y hy z hz q hq hd => ?_⟩
  · simp only [hmid]
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact (hs.hasDivisions y hy z hz _ half).imp fun q hq => ⟨Or.inl hq.1, hq.2⟩
    · exact exists_divides_union hs ht h hy hz half
    · exact (exists_divides_union ht hs h' hy hz half).imp fun q hq => ⟨hq.1.symm, hq.2⟩
    · exact (ht.hasDivisions y hy z hz _ half).imp fun q hq => ⟨Or.inr hq.1, hq.2⟩
  · rw [hmid] at hd
    refine le_of_le_of_eq ?_ (by ring : (1 - 1 / 2) * dist x y ^ 2 + 1 / 2 * dist x z ^ 2 -
      1 / 2 * (1 - 1 / 2) * dist y z ^ 2 = _)
    rcases hx with hx | hx
    · exact sq_dist_le_of_mem_left hs ht hst h half hx hy hz hq hd
    · exact sq_dist_le_of_mem_left ht hs (inter_comm s t ▸ hst) h' half hx hy.symm hz.symm hq.symm
        hd

end Union

end RefinedNotions.CubeMetric

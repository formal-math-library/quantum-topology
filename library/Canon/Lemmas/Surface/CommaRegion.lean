import Canon.Lemmas.Surface.CommaTrack
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Surface.DoubleReflection

/-!
# The regions of a circle with an S-shaped chord

The circle and its chord leave three regions: two commas and the outside.  A comma is a half disc
turned about the origin; its double along the two curves is the plane without two points.  The
double of the outside is the plane without three points.

## Main results

* `CommaTrack.exists_trainTrack`: the two curves form a train track.
-/

open Filter Set Topology Real
open scoped InnerProductSpace NNReal

noncomputable section

namespace CommaTrack

open AxisTrack Surface.TrackDouble
open CircleTrack (turnLeft decomp combination inner_turnLeft inner_eq norm_sq_eq)

/-! ### Crossing directions -/

/-- Short segments that cross a circle at a point meet it nowhere else. -/
theorem eventually_ne_circle {α β : ℝ} {x v : Plane}
    (h : ‖x‖ ^ 2 = α * x 1 + β → 2 * ⟪x, v⟫_ℝ ≠ α * v 1) : ∀ᶠ p : ℝ × Plane in 𝓝 (0, v),
      p.1 ≠ 0 → ‖x + p.1 • p.2‖ ^ 2 ≠ α * (x + p.1 • p.2) 1 + β := by
  have hx (i : Fin 2) : Continuous fun p : ℝ × Plane => p.2 i :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hc : Continuous fun p : ℝ × Plane => x + p.1 • p.2 :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  by_cases h0 : ‖x‖ ^ 2 = α * x 1 + β
  · have hG : Continuous fun p : ℝ × Plane =>
        2 * ⟪x, p.2⟫_ℝ - α * p.2 1 + p.1 * ‖p.2‖ ^ 2 :=
      ((continuous_const.mul (continuous_const.inner continuous_snd)).sub
        (continuous_const.mul (hx 1))).add (continuous_fst.mul (continuous_snd.norm.pow 2))
    filter_upwards [(hG.continuousAt (x := (0, v))).eventually_ne (y := 0)
      (by simpa [sub_eq_zero] using h h0)] with p hp ht he
    refine (mul_ne_zero ht hp) ?_
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at he
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he
    linear_combination he - h0
  · have hG : Continuous fun p : ℝ × Plane =>
        ‖x + p.1 • p.2‖ ^ 2 - (α * (x + p.1 • p.2) 1 + β) :=
      (hc.norm.pow 2).sub ((continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        hc)).add continuous_const)
    filter_upwards [(hG.continuousAt (x := (0, v))).eventually_ne (y := 0)
      (by simpa [sub_eq_zero] using h0)] with p hp _ he
    exact hp (sub_eq_zero.2 he)

/-- The circle and its chord lie on three circles. -/
theorem norm_sq_of_mem_curve {q : Plane} (hq : q ∈ curve) :
    ‖q‖ ^ 2 = 1 ∨ ‖q‖ ^ 2 = q 1 ∨ ‖q‖ ^ 2 = -q 1 := by
  rcases hq with hq | hq
  · exact Or.inl (by rw [show ‖q‖ = 1 from hq, one_pow])
  · obtain ⟨φ, hφ, rfl, -⟩ := exists_path_eq hq
    rw [norm_path hφ, sq_abs]
    rcases le_total 0 (sin φ) with h | h
    · exact Or.inr (Or.inl (by simp [path, abs_of_nonneg h, sq]))
    · exact Or.inr (Or.inr (by simp [path, abs_of_nonpos h, sq]))

/-- A vector that crosses all of the three circles through a point of the track crosses the
track. -/
theorem isTransverse {x : space} {v : Plane} (h1 : ‖(x : Plane)‖ ^ 2 = 1 → ⟪(x : Plane), v⟫_ℝ ≠ 0)
    (h2 : ‖(x : Plane)‖ ^ 2 = (x : Plane) 1 → 2 * ⟪(x : Plane), v⟫_ℝ ≠ v 1)
    (h3 : ‖(x : Plane)‖ ^ 2 = -(x : Plane) 1 → 2 * ⟪(x : Plane), v⟫_ℝ ≠ -v 1) :
    IsTransverse carrier x v := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (((eventually_ne_circle (α := 0) (β := 1) (x := x) (v := v) (by simpa using h1)).and
      (eventually_ne_circle (α := 1) (β := 0) (x := x) (v := v) (by simpa using h2))).and
      (eventually_ne_circle (α := -1) (β := 0) (x := x) (v := v) (by simpa using h3)))
  refine isTransverse_of_forall hε fun t ht htε w hw y hy e => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := h (y := (t, w)) (by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using htε, hw⟩)
  simp only [← e] at h1 h2 h3
  rcases norm_sq_of_mem_curve hy with h | h | h
  · exact h1 ht (by simpa using h)
  · exact h2 ht (by simpa using h)
  · exact h3 ht (by simpa using h)

/-- A radial vector crosses the track, away from the origin. -/
theorem isTransverse_radial {x : space} (hx : (x : Plane) ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    IsTransverse carrier x (c • (x : Plane)) := by
  have hn : ‖(x : Plane)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hin : ⟪(x : Plane), c • (x : Plane)⟫_ℝ = c * ‖(x : Plane)‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine isTransverse (fun _ => ?_) (fun h e => ?_) fun h e => ?_ <;> rw [hin] at *
  · exact mul_ne_zero hc hn
  · refine mul_ne_zero hc hn ?_
    simp only [PiLp.smul_apply, smul_eq_mul] at e
    linear_combination e - c * h
  · refine mul_ne_zero hc hn ?_
    simp only [PiLp.smul_apply, smul_eq_mul] at e
    linear_combination e - c * h

/-! ### The regions -/

/-- The comma with the sign `σ`, whose cusp is the point `(0, -σ)`. -/
def comma (σ : ℝ) : Set space :=
  {x | ‖(x : Plane)‖ < 1 ∧ 0 < σ * (twist (-1) (x : Plane)) 1}

/-- The outside of the circle. -/
def outside : Set space := {x | 1 < ‖(x : Plane)‖}

/-- The comma with its smooth sides, without its cusp. -/
def closedComma (σ : ℝ) : Set space :=
  {x | ‖(x : Plane)‖ ≤ 1 ∧ 0 ≤ σ * (twist (-1) (x : Plane)) 1 ∧ (x : Plane) ≠ !₂[0, -σ]}

/-- The distance from the origin is continuous. -/
theorem continuous_norm_coe : Continuous fun x : space => ‖(x : Plane)‖ :=
  continuous_norm.comp continuous_subtype_val

/-- The second coordinate after the twist is continuous. -/
theorem continuous_level : Continuous fun x : space => (twist (-1) (x : Plane)) 1 :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
    ((continuous_twist _).comp continuous_subtype_val)

/-- A comma is open. -/
theorem isOpen_comma (σ : ℝ) : IsOpen (comma σ) :=
  (isOpen_lt continuous_norm_coe continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_level))

/-- The outside is open. -/
theorem isOpen_outside : IsOpen outside := isOpen_lt continuous_const continuous_norm_coe

/-- The level of a multiple of a point. -/
theorem level_smul {q : Plane} {c : ℝ} (hc : 0 ≤ c) (hcq : c * ‖q‖ ≤ 1) :
    (twist (-1) (c • q)) 1 = c * (√(1 - (c * ‖q‖) ^ 2) * q 1 - c * ‖q‖ * q 0) := by
  have hr : rad (c • q) = c * ‖q‖ := by
    rw [rad, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, min_eq_left hcq]
  rw [twist_one_apply, hr]
  simp only [PiLp.smul_apply, smul_eq_mul, neg_one_mul, neg_sq]
  ring

/-- A segment starts in a region when its points near the start lie there. -/
theorem startsIn_of_eventually {x : space} {v : Plane} {R : Set space}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y : space, (y : Plane) = x + t • v → y ∈ R) :
    StartsIn (x, v) R := by
  filter_upwards [h, eventually_mem x v] with t ht hm
  rw [coe_ray x v t hm]
  exact ht _ rfl

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

include hσ in
/-- A radial segment starts in a comma when it crosses one of its sides in the right direction. -/
theorem startsIn_comma_of_chord {x : space} (hx0 : (x : Plane) ≠ 0) (hx : (x : Plane) ∈ chord)
    (hcusp : (x : Plane) ≠ !₂[0, -σ]) :
    ∃ c : ℝ, c ≠ 0 ∧ StartsIn (x, c • (x : Plane)) (comma σ) := by
  have hr : 0 < ‖(x : Plane)‖ := norm_pos_iff.2 hx0
  have hlev : √(1 - ‖(x : Plane)‖ ^ 2) * (x : Plane) 1 = ‖(x : Plane)‖ * (x : Plane) 0 := by
    have h := level_smul (q := (x : Plane)) zero_le_one (by rw [one_mul]; exact hx.1)
    rw [one_smul, hx.2, one_mul, one_mul] at h
    linarith
  have hx1 : (x : Plane) 1 ≠ 0 := fun h => hx0 (by
    rw [h, mul_zero] at hlev
    have h0 := (mul_eq_zero.1 hlev.symm).resolve_left hr.ne'
    ext i; fin_cases i <;> simp [h, h0])
  set r := ‖(x : Plane)‖
  have hs := sqrt_nonneg (1 - r ^ 2)
  have hy (c t : ℝ) (y : space) (h : (y : Plane) = x + t • c • (x : Plane)) :
      (y : Plane) = (1 + t * c) • (x : Plane) := by rw [h, smul_smul, add_smul, one_smul]
  rcases lt_or_gt_of_ne (mul_ne_zero (show σ ≠ 0 by rcases hσ with rfl | rfl <;> norm_num) hx1) with
    h | h
  · have hr1 : r < 1 := lt_of_le_of_ne hx.1 fun h1 => hcusp (by
      have h0 := (mem_chord_of_norm_eq h1).1 hx
      have h2 : (x : Plane) 1 ^ 2 = 1 ^ 2 := by
        have := norm_sq_eq (x : Plane)
        rw [show ‖(x : Plane)‖ = 1 from h1, h0] at this; linarith
      ext i
      fin_cases i
      · simp [h0]
      · rcases hσ with rfl | rfl <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3 <;>
          simp [h3] at h ⊢ <;> norm_num at h)
    refine ⟨1, one_ne_zero, startsIn_of_eventually ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / r - 1 by
      rw [sub_pos, lt_div_iff₀ hr]; linarith)] with t ht y hyt
    have hc : 0 < 1 + t * 1 := by linarith [ht.1]
    have hlt : (1 + t * 1) * r < 1 := by
      have := ht.2
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hr] at this
      linarith
    refine ⟨?_, ?_⟩
    · rw [hy _ _ _ hyt, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact hlt
    · rw [hy _ _ _ hyt, level_smul hc.le hlt.le]
      have hsq : √(1 - ((1 + t * 1) * r) ^ 2) < √(1 - r ^ 2) :=
        sqrt_lt_sqrt (by nlinarith [mul_pos hc hr]) (by nlinarith [mul_pos ht.1 hr])
      have h0 : σ * (x : Plane) 0 ≤ 0 := by
        have : r * (σ * (x : Plane) 0) ≤ 0 := by
          rw [mul_left_comm, ← hlev, mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos hs h.le
        exact nonpos_of_mul_nonpos_right this hr
      have key : 0 < √(1 - ((1 + t * 1) * r) ^ 2) * (σ * (x : Plane) 1) -
          (1 + t * 1) * r * (σ * (x : Plane) 0) := by
        have e1 : √(1 - r ^ 2) * (σ * (x : Plane) 1) = r * (σ * (x : Plane) 0) := by
          linear_combination σ * hlev
        nlinarith [mul_lt_mul_of_neg_right hsq h, mul_nonneg (mul_nonneg ht.1.le hr.le)
          (neg_nonneg.2 h0)]
      calc (0 : ℝ) < (1 + t * 1) * (√(1 - ((1 + t * 1) * r) ^ 2) * (σ * (x : Plane) 1) -
          (1 + t * 1) * r * (σ * (x : Plane) 0)) := mul_pos hc key
        _ = _ := by ring
  · refine ⟨-1, by norm_num, startsIn_of_eventually ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht y hyt
    have hc : 0 < 1 + t * -1 := by linarith [ht.2]
    have hlt : (1 + t * -1) * r < r := by nlinarith [ht.1]
    have hle : (1 + t * -1) * r ≤ 1 := hlt.le.trans hx.1
    refine ⟨?_, ?_⟩
    · rw [hy _ _ _ hyt, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact hlt.trans_le hx.1
    · rw [hy _ _ _ hyt, level_smul hc.le hle]
      have hsq : √(1 - r ^ 2) < √(1 - ((1 + t * -1) * r) ^ 2) :=
        sqrt_lt_sqrt (by nlinarith [hx.1]) (by nlinarith [mul_pos hc hr])
      have h0 : 0 ≤ σ * (x : Plane) 0 := by
        have : 0 ≤ r * (σ * (x : Plane) 0) := by
          rw [mul_left_comm, ← hlev, mul_left_comm]; exact mul_nonneg hs h.le
        exact nonneg_of_mul_nonneg_right this hr
      have key : 0 < √(1 - ((1 + t * -1) * r) ^ 2) * (σ * (x : Plane) 1) -
          (1 + t * -1) * r * (σ * (x : Plane) 0) := by
        have e1 : √(1 - r ^ 2) * (σ * (x : Plane) 1) = r * (σ * (x : Plane) 0) := by
          linear_combination σ * hlev
        nlinarith [mul_lt_mul_of_pos_right hsq h, mul_nonneg (mul_nonneg ht.1.le hr.le) h0]
      calc (0 : ℝ) < (1 + t * -1) * (√(1 - ((1 + t * -1) * r) ^ 2) * (σ * (x : Plane) 1) -
          (1 + t * -1) * r * (σ * (x : Plane) 0)) := mul_pos hc key
        _ = _ := by ring

include hσ in
/-- Every point of a comma or of its smooth sides is the start of a segment that crosses the track
or stays off it, and begins inside the comma. -/
theorem exists_startsIn_comma (x : closedComma σ) : ∃ v, StartsIn ((x : space), v) (comma σ) ∧
    ((x : space) ∈ comma σ ∨ (x : space) ∈ carrier ∧ IsTransverse carrier (x : space) v) := by
  obtain ⟨x, hx1, hx2, hx3⟩ := x
  dsimp only
  by_cases hxR : x ∈ comma σ
  · exact ⟨0, startsIn_of_eventually (Eventually.of_forall fun t y hy => by
      rwa [show y = x from Subtype.ext (by simpa using hy)]), Or.inl hxR⟩
  have hxc : x ∈ carrier := by
    rcases lt_or_eq_of_le hx1 with h | h
    · refine Or.inr ⟨h.le, ?_⟩
      have h0 : σ * (twist (-1) (x : Plane)) 1 = 0 :=
        le_antisymm (not_lt.1 fun h' => hxR ⟨h, h'⟩) hx2
      rcases hσ with rfl | rfl <;> linarith
    · exact Or.inl h
  by_cases hx0 : (x : Plane) = 0
  · refine ⟨normalVec σ, startsIn_of_eventually ?_, Or.inr ⟨hxc, isTransverse ?_ ?_ ?_⟩⟩
    · have hn : ‖normalVec σ‖ = 1 := by
        rcases hσ with rfl | rfl <;> simp [normalVec, EuclideanSpace.norm_eq]
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht y hy
      rw [hx0, zero_add] at hy
      have hlev := level_smul (q := normalVec σ) ht.1.le (by rw [hn]; linarith [ht.2])
      rw [← hy, hn] at hlev
      refine ⟨by rw [hy, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2, ?_⟩
      have hs : 0 < √(1 - (t * 1) ^ 2) := sqrt_pos.2 (by nlinarith [ht.1, ht.2])
      rw [hlev]
      have : σ * (t * (√(1 - (t * 1) ^ 2) * normalVec σ 1 - t * 1 * normalVec σ 0)) =
          σ * σ * (t * √(1 - (t * 1) ^ 2)) := by simp [normalVec]; ring
      rw [this, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
      exact mul_pos ht.1 hs
    · simp [hx0]
    · rcases hσ with rfl | rfl <;> simp [hx0, normalVec]
    · rcases hσ with rfl | rfl <;> simp [hx0, normalVec]
  by_cases hch : (x : Plane) ∈ chord
  · obtain ⟨c, hc, h⟩ := startsIn_comma_of_chord hσ hx0 hch hx3
    exact ⟨_, h, Or.inr ⟨hxc, isTransverse_radial hx0 hc⟩⟩
  · have h1 : ‖(x : Plane)‖ = 1 := hxc.resolve_right hch
    refine ⟨(-1 : ℝ) • (x : Plane), startsIn_of_eventually ?_,
      Or.inr ⟨hxc, isTransverse_radial hx0 (by norm_num)⟩⟩
    have hpos : 0 < -(σ * (x : Plane) 0) := by
      have hr : rad (x : Plane) = 1 := by rw [rad, h1, min_self]
      rw [twist_one_apply, hr] at hx2
      refine lt_of_le_of_ne (by simpa using hx2) fun h => hch ((mem_chord_of_norm_eq h1).2 ?_)
      rcases hσ with rfl | rfl <;> linarith
    have hcont : Continuous fun t : ℝ => √(1 - ((1 - t) * 1) ^ 2) * (σ * (x : Plane) 1) -
        (1 - t) * 1 * (σ * (x : Plane) 0) := by fun_prop
    filter_upwards [Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds ((hcont.tendsto 0).eventually
      (lt_mem_nhds (a := 0) (by simpa using hpos)))] with t ht ht' y hy
    have hy' : (y : Plane) = (1 - t) • (x : Plane) := by
      rw [hy, smul_smul, sub_smul, one_smul, mul_neg_one, neg_smul, sub_eq_add_neg]
    have hc : 0 < 1 - t := by linarith [ht.2]
    refine ⟨?_, ?_⟩
    · rw [hy', norm_smul, Real.norm_eq_abs, abs_of_pos hc, h1]; linarith [ht.1]
    · rw [hy', level_smul hc.le (by rw [h1]; linarith [ht.1]), h1]
      calc (0 : ℝ) < (1 - t) * _ := mul_pos hc ht'
        _ = _ := by ring

include hσ in
/-- No segment from the cusp of a comma starts inside the comma. -/
theorem not_startsIn_cusp {x : space} (hx : (x : Plane) = !₂[0, -σ]) (v : Plane) :
    ¬ StartsIn (x, v) (comma σ) := by
  intro h
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hn : ‖(x : Plane)‖ = 1 := by
    rcases hσ with rfl | rfl <;> simp [hx, EuclideanSpace.norm_eq]
  have hin : ⟪(x : Plane), v⟫_ℝ = -σ * v 1 := by rw [inner_eq, hx]; simp
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖v‖ ^ 2 < 2 * (σ * v 1) ∧
      (0 < 1 - t * (σ * v 1) → σ * v 1 < t * ‖v‖ ^ 2) := by
    filter_upwards [h, eventually_mem x v, self_mem_nhdsWithin] with t ht hm ht0
    have ht0 : 0 < t := ht0
    rw [coe_ray x v t hm] at ht
    obtain ⟨h1, h2⟩ := ht
    dsimp only at h1 h2
    have hnorm : ‖(x : Plane) + t • v‖ ^ 2 = 1 - 2 * t * (σ * v 1) + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn,
        hin]; ring
    have hy1 : σ * ((x : Plane) + t • v) 1 = -(1 - t * (σ * v 1)) := by
      simp [hx]; linear_combination -hσ2
    set y := (x : Plane) + t • v
    refine ⟨?_, fun hB => ?_⟩
    · have : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
      rw [hnorm] at this
      nlinarith
    · have hr : rad y = ‖y‖ := min_eq_left h1.le
      rw [twist_one_apply, hr, neg_one_mul, neg_sq] at h2
      have hs := sq_sqrt (show 0 ≤ 1 - ‖y‖ ^ 2 by nlinarith [norm_nonneg y])
      have hs0 := sqrt_nonneg (1 - ‖y‖ ^ 2)
      set s := √(1 - ‖y‖ ^ 2)
      set B := 1 - t * (σ * v 1)
      have hA : s * B < ‖y‖ * -(σ * y 0) := by
        have : σ * (s * y 1 + -‖y‖ * y 0) = s * (σ * y 1) + ‖y‖ * -(σ * y 0) := by ring
        rw [this, hy1] at h2; linarith
      have hsum : (σ * y 0) ^ 2 + B ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sq_eq, ← neg_sq B, ← hy1]
        linear_combination (y 0 ^ 2 + y 1 ^ 2) * hσ2
      have hsq : (s * B) ^ 2 < (‖y‖ * -(σ * y 0)) ^ 2 :=
        pow_lt_pow_left₀ hA (mul_nonneg hs0 hB.le) two_ne_zero
      have hB2 : B ^ 2 < (‖y‖ ^ 2) ^ 2 := by
        have e : (‖y‖ ^ 2) ^ 2 - B ^ 2 = (‖y‖ * -(σ * y 0)) ^ 2 - (s * B) ^ 2 := by
          linear_combination -‖y‖ ^ 2 * hsum + B ^ 2 * hs
        linarith
      have := lt_of_pow_lt_pow_left₀ 2 (by positivity) hB2
      rw [hnorm] at this
      simp only [B] at this
      nlinarith
  have hpos : 0 < σ * v 1 := by
    obtain ⟨t, ht, ht0⟩ := (key.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    nlinarith [ht.1, mul_nonneg ht0.le (sq_nonneg ‖v‖)]
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖v‖ ^ 2 < σ * v 1 := nhdsWithin_le_nhds
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hpos))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * (σ * v 1) < 1 := nhdsWithin_le_nhds
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds one_pos))
  obtain ⟨t, ⟨ht, ht1⟩, ht2⟩ := ((key.and h1).and h2).exists
  linarith [ht.2 (by linarith)]

/-- Every comma is connected near every point. -/
theorem exists_isPreconnected_inter_comma (σ : ℝ) (x : space) {W : Set space} (hW : W ∈ 𝓝 x) :
    ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ comma σ) :=
  exists_isPreconnected_inter (O := univ) (Φ := twist (-1)) (Ψ := twist 1)
    (C := Metric.ball 0 1 ∩ {w | 0 < σ * w 1}) isOpen_univ (continuous_twist _).continuousOn
    (continuous_twist _) ((convex_ball 0 1).inter convex_half)
    (fun q _ => by simpa using twist_twist (δ := -1) (by norm_num) q)
    (fun p _ => twist_twist (by norm_num) p)
    (fun y _ => by
      rw [mem_inter_iff, mem_ball_zero_iff, norm_twist (by norm_num)]
      rfl) trivial hW

include hσ in
/-- The segments of a comma start on the comma or its smooth sides. -/
theorem foot_mem_closedComma (p : CutPoint carrier (comma σ)) : p.1.1 ∈ closedComma σ := by
  have h : p.1.1 ∈ {x : space | ‖(x : Plane)‖ ≤ 1 ∧ 0 ≤ σ * (twist (-1) (x : Plane)) 1} :=
    ((isClosed_le continuous_norm_coe continuous_const).inter (isClosed_le continuous_const
      (continuous_const.mul continuous_level))).mem_of_tendsto (tendsto_ray_nhds p.1)
      (p.2.1.mono fun t ht => ⟨ht.1.le, ht.2.le⟩)
  exact ⟨h.1, h.2, fun hc => not_startsIn_cusp hσ hc _ p.2.1⟩

/-! ### A comma as a half-plane -/

/-- The map that exchanges the upper half of the unit disc, without the point `(-1, 0)`, and the
closed first quadrant. -/
def exchange (q : Plane) : Plane :=
  !₂[(1 - q 0 ^ 2 - q 1 ^ 2) / ((1 + q 0) ^ 2 + q 1 ^ 2), 2 * q 1 / ((1 + q 0) ^ 2 + q 1 ^ 2)]

/-- The exchange map is its own inverse. -/
theorem exchange_exchange {q : Plane} (h : (1 + q 0) ^ 2 + q 1 ^ 2 ≠ 0) :
    exchange (exchange q) = q := by
  have h1 : (1 + (exchange q) 0) ^ 2 + (exchange q) 1 ^ 2 = 4 / ((1 + q 0) ^ 2 + q 1 ^ 2) := by
    simp [exchange]; field_simp; ring
  have h2 : 1 - (exchange q) 0 ^ 2 - (exchange q) 1 ^ 2 =
      4 * q 0 / ((1 + q 0) ^ 2 + q 1 ^ 2) := by
    simp [exchange]; field_simp; ring
  ext i
  fin_cases i
  · show (1 - (exchange q) 0 ^ 2 - (exchange q) 1 ^ 2) / _ = q 0
    rw [h1, h2]; field_simp
  · show 2 * (exchange q) 1 / _ = q 1
    rw [h1]; simp [exchange]; field_simp; ring

/-- The exchange map is continuous off the point `(-1, 0)`. -/
theorem continuousOn_exchange : ContinuousOn exchange {q | (1 + q 0) ^ 2 + q 1 ^ 2 ≠ 0} := by
  have h (i : Fin 2) : Continuous fun q : Plane => q i := (EuclideanSpace.proj i).continuous
  have hN : Continuous fun q : Plane => (1 + q 0) ^ 2 + q 1 ^ 2 :=
    ((continuous_const.add (h 0)).pow 2).add ((h 1).pow 2)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact ((continuous_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)).continuousOn.div hN.continuousOn
      fun q hq => hq
  · exact (continuous_const.mul (h 1)).continuousOn.div hN.continuousOn fun q hq => hq

/-- The closed first quadrant, spread to the closed upper half-plane. -/
def spread (q : Plane) : Plane := !₂[q 1 - q 0, min (q 0) (q 1)]

/-- The closed upper half-plane, folded to the closed first quadrant. -/
def unspread (q : Plane) : Plane := !₂[q 1 + max (-q 0) 0, q 1 + max (q 0) 0]

/-- Folding undoes spreading. -/
theorem unspread_spread (q : Plane) : unspread (spread q) = q := by
  ext i
  fin_cases i <;> rcases le_total (q 0) (q 1) with h | h <;>
    simp [spread, unspread, h]

/-- Spreading undoes folding. -/
theorem spread_unspread (q : Plane) : spread (unspread q) = q := by
  ext i
  fin_cases i <;> rcases le_total (q 0) 0 with h | h <;>
    simp [spread, unspread, h]

/-- The comma with its smooth sides, straightened to the closed upper half-plane. -/
def flatten (σ : ℝ) (q : Plane) : Plane := spread (exchange (σ • twist (-1) q))

/-- The inverse of `flatten`. -/
def unflatten (σ : ℝ) (q : Plane) : Plane := twist 1 (σ • exchange (unspread q))

/-- The plane without the image of the removed point and its mirror image. -/
def doubled : Set Plane := {q | q ≠ !₂[1 / 5, 8 / 5] ∧ q ≠ !₂[1 / 5, -(8 / 5)]}

include hσ in
/-- The twist with a sign keeps the distance from the origin. -/
theorem norm_smul_twist (q : Plane) : ‖σ • twist (-1) q‖ = ‖q‖ := by
  rw [norm_smul, norm_twist (by norm_num)]
  rcases hσ with rfl | rfl <;> simp

include hσ in
/-- A point of a comma or of its smooth sides, turned to the upper half disc. -/
theorem mem_halfDisc {x : space} (hx : x ∈ closedComma σ) :
    0 < (1 + (σ • twist (-1) (x : Plane)) 0) ^ 2 + (σ • twist (-1) (x : Plane)) 1 ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine lt_of_le_of_ne (by positivity) fun h => h3 ?_
  have e1 : (σ • twist (-1) (x : Plane)) 1 = 0 := by nlinarith
  have e0 : (σ • twist (-1) (x : Plane)) 0 = -1 := by rw [e1] at h; nlinarith
  have e : twist (-1) (x : Plane) = pt (-σ) := by
    ext i
    fin_cases i
    · simp [pt] at e0 ⊢; rcases hσ with rfl | rfl <;> linarith
    · simp [pt] at e1 ⊢; exact e1.resolve_left (by rcases hσ with rfl | rfl <;> norm_num)
  have := twist_twist (δ := -1) (by norm_num) (x : Plane)
  rw [e, twist_pt _ (by rcases hσ with rfl | rfl <;> simp)] at this
  rw [← this]
  ext i; fin_cases i <;> rcases hσ with rfl | rfl <;> simp

include hσ in
/-- The inverse undoes the straightening. -/
theorem unflatten_flatten {q : Plane}
    (hq : 0 < (1 + (σ • twist (-1) q) 0) ^ 2 + (σ • twist (-1) q) 1 ^ 2) :
    unflatten σ (flatten σ q) = q := by
  rw [unflatten, flatten, unspread_spread, exchange_exchange hq.ne', smul_smul,
    show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_smul]
  simpa using twist_twist (δ := -1) (by norm_num) q

include hσ in
/-- The straightened comma lies in the closed upper half-plane, with the sides on its boundary. -/
theorem flatten_nonneg {x : space} (hx : x ∈ closedComma σ) : 0 ≤ (flatten σ x) 1 ∧
    (x ∈ carrier ↔ (flatten σ x) 1 = 0) := by
  have hN := mem_halfDisc hσ hx
  have hn := norm_smul_twist hσ (x : Plane)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set w := σ • twist (-1) (x : Plane) with hw
  have hw1 : w 1 = σ * (twist (-1) (x : Plane)) 1 := by simp [hw]
  have hsq := norm_sq_eq w
  have h0 : 0 ≤ 1 - w 0 ^ 2 - w 1 ^ 2 := by
    rw [hn] at hsq; nlinarith [hx.1, norm_nonneg (x : Plane)]
  have h1 : 0 ≤ w 1 := hw1 ▸ hx.2.1
  have e : (flatten σ x) 1 = min ((1 - w 0 ^ 2 - w 1 ^ 2) / ((1 + w 0) ^ 2 + w 1 ^ 2))
      (2 * w 1 / ((1 + w 0) ^ 2 + w 1 ^ 2)) := by simp [flatten, spread, exchange, hw]
  have hp := div_nonneg h0 hN.le
  have hq := div_nonneg (mul_nonneg zero_le_two h1) hN.le
  rw [e]
  refine ⟨le_min hp hq, fun hc => ?_, fun hm => ?_⟩
  · refine le_antisymm ?_ (le_min hp hq)
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans_eq ?_
      rw [show 1 - w 0 ^ 2 - w 1 ^ 2 = 0 by
        rw [hn, show ‖(x : Plane)‖ = 1 from hc] at hsq; linarith, zero_div]
    · refine (min_le_right _ _).trans_eq ?_
      rw [hw1, hc.2]; simp
  · rcases min_eq_iff.1 hm with h | h
    · refine Or.inl ?_
      have := (div_eq_zero_iff.1 h.1).resolve_right hN.ne'
      show ‖(x : Plane)‖ = 1
      rw [← hn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
    · refine Or.inr ⟨hx.1, ?_⟩
      have := (div_eq_zero_iff.1 h.1).resolve_right hN.ne'
      rw [hw1] at this
      simpa [hσ0] using this

include hσ in
/-- The straightening undoes its inverse on the closed upper half-plane. -/
theorem flatten_unflatten {q : Plane} (hq : 0 ≤ q 1) : flatten σ (unflatten σ q) = q := by
  have h : (1 + (unspread q) 0) ^ 2 + (unspread q) 1 ^ 2 ≠ 0 := by
    have : 0 ≤ (unspread q) 0 := add_nonneg hq (le_max_right _ _)
    positivity
  rw [flatten, unflatten, twist_twist (by norm_num), smul_smul,
    show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_smul, exchange_exchange h,
    spread_unspread]

/-- The twist undoes the opposite twist. -/
theorem twist_one_twist (q : Plane) : twist 1 (twist (-1) q) = q := by
  simpa using twist_twist (δ := -1) (by norm_num) q

/-- The removed point of a comma, after the twist. -/
def core (σ : ℝ) : Plane := twist (-1) (pt (-σ * (3 / 5)))

include hσ in
/-- Each comma has a removed point. -/
theorem pt_notMem_space : pt (-σ * (3 / 5)) ∉ space := fun h =>
  h ⟨_, by rcases hσ with rfl | rfl <;> simp [removed], rfl⟩

include hσ in
/-- The twisted removed point in coordinates. -/
theorem core_eq : core σ = σ • !₂[-(12 / 25), 9 / 25] := by
  have hs : √(1 - (-σ * (3 / 5)) ^ 2) = 4 / 5 := by
    rw [show 1 - (-σ * (3 / 5)) ^ 2 = (4 / 5) ^ 2 by rcases hσ with rfl | rfl <;> norm_num,
      sqrt_sq (by norm_num)]
  have ha : |-σ * (3 / 5)| = 3 / 5 := by rcases hσ with rfl | rfl <;> norm_num [abs_of_pos]
  rw [core, twist_pt _ (by rw [ha]; norm_num), neg_one_mul, neg_sq, hs, ha]
  ext i; fin_cases i <;> rcases hσ with rfl | rfl <;> norm_num

include hσ in
/-- The place of the removed point in the half-plane. -/
theorem flatten_removed : flatten σ (pt (-σ * (3 / 5))) = !₂[1 / 5, 8 / 5] ∧
    unflatten σ !₂[1 / 5, 8 / 5] = pt (-σ * (3 / 5)) := by
  have h : σ • twist (-1) (pt (-σ * (3 / 5))) = !₂[-(12 / 25), 9 / 25] := by
    rw [← core, core_eq hσ, smul_smul, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num,
      one_smul]
  have h' : flatten σ (pt (-σ * (3 / 5))) = !₂[1 / 5, 8 / 5] := by
    rw [flatten, h]
    ext i; fin_cases i <;> norm_num [spread, exchange]
  exact ⟨h', h' ▸ unflatten_flatten hσ (by rw [h]; norm_num)⟩

include hσ in
/-- A half disc, twisted, contains one removed point. -/
theorem mem_space_of_norm_le {q : Plane} (hq : ‖q‖ ≤ 1) (h : 0 ≤ σ * (twist (-1) q) 1)
    (hne : q ≠ pt (-σ * (3 / 5))) : q ∈ space := by
  rintro ⟨a, ha, rfl⟩
  rw [norm_pt] at hq
  have h2 : |a| ≤ 1 ∧ 0 ≤ -(σ * (|a| * a)) :=
    ⟨hq, by rw [twist_pt _ hq] at h; exact h.trans_eq (by simp)⟩
  refine hne (congrArg pt ?_)
  simp only [removed, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl <;> rcases hσ with rfl | rfl <;>
    first | (norm_num; done) | norm_num [abs_of_pos, abs_of_neg] at h2

include hσ in
/-- The points of the half-plane come from points of the comma and its smooth sides. -/
theorem unflatten_mem {q : Plane} (hq : 0 ≤ q 1) (hq' : q ≠ !₂[1 / 5, 8 / 5]) :
    ∃ h : unflatten σ q ∈ space, (⟨unflatten σ q, h⟩ : space) ∈ closedComma σ := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hP : 0 ≤ (unspread q) 0 := add_nonneg hq (le_max_right _ _)
  have hQ : 0 ≤ (unspread q) 1 := add_nonneg hq (le_max_right _ _)
  have hlev : σ • twist (-1) (unflatten σ q) = exchange (unspread q) := by
    rw [unflatten, twist_twist (by norm_num), smul_smul, hσ2, one_smul]
  have hn := norm_smul_twist hσ (unflatten σ q)
  have hfl := flatten_unflatten hσ hq
  rw [hlev] at hn
  set p := unspread q
  have hN : 0 < (1 + p 0) ^ 2 + p 1 ^ 2 := by positivity
  have hnorm : ‖unflatten σ q‖ ≤ 1 := by
    have h := norm_sq_eq (exchange p)
    have e : 1 - (exchange p) 0 ^ 2 - (exchange p) 1 ^ 2 = 4 * p 0 / ((1 + p 0) ^ 2 + p 1 ^ 2) := by
      simp [exchange]; field_simp; ring
    have : 0 ≤ 4 * p 0 / ((1 + p 0) ^ 2 + p 1 ^ 2) := by positivity
    rw [hn] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hlev1 : 0 ≤ σ * (twist (-1) (unflatten σ q)) 1 := by
    have := congrArg (fun w : Plane => w 1) hlev
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    rw [this]
    simp only [exchange]; simp; positivity
  refine ⟨?_, hnorm, hlev1, fun h => ?_⟩
  · refine mem_space_of_norm_le hσ hnorm hlev1 fun he => hq' ?_
    rw [← hfl, he, (flatten_removed hσ).1]
  · have h : unflatten σ q = !₂[0, -σ] := h
    have hr : rad (unflatten σ q) = 1 := by
      rw [h]; rcases hσ with rfl | rfl <;> simp [rad, EuclideanSpace.norm_eq]
    have h0 : (exchange p) 0 = -1 := by
      rw [← hlev, PiLp.smul_apply, twist_zero_apply, hr, h]
      simp; linear_combination hσ2
    have e : 1 + (exchange p) 0 = (2 + 2 * p 0) / ((1 + p 0) ^ 2 + p 1 ^ 2) := by
      simp [exchange]; field_simp; ring
    rw [h0] at e
    have : 0 < (2 + 2 * p 0) / ((1 + p 0) ^ 2 + p 1 ^ 2) := by positivity
    linarith

include hσ in
/-- The straightening is continuous. -/
theorem continuous_flatten : Continuous fun x : closedComma σ => flatten σ (x : space) := by
  have hs : Continuous spread := continuous_vec₂
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub (EuclideanSpace.proj (0 : Fin 2)).continuous)
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.min (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have ht : Continuous fun x : closedComma σ => σ • twist (-1) (x : Plane) :=
    ((continuous_twist _).comp (continuous_subtype_val.comp continuous_subtype_val)).const_smul σ
  exact hs.comp (continuousOn_exchange.comp_continuous ht fun x => (mem_halfDisc hσ x.2).ne')

/-- The inverse of the straightening is continuous. -/
theorem continuous_unflatten (σ : ℝ) :
    Continuous fun z : {z : doubled // 0 ≤ (z : Plane) 1} => unflatten σ (z : doubled) := by
  have hu : Continuous unspread := continuous_vec₂
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.neg.max continuous_const))
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.max continuous_const))
  refine (continuous_twist 1).comp ((continuousOn_exchange.comp_continuous
    (hu.comp (continuous_subtype_val.comp continuous_subtype_val)) fun z => ?_).const_smul σ)
  have h0 : 0 ≤ (unspread (z : doubled)) 0 := add_nonneg z.2 (le_max_right _ _)
  show (1 + (unspread (z : doubled)) 0) ^ 2 + (unspread (z : doubled)) 1 ^ 2 ≠ 0
  positivity

/-- A comma with its smooth sides is a closed half-plane without one point. -/
def commaHomeomorph : closedComma σ ≃ₜ {z : doubled // 0 ≤ (z : Plane) 1} where
  toFun x := ⟨⟨flatten σ (x : space), fun h => by
      have := unflatten_flatten hσ (mem_halfDisc hσ x.2)
      rw [h, (flatten_removed hσ).2] at this
      exact pt_notMem_space hσ (this ▸ (x : space).2), fun h => by
      have := (flatten_nonneg hσ x.2).1
      rw [h] at this
      norm_num at this⟩, (flatten_nonneg hσ x.2).1⟩
  invFun z := ⟨⟨unflatten σ (z : doubled), (unflatten_mem hσ z.2 z.1.2.1).1⟩,
    (unflatten_mem hσ z.2 z.1.2.1).2⟩
  left_inv x := Subtype.ext (Subtype.ext (unflatten_flatten hσ (mem_halfDisc hσ x.2)))
  right_inv z := Subtype.ext (Subtype.ext (flatten_unflatten hσ z.2))
  continuous_toFun := ((continuous_flatten hσ).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_unflatten σ).subtype_mk _).subtype_mk _

/-- The reflection of the plane without two points. -/
def reflection : doubled ≃ₜ doubled :=
  have h (z : doubled) : turn (-1) z ∈ doubled := ⟨fun e => z.2.2 (by
      rw [← turn_turn (Or.inr rfl) (z : Plane), e]; simp [turn]), fun e => z.2.1 (by
      rw [← turn_turn (Or.inr rfl) (z : Plane), e]; simp [turn])⟩
  { toFun := fun z => ⟨turn (-1) z, h z⟩
    invFun := fun z => ⟨turn (-1) z, h z⟩
    left_inv := fun z => Subtype.ext (turn_turn (Or.inr rfl) _)
    right_inv := fun z => Subtype.ext (turn_turn (Or.inr rfl) _)
    continuous_toFun := (continuous_turn.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_turn.comp continuous_subtype_val).subtype_mk _ }

/-- The plane without two points has Euler characteristic minus one. -/
theorem eulerCharacteristic_doubled : AlgebraicTopology.eulerCharacteristic doubled = -1 := by
  let T : Set Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ -(8 / 5) ∧ q 0 ≠ 8 / 5)}
  have hT (q : Plane) (h : q ∈ T) : (!₂[q 1 + 1 / 5, q 0] : Plane) ∈ doubled := by
    constructor <;> intro e <;> have e0 := congrArg (fun w : Plane => w 0) e <;>
      have e1 := congrArg (fun w : Plane => w 1) e <;> simp at e0 e1 <;> simp [T, e0, e1] at h
  have hD (q : Plane) (h : q ∈ doubled) : (!₂[q 1, q 0 - 1 / 5] : Plane) ∈ T := by
    by_contra hn
    obtain ⟨h0, h1⟩ := not_or.1 hn
    rw [not_and_or, not_not, not_not] at h1
    have h0 : q 0 = 1 / 5 := by simpa [sub_eq_zero] using h0
    rcases h1 with h1 | h1
    · exact h.2 (by ext i; fin_cases i; exacts [h0, h1])
    · exact h.1 (by ext i; fin_cases i; exacts [h0, h1])
  let e : doubled ≃ₜ T :=
    { toFun := fun q => ⟨_, hD q q.2⟩
      invFun := fun q => ⟨_, hT q q.2⟩
      left_inv := fun q => Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun q => Subtype.ext (by ext i; fin_cases i <;> simp)
      continuous_toFun := (continuous_vec₂
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).sub
          continuous_const)).subtype_mk _
      continuous_invFun := (continuous_vec₂
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).add
          continuous_const)
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).subtype_mk _ }
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]
  exact eulerCharacteristic_twicePunctured (a := -(8 / 5)) (b := 8 / 5) (by norm_num)
    fun q => Iff.rfl

include hσ in
/-- The double of a comma has Euler characteristic minus one. -/
theorem eulerCharacteristic_double_comma :
    AlgebraicTopology.eulerCharacteristic (Double carrier (comma σ)) = -1 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfReflection
    (fun x _ _ hW => exists_isPreconnected_inter_comma σ x hW) (foot_mem_closedComma hσ)
    (exists_startsIn_comma hσ) (h := fun z : doubled => (z : Plane) 1)
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val) reflection
    (fun z => Subtype.ext (turn_turn (Or.inr rfl) _)) (fun z hz => Subtype.ext (turn_eq_self hz))
    (fun z => by show _ ↔ 0 < (turn (-1) (z : Plane)) 1; simp [turn]) (commaHomeomorph hσ)
    fun x => (flatten_nonneg hσ x.2).2)]
  exact eulerCharacteristic_doubled

/-! ### The outside as a punctured plane -/

/-- Connectedness near a point is the same in two punctured planes. -/
theorem exists_isPreconnected_inter_of_image {A B : Finset ℝ} {R : Set (punctured A)}
    {R' : Set (punctured B)} (hR : Subtype.val '' R = Subtype.val '' R') {x : punctured A}
    {x' : punctured B} (hx : (x : Plane) = x')
    (h : ∀ W ∈ 𝓝 x', ∃ V ⊆ W, IsOpen V ∧ x' ∈ V ∧ IsPreconnected (V ∩ R')) {W : Set (punctured A)}
    (hW : W ∈ 𝓝 x) : ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R) := by
  obtain ⟨O, hO, hOW⟩ := mem_nhds_subtype _ _ _ |>.1 hW
  obtain ⟨V, hVO, hV, hxV, hpre⟩ := h (Subtype.val ⁻¹' O)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hx ▸ hO))
  refine ⟨Subtype.val ⁻¹' (Subtype.val '' V), ?_,
    ((punctured B).isOpen.isOpenMap_subtype_val V hV).preimage continuous_subtype_val,
    ⟨x', hxV, hx.symm⟩, ?_⟩
  · rintro y ⟨z, hz, e⟩
    exact hOW (show (y : Plane) ∈ O from e ▸ hVO hz)
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    exact (congrArg IsPreconnected ((image_preimage_inter _ _ _).trans
      ((congrArg (Subtype.val '' V ∩ ·) hR).trans (image_inter Subtype.val_injective).symm))).mpr
      (hpre.image _ continuous_subtype_val.continuousOn)

/-- On and outside the circle the two triples of removed points agree. -/
theorem mem_space_iff_of_one_le {q : Plane} (h : 1 ≤ ‖q‖) : q ∈ space ↔ q ∈ CircleTrack.space := by
  refine not_congr ⟨?_, ?_⟩ <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ?_, rfl⟩ <;>
    rw [norm_pt] at h <;>
    simp only [removed, CircleTrack.removed, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff] at ha ⊢ <;>
    rcases ha with rfl | rfl | rfl <;>
    first | (norm_num; done) | norm_num [abs_of_pos, abs_of_neg] at h

/-- The outside is the same for the two triples of removed points. -/
theorem image_outside :
    Subtype.val '' outside = (Subtype.val '' CircleTrack.region (-1) : Set Plane) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : 1 < ‖(x : Plane)‖ := hx
    exact ⟨⟨x, (mem_space_iff_of_one_le hx.le).1 x.2⟩,
      show 0 < -1 * (1 - ‖(x : Plane)‖) by linarith, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx : 0 < -1 * (1 - ‖(x : Plane)‖) := hx
    exact ⟨⟨x, (mem_space_iff_of_one_le (by linarith)).2 x.2⟩,
      show 1 < ‖(x : Plane)‖ by linarith, rfl⟩

/-- The outside is connected. -/
theorem isPreconnected_outside : IsPreconnected outside := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  exact (congrArg IsPreconnected image_outside).mpr
    ((CircleTrack.isPreconnected_region (Or.inr rfl)).image _ continuous_subtype_val.continuousOn)

/-- The circle with its outside. -/
def closedOutside : Set space := {x | 1 ≤ ‖(x : Plane)‖}

/-- The circle with its outside, in the plane without the points removed for the circle alone. -/
def outsideHomeomorph : closedOutside ≃ₜ {z : CircleTrack.space // 0 ≤ ‖(z : Plane)‖ - 1} where
  toFun x := ⟨⟨(x : space), (mem_space_iff_of_one_le x.2).1 x.1.2⟩, sub_nonneg.2 x.2⟩
  invFun z := ⟨⟨(z : CircleTrack.space), (mem_space_iff_of_one_le (sub_nonneg.1 z.2)).2 z.1.2⟩,
    sub_nonneg.1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- On and outside the circle the track is the circle. -/
theorem mem_carrier_iff_of_one_le {x : space} (h : 1 ≤ ‖(x : Plane)‖) :
    x ∈ carrier ↔ ‖(x : Plane)‖ - 1 = 0 := by
  rw [sub_eq_zero]
  exact ⟨fun hx => hx.elim id fun hx => le_antisymm hx.1 h, Or.inl⟩

/-- The outside is connected near every point of the circle and beyond. -/
theorem exists_isPreconnected_inter_outside {x : space} (hx : 1 ≤ ‖(x : Plane)‖) {W : Set space}
    (hW : W ∈ 𝓝 x) : ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ outside) :=
  exists_isPreconnected_inter_of_image image_outside
    (x' := ⟨x, (mem_space_iff_of_one_le hx).1 x.2⟩) rfl
    (fun _ hW => CircleTrack.exists_isPreconnected_inter_region (Or.inr rfl) _ hW) hW

/-- A radial segment from a point of the circle or beyond starts outside. -/
theorem startsIn_outside {x : space} (hx : 1 ≤ ‖(x : Plane)‖) :
    StartsIn (x, (1 : ℝ) • (x : Plane)) outside := by
  refine startsIn_of_eventually ?_
  filter_upwards [self_mem_nhdsWithin] with t ht y hy
  have ht : 0 < t := ht
  show 1 < ‖(y : Plane)‖
  rw [hy, show (x : Plane) + t • (1 : ℝ) • (x : Plane) = (1 + t) • (x : Plane) by
    rw [one_smul, add_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith

/-- The double of the outside has Euler characteristic minus two. -/
theorem eulerCharacteristic_double_outside :
    AlgebraicTopology.eulerCharacteristic (Double carrier outside) = -2 := by
  have hfoot (p : CutPoint carrier outside) : p.1.1 ∈ closedOutside :=
    (isClosed_le continuous_const continuous_norm_coe).mem_of_tendsto (tendsto_ray_nhds p.1)
      (p.2.1.mono fun t (h : ray p.1 t ∈ outside) =>
        show ray p.1 t ∈ closedOutside from le_of_lt (α := ℝ) h)
  have hside (x : closedOutside) : ∃ v, StartsIn ((x : space), v) outside ∧
      ((x : space) ∈ outside ∨ (x : space) ∈ carrier ∧ IsTransverse carrier (x : space) v) :=
    ⟨_, startsIn_outside x.2, (lt_or_eq_of_le (show 1 ≤ ‖((x : space) : Plane)‖ from x.2)).imp id
      fun h => ⟨Or.inl h.symm, isTransverse_radial (norm_pos_iff.1 (by linarith)) one_ne_zero⟩⟩
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfReflection
    (Y := closedOutside) (fun x hx W hW => exists_isPreconnected_inter_outside hx hW)
    hfoot hside (h := fun z : CircleTrack.space => ‖(z : Plane)‖ - 1)
    (CircleTrack.continuous_norm_coe.sub continuous_const) CircleTrack.inversion
    (fun z => CircleTrack.inversion.left_inv z)
    (fun z hz => CircleTrack.inversion_eq_self (sub_eq_zero.1 hz))
    (fun z => ?_) outsideHomeomorph fun x => mem_carrier_iff_of_one_le x.2)]
  · exact eulerCharacteristic_thricePunctured (T := (CircleTrack.space : Set Plane))
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 2 by norm_num)
      fun q => CircleTrack.mem_space_iff
  · show ‖(z : Plane)‖ - 1 < 0 ↔ 0 < ‖CircleTrack.invert z‖ - 1
    rw [CircleTrack.norm_invert, sub_neg, sub_pos, one_lt_inv₀ (CircleTrack.norm_pos z)]

/-! ### The track -/

include hσ in
/-- The removed point lies inside the half disc. -/
theorem core_mem : ‖core σ‖ = 3 / 5 ∧ σ * (core σ) 1 = 9 / 25 := by
  constructor
  · rw [core, norm_twist (by norm_num), norm_pt]
    rcases hσ with rfl | rfl <;> norm_num [abs_of_pos]
  · rw [core_eq hσ]
    rcases hσ with rfl | rfl <;> norm_num

include hσ in
/-- A comma is connected. -/
theorem isPreconnected_comma : IsPreconnected (comma σ) := by
  obtain ⟨hn, hc⟩ := core_mem hσ
  let D : Set Plane := Metric.ball 0 1 ∩ {w | 0 < σ * w 1}
  have hsub : Metric.ball (core σ) (1 / 5) ⊆ D := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    refine ⟨mem_ball_zero_iff.2 (by linarith [norm_le_norm_add_norm_sub' w (core σ)]), ?_⟩
    have h : |σ * (w 1 - (core σ) 1)| ≤ ‖w - core σ‖ := by
      rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
      exact PiLp.norm_apply_le (w - core σ) 1
    show 0 < σ * w 1
    rw [mul_sub, hc] at h
    linarith [neg_le_of_abs_le h]
  have h := (Surface.isPreconnected_diff_singleton_of_isOpen
    ((convex_ball (0 : Plane) 1).inter convex_half).isPreconnected Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num)) hsub
    (Surface.isConnected_ball_diff_center (core σ) (r := 1 / 5) (by norm_num)).isPreconnected).image
    (twist 1) (continuous_twist 1).continuousOn
  refine IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected ?_).mpr h)
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨twist (-1) x, ⟨⟨mem_ball_zero_iff.2 ((norm_twist (by norm_num) _).trans_lt hx.1), hx.2⟩,
      fun h => pt_notMem_space hσ ?_⟩, twist_one_twist _⟩
    rw [← twist_one_twist (pt _), ← core, ← show twist (-1) (x : Plane) = core σ from h,
      twist_one_twist]
    exact x.2
  · rintro ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, rfl⟩
    have hw1 : ‖twist 1 w‖ < 1 := (norm_twist (by norm_num) _).trans_lt (mem_ball_zero_iff.1 hw1)
    have hw : twist (-1) (twist 1 w) = w := twist_twist (by norm_num) w
    exact ⟨⟨twist 1 w, mem_space_of_norm_le hσ hw1.le (hw.symm ▸ le_of_lt hw2) fun h =>
      hw3 (show w = core σ by rw [core, ← h, hw])⟩, ⟨hw1, hw.symm ▸ hw2⟩, rfl⟩

/-- A connected open part of a complement that is split off by an open rest is a component. -/
theorem connectedComponentIn_eq_of_cover {X : Type*} [TopologicalSpace X] {τ R R' : Set X}
    (hR : IsOpen R) (hR' : IsOpen R') (hd : Disjoint R R') (hc : IsPreconnected R)
    (hcover : τᶜ = R ∪ R') {x : X} (hx : x ∈ R) : connectedComponentIn τᶜ x = R :=
  have hsub : R ⊆ τᶜ := hcover ▸ subset_union_left
  Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hR' hd
      ((connectedComponentIn_subset _ _).trans hcover.subset)
      ⟨x, mem_connectedComponentIn (hsub hx), hx⟩)
    (hc.subset_connectedComponentIn hx hsub)

/-- The complement of the track is the outside and the two commas. -/
theorem compl_eq : carrierᶜ = outside ∪ (comma 1 ∪ comma (-1)) := by
  ext x
  constructor
  · intro hx
    rcases lt_trichotomy ‖(x : Plane)‖ 1 with h | h | h
    · refine Or.inr ?_
      rcases lt_trichotomy ((twist (-1) (x : Plane)) 1) 0 with h' | h' | h'
      · exact Or.inr ⟨h, by linarith⟩
      · exact (hx (Or.inr ⟨h.le, h'⟩)).elim
      · exact Or.inl ⟨h, by linarith⟩
    · exact (hx (Or.inl h)).elim
    · exact Or.inl h
  · rintro (hx | hx | hx) (hc | hc)
    · exact (show 1 < ‖(x : Plane)‖ from hx).ne' hc
    · exact (show 1 < ‖(x : Plane)‖ from hx).not_ge hc.1
    · exact hx.1.ne hc
    · exact absurd hx.2 (by rw [hc.2]; simp)
    · exact hx.1.ne hc
    · exact absurd hx.2 (by rw [hc.2]; simp)

/-- The outside and a comma are disjoint. -/
theorem disjoint_outside_comma (σ : ℝ) : Disjoint outside (comma σ) :=
  Set.disjoint_left.2 fun _ h h' => (lt_trans h h'.1).false

/-- The two commas are disjoint. -/
theorem disjoint_comma : Disjoint (comma 1) (comma (-1)) :=
  Set.disjoint_left.2 fun _ h h' => by linarith [h.2, h'.2]

/-- The components of the complement of the track are the outside and the two commas. -/
theorem component_outside {x : space} (hx : x ∈ outside) :
    connectedComponentIn carrierᶜ x = outside :=
  connectedComponentIn_eq_of_cover isOpen_outside ((isOpen_comma _).union (isOpen_comma _))
    (disjoint_union_right.2 ⟨disjoint_outside_comma _, disjoint_outside_comma _⟩)
    isPreconnected_outside compl_eq hx

include hσ in
/-- A comma is a component of the complement of the track. -/
theorem component_comma {x : space} (hx : x ∈ comma σ) :
    connectedComponentIn carrierᶜ x = comma σ := by
  refine connectedComponentIn_eq_of_cover (isOpen_comma _)
    (isOpen_outside.union (isOpen_comma (-σ)))
    (disjoint_union_right.2 ⟨(disjoint_outside_comma _).symm, ?_⟩) (isPreconnected_comma hσ) ?_ hx
  · rcases hσ with rfl | rfl
    · exact disjoint_comma
    · rw [neg_neg]; exact disjoint_comma.symm
  · rw [compl_eq]
    rcases hσ with rfl | rfl
    · exact union_left_comm _ _ _
    · rw [neg_neg, union_comm (comma 1), union_left_comm]

/-- The track is compact. -/
theorem isCompact_carrier : IsCompact carrier := by
  have h : (Subtype.val '' carrier : Set Plane) = curve := Subset.antisymm
    (image_subset_iff.2 fun _ h => h) fun q hq => ⟨⟨q, curve_subset_space hq⟩, hq, rfl⟩
  refine IsInducing.subtypeVal.isCompact_iff.2 ((congrArg IsCompact h).mpr ?_)
  exact (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset isClosed_curve fun q hq =>
    mem_closedBall_zero_iff.2 (hq.elim (fun h => le_of_eq h) And.left)

/-- The circle and its chord form a train track whose switches are the two ends of the chord. -/
theorem exists_trainTrack : ∃ τ : Surface.TrainTrack space,
    τ.carrier = carrier ∧ τ.switches = {x : space | ‖(x : Plane)‖ = 1 ∧ (x : Plane) 0 = 0} := by
  refine ⟨⟨carrier, {x : space | ‖(x : Plane)‖ = 1 ∧ (x : Plane) 0 = 0}, fun x hx => Or.inl hx.1,
    ⟨isCompact_carrier.isClosed, fun x hx => ?_, fun γ hγ hmem => ?_⟩, fun x hx => ?_⟩, rfl, rfl⟩
  · obtain ⟨O, n, c, v, hO, hxO, h1, h2, h3, h4, h5, h6⟩ := exists_arcs_plane hx
    refine ⟨Subtype.val ⁻¹' O, n, c, v, hO.preimage continuous_subtype_val, hxO,
      by rw [chartAt_source]; exact subset_univ _,
      fun y hy => Subtype.ext (h1 y hy.1 hy.2.1 hy.2.2),
      ?_, h3, h4, h5, h6⟩
    rw [chartAt_apply, ← h2]
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · exact fun hq => ⟨⟨q, curve_subset_space hq.1⟩, hq, rfl⟩
  · exact absurd ((hγ.isCompact_preimage isCompact_carrier).of_isClosed_subset isClosed_univ
      fun t _ => (hmem t).1) fun h => not_bddAbove_univ h.bddAbove
  · rcases compl_eq.subset hx with h | h | h
    · rw [component_outside h, eulerCharacteristic_double_outside]; norm_num
    · rw [component_comma (Or.inl rfl) h, eulerCharacteristic_double_comma (Or.inl rfl)]; norm_num
    · rw [component_comma (Or.inr rfl) h, eulerCharacteristic_double_comma (Or.inr rfl)]; norm_num

end CommaTrack

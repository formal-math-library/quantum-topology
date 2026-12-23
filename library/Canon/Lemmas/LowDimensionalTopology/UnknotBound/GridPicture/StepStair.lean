/-
Estimates on rounded staircases near corners, and a clock with one step more.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.NearCurve
import Canon.Lemmas.Grid.Rectilinear
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Rounded staircases near corners, and the clock of an inserted step

* `LowDimensionalTopology.GridPicture.abs_sub_start_le`, `abs_sub_end_le`: near the ends of a moving part
  the staircase is near the value there.
* `LowDimensionalTopology.GridPicture.first_half_le`, `second_half_le`: the middle of a moving part is half
  way.
* `LowDimensionalTopology.GridPicture.deriv_stair_shift_nonneg`: a staircase does not turn back.
* `LowDimensionalTopology.GridPicture.lt_of_deriv_nonneg`: a function not turning back that moves at an end
  of an interval moves over the interval.
* `LowDimensionalTopology.GridPicture.exists_stepClock`: a change of clock from `2n` parts to `2n + 2`,
  equal to the identity at the half integers up to `2n - 1` and stretching the last part to three.
-/

open Real Set Grid.RoundStair Filter

open scoped ContDiff Real Topology

namespace LowDimensionalTopology.GridPicture

variable {K η c x : ℝ} {a : ℤ → ℝ} {q : ℤ}

/-- Near the start of a moving part the staircase is near the value before the step. -/
theorem abs_sub_start_le (ha : ∀ q, |a (q + 1) - a q| ≤ K) (hη : IsSmall K η) (hc : IsSmall K c)
    (hcη : c ≤ η) (hx : x ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) (hx' : x ≤ 2 * q + 1 + η) :
    |stair a (shift c x) - a q| ≤ 1 / 4 := by
  obtain ⟨e, -, -⟩ := eq_moving (a := a) hc hx
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha q)
  have hs := smoothTransition_mono (u := shift c x - 2 * q - 1) (v := 2 * η)
    (by linarith [(abs_le.1 (abs_shift_sub_le hc.1 x)).2]) (by linarith [hη.2.1])
  rw [e, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  linarith [mul_le_mul (ha q) hs (smoothTransition.nonneg _) hK, hη.2.2]

/-- Near the end of a moving part the staircase is near the value after the step. -/
theorem abs_sub_end_le (ha : ∀ q, |a (q + 1) - a q| ≤ K) (hη : IsSmall K η) (hc : IsSmall K c)
    (hcη : c ≤ η) (hx : x ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) (hx' : 2 * q + 2 - η ≤ x) :
    |stair a (shift c x) - a (q + 1)| ≤ 1 / 4 := by
  obtain ⟨e, -, -⟩ := eq_moving (a := a) hc hx
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha q)
  have hs := smoothTransition_mono (u := 1 - (shift c x - 2 * q - 1)) (v := 2 * η)
    (by linarith [(abs_le.1 (abs_shift_sub_le hc.1 x)).1]) (by linarith [hη.2.1])
  rw [e, show ∀ S : ℝ, a q + (a (q + 1) - a q) * S - a (q + 1) =
      -((a (q + 1) - a q) * (1 - S)) from fun S => by ring, abs_neg, abs_mul,
    ← smoothTransition_one_sub, abs_of_nonneg (smoothTransition.nonneg _)]
  linarith [mul_le_mul (ha q) hs (smoothTransition.nonneg _) hK, hη.2.2]

/-- A moving staircase is between the values before and after its step. -/
theorem mem_between (hc : IsSmall K c) (hx : x ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) :
    min (a q) (a (q + 1)) ≤ stair a (shift c x) ∧
      stair a (shift c x) ≤ max (a q) (a (q + 1)) := by
  obtain ⟨e, -, -⟩ := eq_moving (a := a) hc hx
  have h0 := smoothTransition.nonneg (shift c x - 2 * q - 1)
  have h1 := smoothTransition.le_one (shift c x - 2 * q - 1)
  rw [e]
  rcases le_total (a q) (a (q + 1)) with g | g <;> simp [g] <;> constructor <;> nlinarith

/-- The middle of a moving part is the middle of its step. -/
theorem shift_middle (c : ℝ) (q : ℤ) : shift c (2 * q + 3 / 2) = 2 * (q : ℝ) + 3 / 2 := by
  rw [shift, show π * (2 * (q : ℝ) + 3 / 2) = (3 * π / 2) + (q : ℝ) * (2 * π) by ring,
    cos_add_int_mul_two_pi, show 3 * π / 2 = π + π / 2 by ring, cos_add, cos_pi_div_two,
    sin_pi]
  ring

/-- Up to the middle of a moving part at most half of the step is done. -/
theorem first_half_le (hc : IsSmall K c) (hx : x ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 3 / 2)) :
    (a (q + 1) - a q) * (stair a (shift c x) - a (q + 1)) ≤
      -((a (q + 1) - a q) * (a (q + 1) - a q) / 2) := by
  obtain ⟨e, -, -⟩ := eq_moving (a := a) (q := q) hc (τ := x) ⟨hx.1, by linarith [hx.2]⟩
  have h := (strictMono_shift hc).monotone hx.2
  rw [shift_middle] at h
  have hs := smoothTransition_mono (u := shift c x - 2 * q - 1) (v := 1 / 2) (by linarith)
    (by norm_num)
  rw [smoothTransition_half] at hs
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_self_nonneg (a (q + 1) - a q))]

/-- From the middle of a moving part at least half of the step is done. -/
theorem second_half_le (hc : IsSmall K c) (hx : x ∈ Icc (2 * (q : ℝ) + 3 / 2) (2 * q + 2)) :
    (a (q + 1) - a q) * (a (q + 1) - a q) / 2 ≤
      (a (q + 1) - a q) * (stair a (shift c x) - a q) := by
  obtain ⟨e, -, e2⟩ := eq_moving (a := a) (q := q) hc (τ := x) ⟨by linarith [hx.1], hx.2⟩
  have h := (strictMono_shift hc).monotone hx.1
  rw [shift_middle] at h
  have hs := smoothTransition_mono (u := 1 / 2) (v := shift c x - 2 * q - 1) (by linarith)
    (by linarith [hc.1])
  rw [smoothTransition_half] at hs
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_self_nonneg (a (q + 1) - a q))]

/-- A rounded staircase does not turn back. -/
theorem deriv_stair_shift_nonneg (hc : IsSmall K c) (h1 : 2 * (q : ℝ) < shift c x)
    (h2 : shift c x < 2 * q + 3) :
    0 ≤ (a (q + 1) - a q) * deriv (fun t => stair a (shift c t)) x := by
  have hd : HasDerivAt (fun t => stair a (shift c t))
      ((a (q + 1) - a q) * deriv smoothTransition (shift c x - 2 * q - 1) *
        (1 + c * π * sin (π * x))) x :=
    (hasDerivAt_stair a h1 h2).comp x (hasDerivAt_shift c x)
  have hm : Monotone smoothTransition := fun u v huv => by
    rcases le_or_gt v 1 with g | g
    · exact smoothTransition_mono huv g
    · rw [smoothTransition.one_of_one_le g.le]
      exact smoothTransition.le_one u
  rw [hd.deriv, show (a (q + 1) - a q) * ((a (q + 1) - a q) *
      deriv smoothTransition (shift c x - 2 * q - 1) * (1 + c * π * sin (π * x))) =
    ((a (q + 1) - a q) * (a (q + 1) - a q)) * (deriv smoothTransition (shift c x - 2 * q - 1) *
      (1 + c * π * sin (π * x))) by ring]
  exact mul_nonneg (mul_self_nonneg _) (mul_nonneg hm.deriv_nonneg (deriv_shift_pos hc x).le)

/-- On the interior of a part on which the staircase rests its velocity is zero. -/
theorem hasDerivAt_rest (h1 : 2 * (q : ℝ) < shift c x) (h2 : shift c x < 2 * q + 1) :
    stair a (shift c x) = a q ∧ HasDerivAt (fun t => stair a (shift c t)) 0 x := by
  refine ⟨stair_of_mem_Icc a h1.le h2.le, (hasDerivAt_const x (a q)).congr_of_eventuallyEq ?_⟩
  filter_upwards [((hasDerivAt_shift c x).continuousAt).preimage_mem_nhds (Ioo_mem_nhds h1 h2)]
    with t ht using stair_of_mem_Icc a ht.1.le ht.2.le

/-- A function that does not turn back and moves at an end of an interval moves over it. -/
theorem lt_of_deriv_nonneg {f : ℝ → ℝ} {d u v : ℝ} (hf : ContDiff ℝ ∞ f) (huv : u < v)
    (hd : ∀ y ∈ Ioo u v, 0 ≤ d * deriv f y) (hend : 0 < d * deriv f u ∨ 0 < d * deriv f v) :
    d * f u < d * f v := by
  have hcont : Continuous fun y => d * deriv f y :=
    continuous_const.mul (hf.continuous_deriv (by simp))
  rcases hend with h | h
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto u).eventually (Ioi_mem_nhds h))
    have hlt : u < min v (u + ε / 2) := lt_min huv (by linarith)
    have h1 := IsNearCurve.lt_of_deriv hf hlt fun y hy => hball (by
      rw [Real.dist_eq, abs_of_pos (by linarith [hy.1])]
      linarith [hy.2.trans_le (min_le_right v (u + ε / 2))])
    have h2 := IsNearCurve.le_of_deriv hf (min_le_left v (u + ε / 2)) fun y hy =>
      hd y ⟨hlt.trans hy.1, hy.2⟩
    linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto v).eventually (Ioi_mem_nhds h))
    have hlt : max u (v - ε / 2) < v := max_lt huv (by linarith)
    have h1 := IsNearCurve.lt_of_deriv hf hlt fun y hy => hball (by
      rw [Real.dist_eq, abs_of_neg (by linarith [hy.2])]
      linarith [(le_max_right u (v - ε / 2)).trans_lt hy.1])
    have h2 := IsNearCurve.le_of_deriv hf (le_max_left u (v - ε / 2)) fun y hy =>
      hd y ⟨hy.1, hy.2.trans hlt⟩
    linarith

/-- **The clock of an inserted step.** -/
theorem exists_stepClock {n : ℕ} (hn : 0 < n) : ∃ φ ψ : ℝ → ℝ,
    Diagram.IsCircleReparam φ ∧ (∀ τ, ψ τ = φ (τ * (π / n)) / (π / (n + 1 : ℕ))) ∧
    ContDiff ℝ ∞ ψ ∧ (∀ τ, 0 < deriv ψ τ) ∧
    (∀ (τ : ℝ) (j : ℤ), ψ (τ + 2 * ((n * j : ℤ) : ℝ)) =
      ψ τ + 2 * (((n + 1 : ℕ) * j : ℤ) : ℝ)) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ 4 * (n : ℤ) - 2 → ψ (k / 2) = k / 2) ∧
    ψ (2 * n - 1 / 2) = 2 * n + 1 / 2 ∧ ψ (2 * n) = 2 * n + 2 := by
  -- twice the new time of the `r`-th half of a part
  let g : ℤ → ℤ := fun r => if r ≤ 4 * (n : ℤ) - 2 then r else 4 * (n : ℤ) + 1
  let f : ℤ → ℤ := fun k => 4 * ((n : ℤ) + 1) * (k / (4 * n)) + g (k % (4 * n))
  have h4 : (0 : ℤ) < 4 * n := by exact_mod_cast (show 0 < 4 * n by omega)
  have hf : ∀ k, f k < f (k + 1) := by
    intro k
    obtain ⟨hr0, hr1⟩ := And.intro (Int.emod_nonneg k h4.ne') (Int.emod_lt_of_pos k h4)
    have hk := Int.emod_add_mul_ediv k (4 * n)
    by_cases hlast : k % (4 * (n : ℤ)) = 4 * n - 1
    · have e1 : (k + 1) % (4 * (n : ℤ)) = 0 := by
        rw [show k + 1 = 4 * (n : ℤ) * (k / (4 * n) + 1) by linarith [hk], Int.mul_emod_right]
      have e2 : (k + 1) / (4 * (n : ℤ)) = k / (4 * n) + 1 := by
        rw [show k + 1 = 4 * (n : ℤ) * (k / (4 * n) + 1) by linarith [hk],
          Int.mul_ediv_cancel_left _ h4.ne']
      simp only [f, g, e1, e2, hlast]
      split_ifs <;> nlinarith
    · have e := (Int.ediv_emod_unique h4 (a := k + 1) (r := k % (4 * (n : ℤ)) + 1)
        (q := k / (4 * n))).2 ⟨by linarith [hk], by omega, by omega⟩
      simp only [f, g, e.1, e.2]
      split_ifs <;> omega
  have hper : ∀ k, f (k + 4 * n) = f k + 4 * ((n : ℤ) + 1) := by
    intro k
    simp only [f]
    rw [Int.add_emod_right, show k + 4 * (n : ℤ) = k + 1 * (4 * n) by ring,
      Int.add_mul_ediv_right _ _ h4.ne']
    ring
  have hu : (0 : ℝ) < π / (n + 1 : ℕ) / 2 := by positivity
  obtain ⟨φ, hφ, hφd, hφp, hφk⟩ := Grid.exists_retiming (p := 2 * n) (by omega)
    (τ := fun k => (f k : ℝ) * (π / (n + 1 : ℕ) / 2))
    (strictMono_int_of_lt_succ fun k =>
      mul_lt_mul_of_pos_right (Int.cast_lt.2 (hf k)) hu)
    (fun k => by
      rw [show k + 2 * ((2 * n : ℕ) : ℤ) = k + 4 * n by push_cast; ring, hper]
      push_cast
      field_simp
      ring)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨φ, fun τ => φ (τ * (π / n)) / (π / (n + 1 : ℕ)), ⟨hφ, hφp, hφd⟩, fun _ => rfl,
    (hφ.comp (contDiff_id.mul contDiff_const)).div_const _, fun τ => ?_, fun τ j => ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => φ (t * (π / n))) (deriv φ (τ * (π / n)) * (1 * (π / n))) τ :=
      (hφ.differentiable (by simp) _).hasDerivAt.comp τ ((hasDerivAt_id τ).mul_const (π / n))
    have h2 := h1.div_const (π / (n + 1 : ℕ))
    rw [h2.deriv]
    have := hφd (τ * (π / n))
    positivity
  · have hP : ∀ y : ℝ, φ (y + (j : ℝ) * (2 * π)) = φ y + (j : ℝ) * (2 * π) := by
      intro y
      induction j using Int.induction_on generalizing y with
      | zero => simp
      | succ i ih =>
        have h := hφp (y + (i : ℝ) * (2 * π))
        rw [show ((i : ℤ) : ℝ) = (i : ℝ) by simp] at ih
        rw [ih] at h
        push_cast
        rw [show y + ((i : ℝ) + 1) * (2 * π) = y + (i : ℝ) * (2 * π) + 2 * π by ring, h]
        ring
      | pred i ih =>
        have h := hφp (y + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
        have h' := ih y
        push_cast at h h' ⊢
        rw [show y + (-(i : ℝ) - 1) * (2 * π) + 2 * π = y + -(i : ℝ) * (2 * π) by ring, h'] at h
        linarith
    simp only
    rw [show (τ + 2 * ((n * j : ℤ) : ℝ)) * (π / n) = τ * (π / n) + (j : ℝ) * (2 * π) by
      push_cast; field_simp, hP]
    push_cast
    field_simp
  all_goals
    have key : ∀ k : ℤ, φ (((k : ℝ) / 2) * (π / n)) / (π / (n + 1 : ℕ)) = (f k : ℝ) / 2 := by
      intro k
      rw [show (k : ℝ) / 2 * (π / n) = k * (π / ((2 * n : ℕ) : ℝ)) by push_cast; field_simp, hφk]
      field_simp
  · intro k hk hk'
    simp only
    rw [key]
    simp only [f, g]
    rw [Int.ediv_eq_zero_of_lt hk (by omega), Int.emod_eq_of_lt hk (by omega), if_pos hk']
    simp
  · simp only
    rw [show (2 * (n : ℝ) - 1 / 2) = ((4 * n - 1 : ℤ) : ℝ) / 2 by push_cast; ring, key]
    simp only [f, g]
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      if_neg (by omega)]
    push_cast
    ring
  · simp only
    rw [show (2 * (n : ℝ)) = ((4 * n : ℤ) : ℝ) / 2 by push_cast; ring, key]
    simp only [f, g]
    rw [Int.ediv_self h4.ne', Int.emod_self, if_pos (by omega)]
    push_cast
    ring

end LowDimensionalTopology.GridPicture

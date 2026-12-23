/-
The torus modulo `(u, v) ↦ (u⁻¹, -v)` as the polygon with two crosscaps.
-/
import Canon.Surface.Nonorientable
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.IntervalCases

/-!
# The Klein bottle as a surface with two crosscaps

With `u = exp (i π (y - 1/2))` and `v = exp (-i π x)` the group of the glides covering
`(u, v) ↦ (u⁻¹, -v)` and of the even translations has the diamond `|x| + |y| ≤ 1` as fundamental
domain, and it pairs the sides of the diamond along `a a b b` by quarter turns.

## Main results

* `Surface.isNonorientableOfGenus_two_of_glide`: a Hausdorff quotient of the torus by this
  involution has two crosscaps.
-/

open Real Set Metric Topology Relation
open scoped Complex

noncomputable section

namespace Surface

namespace KleinDiamond

/-- The sum of the absolute values of the coordinates. -/
def taxi (z : ℂ) : ℝ := |z.re| + |z.im|

/-- The radial map of the disc onto the diamond. -/
def toDiamond (z : ℂ) : ℂ := ((‖z‖ / taxi z : ℝ) : ℂ) * z

theorem norm_le_taxi (z : ℂ) : ‖z‖ ≤ taxi z := Complex.norm_le_abs_re_add_abs_im z

theorem taxi_eq_zero {z : ℂ} : taxi z = 0 ↔ z = 0 :=
  ⟨fun h => norm_le_zero_iff.1 (h ▸ norm_le_taxi z), fun h => by simp [h, taxi]⟩

theorem taxi_mul_I (z : ℂ) : taxi (Complex.I * z) = taxi z := by simp [taxi, add_comm]

theorem taxi_toDiamond (z : ℂ) : taxi (toDiamond z) = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [toDiamond, taxi]
  · have h : taxi z ≠ 0 := fun h => hz (taxi_eq_zero.1 h)
    have hn : 0 ≤ ‖z‖ / taxi z :=
      div_nonneg (norm_nonneg _) ((norm_nonneg _).trans (norm_le_taxi z))
    rw [toDiamond, taxi, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
      abs_of_nonneg hn, ← mul_add, ← taxi, div_mul_cancel₀ _ h]

theorem toDiamond_mul_I (z : ℂ) : toDiamond (Complex.I * z) = Complex.I * toDiamond z := by
  simp only [toDiamond, taxi_mul_I, norm_mul, Complex.norm_I, one_mul]
  ring

theorem toDiamond_injective : Function.Injective toDiamond := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by rw [← taxi_toDiamond, h, taxi_toDiamond]
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (by simpa using hn.symm)).symm
  have hw : w ≠ 0 := fun h' => hz (norm_eq_zero.1 (by rw [hn, h', norm_zero]))
  have hpos : ∀ {x : ℂ}, x ≠ 0 → 0 < taxi x := fun hx =>
    (norm_pos_iff.2 hx).trans_le (norm_le_taxi _)
  have h' := congrArg (fun x : ℂ => ‖x‖) h
  simp only [toDiamond, norm_mul, Complex.norm_real, Real.norm_eq_abs, hn,
    abs_of_nonneg (div_nonneg (norm_nonneg w) (hpos hz).le),
    abs_of_nonneg (div_nonneg (norm_nonneg w) (hpos hw).le)] at h'
  have ht : taxi z = taxi w := by
    have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    field_simp at h'
    rwa [one_div, one_div, inv_inj] at h'
  simp only [toDiamond, hn, ht] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2
    (div_ne_zero (norm_ne_zero_iff.2 hw) (hpos hw).ne')) h

theorem exists_toDiamond_eq (w : ℂ) : ∃ z, ‖z‖ = taxi w ∧ toDiamond z = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, by simp [taxi], by simp [toDiamond]⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have ht : taxi w ≠ 0 := fun h => hw (taxi_eq_zero.1 h)
  have hk : 0 < taxi w / ‖w‖ :=
    div_pos (lt_of_lt_of_le (norm_pos_iff.2 hw) (norm_le_taxi w)) (norm_pos_iff.2 hw)
  refine ⟨((taxi w / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, div_mul_cancel₀ _ hn]
  · have htx : taxi (((taxi w / ‖w‖ : ℝ) : ℂ) * w) = taxi w / ‖w‖ * taxi w := by
      simp only [taxi, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul]
      rw [abs_of_pos (by simpa [taxi] using hk)]
      ring
    rw [toDiamond, htx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
      ← mul_assoc, ← Complex.ofReal_mul,
      show taxi w / ‖w‖ * ‖w‖ / (taxi w / ‖w‖ * taxi w) * (taxi w / ‖w‖) = 1 by field_simp,
      Complex.ofReal_one, one_mul]

theorem continuous_toDiamond : Continuous toDiamond := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have h : ∀ x : ℂ, ‖toDiamond x‖ ≤ ‖x‖ := fun x => by
      calc ‖toDiamond x‖ ≤ taxi (toDiamond x) := norm_le_taxi _
        _ = ‖x‖ := taxi_toDiamond x
    rw [ContinuousAt, show toDiamond 0 = 0 by simp [toDiamond]]
    exact squeeze_zero_norm h (by simpa using (continuous_norm (E := ℂ)).tendsto 0)
  · refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) continuousAt_id
    exact continuous_norm.continuousAt.div
      ((Complex.continuous_re.abs.add Complex.continuous_im.abs).continuousAt)
      fun h => hz (taxi_eq_zero.1 h)

/-- The point of the torus over a point of the diamond. -/
def torusPoint (w : ℂ) : Circle × Circle :=
  (Circle.exp (π * (w.im - 1 / 2)), Circle.exp (-(π * w.re)))

theorem exp_mul_pi_eq_iff {a b : ℝ} :
    Circle.exp (π * a) = Circle.exp (π * b) ↔ ∃ n : ℤ, a = b + 2 * n := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ pi_ne_zero (by linarith)

theorem neg_exp (a : ℝ) : -Circle.exp a = Circle.exp (a + π) := by
  refine Subtype.ext ?_
  show -(Circle.exp a : ℂ) = _
  rw [Circle.exp_add, Circle.coe_mul]
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem torusPoint_eq_iff {w w' : ℂ} : torusPoint w' = torusPoint w ↔
    (∃ n : ℤ, w'.re = w.re + 2 * n) ∧ ∃ n : ℤ, w'.im = w.im + 2 * n := by
  rw [torusPoint, torusPoint, Prod.ext_iff, and_comm]
  refine and_congr ?_ ?_
  · rw [← mul_neg, ← mul_neg, exp_mul_pi_eq_iff]
    exact ⟨fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩, fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩⟩
  · rw [exp_mul_pi_eq_iff]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

theorem torusPoint_glide_iff {w w' : ℂ} :
    torusPoint w' = ((torusPoint w).1⁻¹, -(torusPoint w).2) ↔
      (∃ n : ℤ, w'.re = w.re + 1 + 2 * n) ∧ ∃ n : ℤ, w'.im = 1 - w.im + 2 * n := by
  rw [torusPoint, torusPoint, Prod.ext_iff, and_comm]
  refine and_congr ?_ ?_
  · simp only [neg_exp]
    rw [show -(π * w'.re) = π * (-w'.re) by ring, show -(π * w.re) + π = π * (1 - w.re) by ring,
      exp_mul_pi_eq_iff]
    exact ⟨fun ⟨n, h⟩ => ⟨-n - 1, by push_cast; linarith⟩,
      fun ⟨n, h⟩ => ⟨-n - 1, by push_cast; linarith⟩⟩
  · simp only [← Circle.exp_neg]
    rw [← mul_neg, exp_mul_pi_eq_iff]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

/-- In the diamond two points over one point are equal or are opposite corners. -/
theorem eq_or_corners {w w' : ℂ} (hw : taxi w ≤ 1) (hw' : taxi w' ≤ 1) {m n : ℤ}
    (hm : w'.re = w.re + 2 * m) (hn : w'.im = w.im + 2 * n) :
    w' = w ∨ ((∃ k : ℕ, w = Complex.I ^ k) ∧ ∃ k : ℕ, w' = Complex.I ^ k) := by
  by_cases h0 : m = 0 ∧ n = 0
  · exact Or.inl (Complex.ext (by simp [hm, h0.1]) (by simp [hn, h0.2]))
  unfold taxi at hw hw'
  have h1 : |(2 * m : ℝ)| + |(2 * n : ℝ)| ≤ 2 := by
    rw [show (2 * m : ℝ) = w'.re - w.re by linarith, show (2 * n : ℝ) = w'.im - w.im by linarith]
    linarith [abs_sub w'.re w.re, abs_sub w'.im w.im]
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |m| + |n| ≤ 1 := by exact_mod_cast (show ((|m| : ℤ) : ℝ) + ((|n| : ℤ) : ℝ) ≤ 1 by
    push_cast; linarith)
  have hc : (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) := by
    rcases abs_cases m with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases n with ⟨e', _⟩ | ⟨e', _⟩ <;>
      omega
  refine Or.inr ?_
  have ha := le_abs_self w.re
  have ha' := neg_abs_le w.re
  have hb := le_abs_self w'.re
  have hb' := neg_abs_le w'.re
  have hc' := le_abs_self w.im
  have hd' := neg_abs_le w.im
  have he := le_abs_self w'.im
  have he' := neg_abs_le w'.im
  have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hm hn
  · exact ⟨⟨2, Complex.ext (by simp; linarith) (by simp; linarith)⟩,
      ⟨0, Complex.ext (by simp; linarith) (by simp; linarith)⟩⟩
  · exact ⟨⟨0, Complex.ext (by simp; linarith) (by simp; linarith)⟩,
      ⟨2, Complex.ext (by simp; linarith) (by simp; linarith)⟩⟩
  · exact ⟨⟨3, Complex.ext (by simp [hI3]; linarith) (by simp [hI3]; linarith)⟩,
      ⟨1, Complex.ext (by simp; linarith) (by simp; linarith)⟩⟩
  · exact ⟨⟨1, Complex.ext (by simp; linarith) (by simp; linarith)⟩,
      ⟨3, Complex.ext (by simp [hI3]; linarith) (by simp [hI3]; linarith)⟩⟩

/-- Two points of the diamond exchanged by a glide lie on paired sides. -/
theorem glide_sides {w w' : ℂ} (hw : taxi w ≤ 1) (hw' : taxi w' ≤ 1) {m n : ℤ}
    (hm : w'.re = w.re + 1 + 2 * m) (hn : w'.im = 1 - w.im + 2 * n) :
    taxi w = 1 ∧ taxi w' = 1 ∧
      ((w' = Complex.I * w ∧ 0 ≤ w.re * w.im) ∨ (w = Complex.I * w' ∧ 0 ≤ w'.re * w'.im)) := by
  unfold taxi at *
  have h1 : |(1 + 2 * m : ℝ)| + |(1 + 2 * n : ℝ)| ≤ 2 := by
    rw [show (1 + 2 * m : ℝ) = w'.re - w.re by linarith,
      show (1 + 2 * n : ℝ) = w'.im + w.im by linarith]
    linarith [abs_sub w'.re w.re, abs_add_le w'.im w.im]
  have h2 : |1 + 2 * m| + |1 + 2 * n| ≤ 2 := by exact_mod_cast h1
  obtain ⟨hm', hn'⟩ : (m = 0 ∨ m = -1) ∧ (n = 0 ∨ n = -1) := by
    rcases abs_cases (1 + 2 * m) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases abs_cases (1 + 2 * n) with ⟨e', _⟩ | ⟨e', _⟩ <;> omega
  have ha := le_abs_self w.re
  have ha' := neg_abs_le w.re
  have hb := le_abs_self w'.re
  have hb' := neg_abs_le w'.re
  have hc' := le_abs_self w.im
  have hd' := neg_abs_le w.im
  have he := le_abs_self w'.im
  have he' := neg_abs_le w'.im
  rcases hm' with rfl | rfl <;> rcases hn' with rfl | rfl <;> push_cast at hm hn <;>
    refine ⟨by linarith, by linarith, ?_⟩
  · exact Or.inr ⟨Complex.ext (by simp; linarith) (by simp; linarith),
      mul_nonneg (by linarith [abs_nonneg w'.re]) (by linarith [abs_nonneg w'.im])⟩
  · exact Or.inl ⟨Complex.ext (by simp; linarith) (by simp; linarith),
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
  · exact Or.inl ⟨Complex.ext (by simp; linarith) (by simp; linarith),
      mul_nonneg (by linarith) (by linarith)⟩
  · exact Or.inr ⟨Complex.ext (by simp; linarith) (by simp; linarith),
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩

/-- Every point of the torus or its image under the glide is over the diamond. -/
theorem exists_torusPoint (a : Circle × Circle) :
    ∃ w, taxi w ≤ 1 ∧ (torusPoint w = a ∨ torusPoint w = (a.1⁻¹, -a.2)) := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective a.1
  obtain ⟨β, hβ⟩ := Circle.exp_surjective a.2
  obtain ⟨x, hx, k, hk⟩ : ∃ x ∈ Ico (-1 : ℝ) 1, ∃ k : ℤ, x = -β / π + 2 * k := by
    refine ⟨toIcoMod (two_pos (α := ℝ)) (-1) (-β / π), ?_,
      -toIcoDiv (two_pos (α := ℝ)) (-1) (-β / π), ?_⟩
    · have := toIcoMod_mem_Ico (two_pos (α := ℝ)) (-1) (-β / π)
      norm_num at this
      exact this
    · rw [toIcoMod]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have hb : ∀ y : ℝ, (∃ k : ℤ, y = α / π + 1 / 2 + 2 * k) → torusPoint ⟨x, y⟩ = a := by
    rintro y ⟨l, hl⟩
    refine Prod.ext ?_ ?_
    · show Circle.exp (π * (y - 1 / 2)) = a.1
      rw [← hα, show α = π * (α / π) by field_simp, exp_mul_pi_eq_iff]
      exact ⟨l, by linarith⟩
    · show Circle.exp (-(π * x)) = a.2
      rw [← hβ, show β = π * (β / π) by field_simp, ← mul_neg, exp_mul_pi_eq_iff]
      exact ⟨-k, by push_cast; rw [hk]; ring⟩
  obtain ⟨y, hy, hyk⟩ : ∃ y ∈ Ico (|x| - 1) (|x| + 1), ∃ k : ℤ, y = α / π + 1 / 2 + 2 * k := by
    refine ⟨toIcoMod (two_pos (α := ℝ)) (|x| - 1) (α / π + 1 / 2), ?_,
      -toIcoDiv (two_pos (α := ℝ)) (|x| - 1) (α / π + 1 / 2), ?_⟩
    · have := toIcoMod_mem_Ico (two_pos (α := ℝ)) (|x| - 1) (α / π + 1 / 2)
      exact ⟨this.1, by linarith [this.2]⟩
    · rw [toIcoMod]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have hax : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2.le⟩
  rcases le_or_gt y (1 - |x|) with hle | hgt
  · refine ⟨⟨x, y⟩, ?_, Or.inl (hb y hyk)⟩
    show |x| + |y| ≤ 1
    have : |y| ≤ 1 - |x| := abs_le.2 ⟨by linarith [hy.1], hle⟩
    linarith
  · have hglide : ∀ d : ℤ, d = 0 ∨ d = -1 →
        torusPoint (⟨x + 1 + 2 * d, 1 - y⟩ : ℂ) = (a.1⁻¹, -a.2) := fun d _ => by
      rw [← hb y hyk, torusPoint_glide_iff]
      exact ⟨⟨d, rfl⟩, ⟨0, by simp⟩⟩
    have hy' : |1 - y| ≤ |x| := abs_le.2 ⟨by linarith [hy.2], by linarith⟩
    rcases le_total x 0 with h | h
    · refine ⟨_, ?_, Or.inr (hglide 0 (Or.inl rfl))⟩
      rw [abs_of_nonpos h] at hy'
      show |x + 1 + 2 * ((0 : ℤ) : ℝ)| + |1 - y| ≤ 1
      rw [Int.cast_zero, abs_of_nonneg (by linarith [hx.1])]
      linarith
    · refine ⟨_, ?_, Or.inr (hglide (-1) (Or.inr rfl))⟩
      rw [abs_of_nonneg h] at hy'
      show |x + 1 + 2 * ((-1 : ℤ) : ℝ)| + |1 - y| ≤ 1
      rw [Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith [hx.2])]
      linarith

theorem crosscap_corner (k : ℕ) {c c' : closedBall (0 : ℂ) 1} (hc : (c : ℂ) = Complex.I ^ k)
    (hc' : (c' : ℂ) = Complex.I ^ (k + 1)) (hk : k ≤ 2) : EqvGen (CrosscapRel 2) c c' := by
  have hI : ∀ m : ℕ, Complex.I ^ m = ((Circle.exp (π * m / 2) : Circle) : ℂ) := fun m => by
    rw [Circle.coe_exp, show ((π * m / 2 : ℝ) : ℂ) * Complex.I =
      m * ((π / 2 : ℝ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
    simp [Complex.exp_pi_div_two_mul_I]
  refine EqvGen.rel _ _ ?_
  interval_cases k
  · exact ⟨0, 0, by simp, by rw [hc, hI]; norm_num, by rw [hc', hI]; norm_num⟩
  · exact ⟨0, 1, by simp, by rw [hc, hI]; norm_num, by rw [hc', hI]; norm_num⟩
  · exact ⟨1, 0, by simp, by rw [hc, hI]; norm_num, by rw [hc', hI]; norm_num⟩

/-- A point of the rim in the first or third quadrant is on an arc with an even number. -/
theorem crosscap_side {z z' : closedBall (0 : ℂ) 1} (hn : ‖(z : ℂ)‖ = 1)
    (hq : 0 ≤ (z : ℂ).re * (z : ℂ).im) (hz' : (z' : ℂ) = Complex.I * z) :
    EqvGen (CrosscapRel 2) z z' := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hn⟩
  obtain ⟨θ, hθ, hθe⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos θ₀
  have hzθ : (z : ℂ) = Circle.exp θ := by rw [← hθe, hθ₀]
  have hre : (z : ℂ).re = cos θ := by rw [hzθ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (z : ℂ).im = sin θ := by rw [hzθ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [hre, him] at hq
  have hsin2 : 0 ≤ sin (2 * θ) := by rw [sin_two_mul]; nlinarith
  have hturn : ∀ t : ℝ, ((Circle.exp (t + π / 2) : Circle) : ℂ) = Complex.I * Circle.exp t :=
    fun t => by
      rw [Circle.exp_add, Circle.coe_mul, mul_comm]
      simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin 2, π * ((j : ℕ) : ℝ) ≤ θ ∧
      θ ≤ π * ((j : ℕ) : ℝ) + π / 2 := by
    have h2 : ∀ t, 0 ≤ t → t < 2 * π → 0 ≤ sin t → t ≤ π := fun t h0 h1 hs => by
      by_contra hlt
      push Not at hlt
      have := sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * π) (by linarith) (by linarith)
      rw [sin_sub_two_pi] at this
      linarith
    rcases lt_or_ge θ π with hlt | hge
    · exact ⟨0, by simpa using hθ.1, by
        have := h2 (2 * θ) (by linarith [hθ.1]) (by linarith) hsin2
        simp; linarith⟩
    · exact ⟨1, by simpa using hge, by
        have := h2 (2 * θ - 2 * π) (by linarith) (by linarith [hθ.2])
          (by rwa [sin_sub_two_pi])
        simp; linarith⟩
  refine EqvGen.rel _ _ ⟨j, 2 * θ / π - 2 * (j : ℕ), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ pi_pos]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]
    linarith
  · rw [hzθ]
    congr 2
    push_cast
    field_simp
    ring
  · rw [hz', hzθ, ← hturn]
    congr 2
    push_cast
    field_simp
    ring

end KleinDiamond

open KleinDiamond

/-- **Two crosscaps.** A Hausdorff space onto which the torus maps with the orbits of
`(u, v) ↦ (u⁻¹, -v)` as fibres is the closed non-orientable surface of genus two. -/
theorem isNonorientableOfGenus_two_of_glide {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Circle × Circle → Y} (hq : IsQuotientMap q)
    (hker : ∀ a b, q a = q b ↔ b = a ∨ b = (a.1⁻¹, -a.2)) : IsNonorientableOfGenus Y 2 := by
  have hdisc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : closedBall (0 : ℂ) 1 → Y := fun z => q (torusPoint (toDiamond z))
  have hf : Continuous f := by
    have h : Continuous torusPoint := by
      unfold torusPoint
      fun_prop
    exact hq.continuous.comp (h.comp (continuous_toDiamond.comp continuous_subtype_val))
  have htaxi : ∀ z : closedBall (0 : ℂ) 1, taxi (toDiamond z) ≤ 1 := fun z =>
    (taxi_toDiamond z).le.trans (mem_closedBall_zero_iff.1 z.2)
  refine ⟨two_pos, f, hf.isClosedMap.isQuotientMap hf fun y => ?_, fun z w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hq.surjective y
    obtain ⟨w, hw, he⟩ := exists_torusPoint a
    obtain ⟨z, hz, rfl⟩ := exists_toDiamond_eq w
    refine ⟨⟨z, mem_closedBall_zero_iff.2 (hz.trans_le hw)⟩, ?_⟩
    show q (torusPoint (toDiamond z)) = q a
    rcases he with he | he
    · rw [he]
    · rw [he]
      exact ((hker _ _).2 (Or.inr rfl)).symm
  · have hcorner : ∀ (x : closedBall (0 : ℂ) 1) (k : ℕ), toDiamond x = Complex.I ^ k →
        EqvGen (CrosscapRel 2) ⟨1, by simp⟩ x := fun x k hk => by
      have hk' : ∀ m : ℕ, toDiamond (Complex.I ^ m) = Complex.I ^ m := fun m => by
        induction m with
        | zero => simp [toDiamond, taxi]
        | succ m ih => rw [pow_succ', toDiamond_mul_I, ih]
      have hx : (x : ℂ) = Complex.I ^ (k % 4) := by
        rw [← Complex.I_pow_eq_pow_mod]
        exact toDiamond_injective (hk.trans (hk' k).symm)
      let c : ℕ → closedBall (0 : ℂ) 1 := fun m => ⟨Complex.I ^ m, by simp⟩
      have step : ∀ m ≤ 2, EqvGen (CrosscapRel 2) (c m) (c (m + 1)) := fun m hm =>
        crosscap_corner m rfl rfl hm
      have all : ∀ m ≤ 3, EqvGen (CrosscapRel 2) (c 0) (c m) := fun m hm => by
        induction m with
        | zero => exact EqvGen.refl _
        | succ m ih => exact EqvGen.trans _ _ _ (ih (by omega)) (step m (by omega))
      have e0 : c 0 = ⟨1, by simp⟩ := Subtype.ext (pow_zero _)
      rw [show x = c (k % 4) from Subtype.ext hx, ← e0]
      exact all _ (by omega)
    rcases (hker _ _).1 h with he | he
    · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := torusPoint_eq_iff.1 he
      rcases eq_or_corners (htaxi z) (htaxi w) hm hn with he' | ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩
      · rw [Subtype.ext (toDiamond_injective he')]
        exact EqvGen.refl _
      · exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (hcorner z k hk)) (hcorner w k' hk')
    · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := torusPoint_glide_iff.1 he
      obtain ⟨hz1, hw1, hcase⟩ := glide_sides (htaxi z) (htaxi w) hm hn
      rw [taxi_toDiamond] at hz1 hw1
      have hq' : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 →
          0 ≤ (toDiamond x).re * (toDiamond x).im → 0 ≤ (x : ℂ).re * (x : ℂ).im := fun x hx hp => by
        have hpos : 0 < ‖(x : ℂ)‖ / taxi x :=
          div_pos (by rw [hx]; norm_num) ((by rw [hx]; norm_num : (0 : ℝ) < ‖(x : ℂ)‖).trans_le
            (norm_le_taxi _))
        simp only [toDiamond, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hp
        have hp' : 0 ≤ (‖(x : ℂ)‖ / taxi x) ^ 2 * ((x : ℂ).re * (x : ℂ).im) := by
          linarith [hp]
        exact nonneg_of_mul_nonneg_right hp' (by positivity)
      rcases hcase with ⟨hI, hp⟩ | ⟨hI, hp⟩
      · exact crosscap_side hz1 (hq' z hz1 hp)
          (toDiamond_injective (hI.trans (toDiamond_mul_I _).symm))
      · exact EqvGen.symm _ _ (crosscap_side hw1 (hq' w hw1 hp)
          (toDiamond_injective (hI.trans (toDiamond_mul_I _).symm)))
  · induction h with
    | rel a b hab =>
      obtain ⟨j, s, hs, ha, hb⟩ := hab
      have hab' : (b : ℂ) = Complex.I * (a : ℂ) := by
        rw [ha, hb, show π * (2 * (j : ℕ) + 1 + s) / ((2 : ℕ) : ℝ) =
          π * (2 * (j : ℕ) + s) / ((2 : ℕ) : ℝ) + π / 2 by push_cast; ring, Circle.exp_add,
          Circle.coe_mul, mul_comm]
        simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
      refine (hker _ _).2 (Or.inr ?_)
      rw [torusPoint_glide_iff, hab', toDiamond_mul_I]
      have hn : ‖(a : ℂ)‖ = 1 := by rw [ha, Circle.norm_coe]
      set θ : ℝ := π * (2 * (j : ℕ) + s) / ((2 : ℕ) : ℝ) with hθ
      have hre : (a : ℂ).re = cos θ := by rw [ha, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have him : (a : ℂ).im = sin θ := by rw [ha, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      have ht := taxi_toDiamond (a : ℂ)
      rw [hn, taxi, toDiamond, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at ht
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, zero_add, toDiamond, Complex.ofReal_re, Complex.ofReal_im]
      set k : ℝ := ‖(a : ℂ)‖ / taxi (a : ℂ)
      have hk : 0 ≤ k := div_nonneg (norm_nonneg _) ((norm_nonneg _).trans (norm_le_taxi _))
      rw [abs_mul, abs_mul, abs_of_nonneg hk, hre, him] at ht
      rw [hre, him]
      fin_cases j
      · have h1 : 0 ≤ θ ∧ θ ≤ π / 2 := by
          constructor <;> rw [hθ] <;> simp <;> nlinarith [hs.1, hs.2, pi_pos]
        rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [h1.1, pi_pos], h1.2⟩),
          abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith [h1.2, pi_pos]))] at ht
        exact ⟨⟨-1, by push_cast; linarith⟩, ⟨0, by push_cast; linarith⟩⟩
      · have h1 : π ≤ θ ∧ θ ≤ π + π / 2 := by
          constructor <;> simp [hθ] <;> nlinarith [hs.1, hs.2, pi_pos]
        rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) h1.2),
          abs_of_nonpos (by
            have := sin_nonneg_of_nonneg_of_le_pi (x := θ - π) (by linarith)
              (by linarith [pi_pos])
            rw [sin_sub_pi] at this
            linarith)] at ht
        exact ⟨⟨0, by push_cast; linarith⟩, ⟨-1, by push_cast; linarith⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Surface

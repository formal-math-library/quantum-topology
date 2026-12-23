/-
The half-angle of a closed plane curve with a small loop inside a big loop.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The half-angle of a curve which winds twice around a point

Let `(x, y)` be a smooth closed plane curve of period `1` which turns counterclockwise about the
point `X = (0, y₀)` and crosses the vertical line through `X` exactly four times in a period:
below `X` at the parameters `0` and `1 / 2`, above `X` at two parameters `ta`, `tb` in between.
The curve then winds twice around `X`, and it is written
`X + ρ (sin 2α, -cos 2α)` with a positive radius `ρ` of period `1` and an increasing half-angle
`α` which gains `2π` in a period, with `α 0 = π` and `α (1 / 2) = 2π`: the part `[0, 1 / 2]` of
the curve is `sin α ≤ 0` and the part `[1 / 2, 1]` is `sin α ≥ 0`.

If moreover the first part lies inside the second one as seen from `X`, two parameters in the
same direction from `X` which do not differ by an integer have different radii unless they are
the two parameters `0`, `1 / 2` (up to integers) of the point below `X`, where `cos α` takes the
values `-1` and `1`.

## Main results

* `Skein.TwicePuncturedDisc.add_pi_of_cos_ne_zero`: an increasing angle gains `π` between two
  consecutive zeros of its cosine.
* `Skein.TwicePuncturedDisc.exists_doubleAngle`: the half-angle and the radius of a curve which
  winds twice, with the comparison of the radii in opposite half-directions and the
  description of the double points.
-/

open scoped ContDiff
open Real Set

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- A continuous increasing function whose cosine vanishes at `a < b` and nowhere in between
gains exactly `π` from `a` to `b`. -/
theorem add_pi_of_cos_ne_zero {φ : ℝ → ℝ} (hφ : Continuous φ) (hmono : StrictMono φ) {a b : ℝ}
    (hab : a < b) (ha : cos (φ a) = 0) (hb : cos (φ b) = 0)
    (h : ∀ t ∈ Ioo a b, cos (φ t) ≠ 0) : φ b = φ a + π := by
  obtain ⟨m, hm⟩ := cos_eq_zero_iff.1 ha
  obtain ⟨n, hn⟩ := cos_eq_zero_iff.1 hb
  have hlt : φ a < φ b := hmono hab
  have hmn : m < n := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast hcon
    rw [hm, hn] at hlt
    nlinarith [pi_pos]
  have hn1 : n ≤ m + 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have h2 : (m : ℝ) + 2 ≤ n := by exact_mod_cast (show m + 2 ≤ n by omega)
    obtain ⟨s, hs, hsφ⟩ := intermediate_value_Ioo hab.le hφ.continuousOn
      (show φ a + π ∈ Ioo (φ a) (φ b) from
        ⟨by linarith [pi_pos], by rw [hm, hn]; nlinarith [pi_pos]⟩)
    exact h s hs (by rw [hsφ, cos_add_pi, ha, neg_zero])
  have hnm : n = m + 1 := by omega
  rw [hm, hn, hnm]
  push_cast
  ring

/-- **The half-angle of a curve which crosses a line four times.**  Let `(x, y)` be a smooth
closed plane curve of period `1` which turns counterclockwise about the point `X = (0, y₀)`, and
suppose that `x` is positive on `(0, ta)` and `(1 / 2, tb)` and negative on `(ta, 1 / 2)` and
`(tb, 1)`.  Then the curve winds twice around `X`: it is `X + ρ (sin 2α, -cos 2α)` for a smooth
positive radius `ρ` of period `1` and a smooth increasing half-angle `α` which gains `2π` in a
period, with `α 0 = π` and `α (1 / 2) = 2π`. -/
theorem exists_halfAngle {x y : ℝ → ℝ} {y₀ ta tb : ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hxp : Function.Periodic x 1) (hyp : Function.Periodic y 1)
    (hturn : ∀ t, 0 < x t * deriv y t - (y t - y₀) * deriv x t)
    (hta : 0 < ta) (hta' : ta < 1 / 2) (htb : 1 / 2 < tb) (htb' : tb < 1)
    (hx1 : ∀ t ∈ Ioo 0 ta, 0 < x t) (hx2 : ∀ t ∈ Ioo ta (1 / 2), x t < 0)
    (hx3 : ∀ t ∈ Ioo (1 / 2) tb, 0 < x t) (hx4 : ∀ t ∈ Ioo tb 1, x t < 0) :
    ∃ α α' ρ : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ t, HasDerivAt α (α' t) t) ∧ (∀ t, 0 < α' t) ∧
      (∀ t, α (t + 1) = α t + 2 * π) ∧ α 0 = π ∧ α (1 / 2) = 2 * π ∧
      ContDiff ℝ ∞ ρ ∧ Function.Periodic ρ 1 ∧ (∀ t, 0 < ρ t) ∧
      ∀ t, x t = ρ t * sin (2 * α t) ∧ y t = y₀ - ρ t * cos (2 * α t) := by
  -- the curve seen from `X`
  set Y : ℝ → ℝ := fun t => y t - y₀ with hYdef
  have hY : ContDiff ℝ ∞ Y := hy.sub contDiff_const
  have hYp : Function.Periodic Y 1 := fun t => by simp only [hYdef, hyp t]
  have hdY : ∀ t, deriv Y t = deriv y t := fun t => by
    simp only [hYdef]
    rw [deriv_sub_const]
  have hN : ∀ t, 0 < x t ^ 2 + Y t ^ 2 := fun t => by
    by_contra hcon
    have h0 : x t ^ 2 + Y t ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    have h1 : x t = 0 := by nlinarith [sq_nonneg (x t), sq_nonneg (Y t)]
    have h2 : Y t = 0 := by nlinarith [sq_nonneg (x t), sq_nonneg (Y t)]
    have h3 := hturn t
    simp only [hYdef] at h2
    rw [h1, h2] at h3
    simp at h3
  obtain ⟨φ, k, hφs, hφd, hφk, hpol⟩ := exists_angle_of_periodic hx hY hxp hYp hN
  have hφpos : ∀ t, 0 < (x t * deriv Y t - Y t * deriv x t) / (x t ^ 2 + Y t ^ 2) := fun t =>
    div_pos (by rw [hdY t]; exact hturn t) (hN t)
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(hφd t).deriv]
    exact hφpos t
  -- the radius
  set ρ : ℝ → ℝ := fun t => √(x t ^ 2 + Y t ^ 2) with hρdef
  have hρpos : ∀ t, 0 < ρ t := fun t => Real.sqrt_pos.2 (hN t)
  have hρs : ContDiff ℝ ∞ ρ :=
    ((hx.pow 2).add (hY.pow 2)).sqrt fun t => (hN t).ne'
  have hρp : Function.Periodic ρ 1 := fun t => by simp only [hρdef, hxp t, hYp t]
  have hxρ : ∀ t, x t = ρ t * cos (φ t) := fun t => (hpol t).1
  have hYρ : ∀ t, Y t = ρ t * sin (φ t) := fun t => (hpol t).2
  -- the sign of `cos φ` is the sign of `x`
  have hcos_pos : ∀ t, 0 < x t → 0 < cos (φ t) := fun t h => by
    rw [hxρ t] at h
    exact (mul_pos_iff_of_pos_left (hρpos t)).1 h
  have hcos_neg : ∀ t, x t < 0 → cos (φ t) < 0 := fun t h => by
    rw [hxρ t] at h
    by_contra hcon
    exact absurd h (not_lt.2 (mul_nonneg (hρpos t).le (not_lt.1 hcon)))
  have hcos_zero : ∀ t, x t = 0 → cos (φ t) = 0 := fun t h => by
    rw [hxρ t] at h
    exact (mul_eq_zero.1 h).resolve_left (hρpos t).ne'
  -- `x` vanishes at the four crossings of the vertical line
  have hxc : Continuous x := hx.continuous
  have h1c : ∀ t ∈ Icc 0 ta, 0 ≤ x t := fun t ht =>
    le_on_closure (f := fun _ => (0 : ℝ)) (g := x) (s := Ioo 0 ta)
      (fun s hs => (hx1 s hs).le) continuousOn_const hxc.continuousOn
      (show t ∈ closure (Ioo 0 ta) by rw [closure_Ioo hta.ne]; exact ht)
  have h2c : ∀ t ∈ Icc ta (1 / 2), x t ≤ 0 := fun t ht =>
    le_on_closure (f := x) (g := fun _ => (0 : ℝ)) (s := Ioo ta (1 / 2))
      (fun s hs => (hx2 s hs).le) hxc.continuousOn continuousOn_const
      (show t ∈ closure (Ioo ta (1 / 2)) by rw [closure_Ioo hta'.ne]; exact ht)
  have h3c : ∀ t ∈ Icc (1 / 2) tb, 0 ≤ x t := fun t ht =>
    le_on_closure (f := fun _ => (0 : ℝ)) (g := x) (s := Ioo (1 / 2) tb)
      (fun s hs => (hx3 s hs).le) continuousOn_const hxc.continuousOn
      (show t ∈ closure (Ioo (1 / 2) tb) by rw [closure_Ioo htb.ne]; exact ht)
  have h4c : ∀ t ∈ Icc tb 1, x t ≤ 0 := fun t ht =>
    le_on_closure (f := x) (g := fun _ => (0 : ℝ)) (s := Ioo tb 1)
      (fun s hs => (hx4 s hs).le) hxc.continuousOn continuousOn_const
      (show t ∈ closure (Ioo tb 1) by rw [closure_Ioo htb'.ne]; exact ht)
  have hx_one : x 1 = x 0 := by
    have := hxp 0
    rwa [zero_add] at this
  have hx0 : x 0 = 0 :=
    le_antisymm (by rw [← hx_one]; exact h4c 1 ⟨htb'.le, le_rfl⟩) (h1c 0 ⟨le_rfl, hta.le⟩)
  have hxa : x ta = 0 := le_antisymm (h2c ta ⟨le_rfl, hta'.le⟩) (h1c ta ⟨hta.le, le_rfl⟩)
  have hxh : x (1 / 2) = 0 :=
    le_antisymm (h2c (1 / 2) ⟨hta'.le, le_rfl⟩) (h3c (1 / 2) ⟨le_rfl, htb.le⟩)
  have hxb : x tb = 0 := le_antisymm (h4c tb ⟨le_rfl, htb'.le⟩) (h3c tb ⟨htb.le, le_rfl⟩)
  have hx1' : x 1 = 0 := hx_one.trans hx0
  -- each of the four arcs gains `π`
  have hφc : Continuous φ := hφs.continuous
  have g1 : φ ta = φ 0 + π := add_pi_of_cos_ne_zero hφc hmono hta (hcos_zero 0 hx0)
    (hcos_zero ta hxa) fun t ht => (hcos_pos t (hx1 t ht)).ne'
  have g2 : φ (1 / 2) = φ ta + π := add_pi_of_cos_ne_zero hφc hmono hta' (hcos_zero ta hxa)
    (hcos_zero _ hxh) fun t ht => (hcos_neg t (hx2 t ht)).ne
  have g3 : φ tb = φ (1 / 2) + π := add_pi_of_cos_ne_zero hφc hmono htb (hcos_zero _ hxh)
    (hcos_zero tb hxb) fun t ht => (hcos_pos t (hx3 t ht)).ne'
  have g4 : φ 1 = φ tb + π := add_pi_of_cos_ne_zero hφc hmono htb' (hcos_zero tb hxb)
    (hcos_zero 1 hx1') fun t ht => (hcos_neg t (hx4 t ht)).ne
  have hk : (k : ℝ) = 2 := by
    have h1 := hφk 0
    rw [zero_add] at h1
    have h2 : 2 * π * (k : ℝ) = 2 * π * 2 := by linarith
    exact mul_left_cancel₀ (by positivity) h2
  have hφ1 : ∀ t, φ (t + 1) = φ t + 4 * π := fun t => by
    rw [hφk t, hk]
    ring
  -- the direction at the parameter `0` is straight down
  have hc0 : cos (φ 0) = 0 := hcos_zero 0 hx0
  have hs0 : sin (φ 0) = -1 := by
    have h1 := sin_sq_add_cos_sq (φ 0)
    rw [hc0] at h1
    have h2 : sin (φ 0) < 0 := by
      -- at the middle of the first arc the cosine is positive
      have hm : ta / 2 ∈ Ioo 0 ta := ⟨by linarith, by linarith⟩
      have h3 := hcos_pos _ (hx1 _ hm)
      have h4 : φ 0 < φ (ta / 2) := hmono hm.1
      have h5 : φ (ta / 2) < φ 0 + π := by rw [← g1]; exact hmono hm.2
      have h6 : 0 < sin (φ (ta / 2) - φ 0) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have e : cos (φ (ta / 2)) = -(sin (φ 0) * sin (φ (ta / 2) - φ 0)) := by
        have e' : φ (ta / 2) = φ 0 + (φ (ta / 2) - φ 0) := by ring
        rw [e', cos_add, hc0, ← e']
        ring
      rw [e] at h3
      by_contra hcon
      exact absurd h3 (not_lt.2 (neg_nonpos.2 (mul_nonneg (not_lt.1 hcon) h6.le)))
    nlinarith
  -- the half-angle
  set α : ℝ → ℝ := fun t => (φ t - φ 0) / 2 + π with hαdef
  have hαs : ContDiff ℝ ∞ α := ((hφs.sub contDiff_const).div_const 2).add contDiff_const
  have hαd : ∀ t, HasDerivAt α
      ((x t * deriv Y t - Y t * deriv x t) / (x t ^ 2 + Y t ^ 2) / 2) t := fun t =>
    (((hφd t).sub_const (φ 0)).div_const 2).add_const π
  have hαpos : ∀ t, 0 < (x t * deriv Y t - Y t * deriv x t) / (x t ^ 2 + Y t ^ 2) / 2 :=
    fun t => half_pos (hφpos t)
  have hαp : ∀ t, α (t + 1) = α t + 2 * π := fun t => by
    simp only [hαdef, hφ1 t]
    ring
  have hα0 : α 0 = π := by simp only [hαdef]; ring
  have hαh : α (1 / 2) = 2 * π := by
    simp only [hαdef, g2, g1]
    ring
  have hsin2 : ∀ t, sin (2 * α t) = cos (φ t) := fun t => by
    have e : 2 * α t = φ t - φ 0 + 2 * π := by simp only [hαdef]; ring
    rw [e, sin_add_two_pi, sin_sub, hc0, hs0]
    ring
  have hcos2 : ∀ t, cos (2 * α t) = -sin (φ t) := fun t => by
    have e : 2 * α t = φ t - φ 0 + 2 * π := by simp only [hαdef]; ring
    rw [e, cos_add_two_pi, cos_sub, hc0, hs0]
    ring
  refine ⟨α, _, ρ, hαs, hαd, hαpos, hαp, hα0, hαh, hρs, hρp, hρpos, fun t => ⟨?_, ?_⟩⟩
  · rw [hsin2 t]
    exact hxρ t
  · have h1 := hYρ t
    simp only [hYdef] at h1
    rw [hcos2 t]
    linarith

section HalfAngle

variable {α ρ : ℝ → ℝ}

/-- An increasing half-angle with `α 0 = π` and `α (1 / 2) = 2π` has negative sine on
`(0, 1 / 2)`. -/
theorem sin_halfAngle_neg (hα : StrictMono α) (hα0 : α 0 = π) (hαh : α (1 / 2) = 2 * π) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : sin (α t) < 0 := by
  have h1 : π < α t := by rw [← hα0]; exact hα ht.1
  have h2 : α t < 2 * π := by rw [← hαh]; exact hα ht.2
  have h3 : 0 < sin (α t - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_sub_pi] at h3
  linarith

/-- An increasing half-angle which gains `2π` in a period, with `α 0 = π` and
`α (1 / 2) = 2π`, has positive sine on `(1 / 2, 1)`. -/
theorem sin_halfAngle_pos (hα : StrictMono α) (hαp : ∀ t, α (t + 1) = α t + 2 * π)
    (hα0 : α 0 = π) (hαh : α (1 / 2) = 2 * π) {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < sin (α t) := by
  have hα1 : α 1 = 3 * π := by
    have := hαp 0
    rw [zero_add, hα0] at this
    linarith
  have h1 : 2 * π < α t := by rw [← hαh]; exact hα ht.1
  have h2 : α t < 3 * π := by rw [← hα1]; exact hα ht.2
  have h3 : 0 < sin (α t - 2 * π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rwa [sin_sub_two_pi] at h3

/-- For an increasing half-angle which gains `2π` in a period, with `α 0 = π` and
`α (1 / 2) = 2π`, every parameter is an integer translate of a parameter `s` of `[0, 1)`, and
`s` lies in `(1 / 2, 1)` when the sine of the half-angle is positive, in `(0, 1 / 2)` when it is
negative. -/
theorem exists_halfAngle_reduction (hα : StrictMono α) (hαp : ∀ t, α (t + 1) = α t + 2 * π)
    (hα0 : α 0 = π) (hαh : α (1 / 2) = 2 * π) (t : ℝ) :
    ∃ (s : ℝ) (m : ℤ), t = s + m ∧ sin (α s) = sin (α t) ∧ cos (α s) = cos (α t) ∧
      (0 < sin (α t) → s ∈ Ioo (1 / 2 : ℝ) 1) ∧ (sin (α t) < 0 → s ∈ Ioo (0 : ℝ) (1 / 2)) := by
  have hαk : ∀ (t : ℝ) (m : ℤ), α (t + m) = α t + 2 * π * m := angle_add_int hαp
  have hα1 : α 1 = 3 * π := by
    have := hαp 0
    rw [zero_add, hα0] at this
    linarith
  have ht := Int.fract_add_floor t
  have hs0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hs1 : Int.fract t < 1 := Int.fract_lt_one t
  generalize Int.fract t = s at ht hs0 hs1
  have e1 : sin (α s) = sin (α t) := by
    rw [← ht, hαk s, show α s + 2 * π * ⌊t⌋ = α s + ⌊t⌋ * (2 * π) by ring,
      sin_add_int_mul_two_pi]
  have e2 : cos (α s) = cos (α t) := by
    rw [← ht, hαk s, show α s + 2 * π * ⌊t⌋ = α s + ⌊t⌋ * (2 * π) by ring,
      cos_add_int_mul_two_pi]
  refine ⟨s, ⌊t⌋, ht.symm, e1, e2, fun hpos => ⟨?_, hs1⟩, fun hneg => ⟨?_, ?_⟩⟩
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : π ≤ α s := by rw [← hα0]; exact hα.monotone hs0
    have h2 : α s ≤ 2 * π := by rw [← hαh]; exact hα.monotone hcon
    have h3 : 0 ≤ sin (α s - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at h3
    linarith
  · rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← e1, ← h0, hα0, sin_pi] at hneg
      exact absurd hneg (lt_irrefl _)
    · exact h0
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : 2 * π ≤ α s := by rw [← hαh]; exact hα.monotone hcon
    have h2 : α s ≤ 3 * π := by rw [← hα1]; exact hα.monotone hs1.le
    have h3 : 0 ≤ sin (α s - 2 * π) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub_two_pi] at h3
    linarith

/-- **The small loop inside the big loop, in terms of the half-angle.**  Let the closed curve
`(x, y) = X + ρ (sin 2α, -cos 2α)` about `X = (0, y₀)` have an increasing half-angle which gains
`2π` in a period, with `α 0 = π` and `α (1 / 2) = 2π`, and suppose that the part `(0, 1 / 2)` of
the curve lies inside the part `(1 / 2, 1)` as seen from `X`.  Whenever `sin α` is positive at a
parameter and `(cos α, sin α)` is opposite at a second one, the radius is smaller at the second
one. -/
theorem radius_lt_of_halfAngle {x y : ℝ → ℝ} {y₀ : ℝ} (hα : StrictMono α)
    (hαp : ∀ t, α (t + 1) = α t + 2 * π) (hα0 : α 0 = π) (hαh : α (1 / 2) = 2 * π)
    (hρp : Function.Periodic ρ 1) (hρpos : ∀ t, 0 < ρ t)
    (hform : ∀ t, x t = ρ t * sin (2 * α t) ∧ y t = y₀ - ρ t * cos (2 * α t))
    (hin : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ t' ∈ Ioo (1 / 2 : ℝ) 1, ∀ r, 0 < r → x t' = r * x t →
      y t' - y₀ = r * (y t - y₀) → 1 < r)
    {t t' : ℝ} (hpos : 0 < sin (α t)) (hs : sin (α t') = -sin (α t))
    (hc : cos (α t') = -cos (α t)) : ρ t' < ρ t := by
  obtain ⟨s, m, ht, e1, e2, hsm, -⟩ := exists_halfAngle_reduction hα hαp hα0 hαh t
  obtain ⟨s', m', ht', e3, e4, -, hs'm⟩ := exists_halfAngle_reduction hα hαp hα0 hαh t'
  have hρk : ∀ (t : ℝ) (m : ℤ), ρ (t + m) = ρ t := fun t m => by
    have h := hρp.int_mul m t
    rwa [mul_one] at h
  have e5 : ρ t = ρ s := by rw [ht, hρk]
  have e6 : ρ t' = ρ s' := by rw [ht', hρk]
  have hr := hρpos s
  have hr' := hρpos s'
  have hs2 : sin (2 * α s) = sin (2 * α s') := by
    rw [sin_two_mul, sin_two_mul, e1, e2, e3, e4, hs, hc]
    ring
  have hc2 : cos (2 * α s) = cos (2 * α s') := by
    rw [cos_two_mul, cos_two_mul, e2, e4, hc]
    ring
  have key := hin s' (hs'm (by rw [hs]; linarith)) s (hsm hpos) (ρ s / ρ s') (div_pos hr hr')
    (by
      rw [(hform s).1, (hform s').1, hs2]
      field_simp)
    (by
      rw [(hform s).2, (hform s').2, hc2]
      field_simp
      ring)
  rw [e5, e6]
  exact (one_lt_div hr').1 key

/-- **The double points of a curve which winds twice.**  Let the closed curve
`(x, y) = X + ρ (sin 2α, -cos 2α)` have an increasing half-angle which gains `2π` in a period
and a positive radius, the radius being smaller at the second of two parameters whenever
`sin α` is positive at the first one and `(cos α, sin α)` is opposite at the second one.  Then
two parameters with the same point differ by an integer, or `cos α` is `-1` at one of them and
`1` at the other. -/
theorem eq_add_int_or_cos_halfAngle_eq {x y : ℝ → ℝ} {y₀ : ℝ} (hα : StrictMono α)
    (hαp : ∀ t, α (t + 1) = α t + 2 * π) (hρpos : ∀ t, 0 < ρ t)
    (hform : ∀ t, x t = ρ t * sin (2 * α t) ∧ y t = y₀ - ρ t * cos (2 * α t))
    (hin : ∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
      ρ t' < ρ t)
    {t t' : ℝ} (hxe : x t = x t') (hye : y t = y t') :
    (∃ k : ℤ, t' = t + k) ∨ (cos (α t) = -1 ∧ cos (α t') = 1) ∨
      (cos (α t) = 1 ∧ cos (α t') = -1) := by
  have hαk : ∀ (t : ℝ) (m : ℤ), α (t + m) = α t + 2 * π * m := angle_add_int hαp
  have hr := hρpos t
  have hr' := hρpos t'
  have h1 := sin_sq_add_cos_sq (2 * α t)
  have h1' := sin_sq_add_cos_sq (2 * α t')
  have hρe : ρ t = ρ t' := by
    have h2 : ρ t ^ 2 = ρ t' ^ 2 := by
      have e : ρ t ^ 2 = x t ^ 2 + (y t - y₀) ^ 2 := by
        rw [(hform t).1, (hform t).2]
        linear_combination -(ρ t ^ 2) * h1
      have e' : ρ t' ^ 2 = x t' ^ 2 + (y t' - y₀) ^ 2 := by
        rw [(hform t').1, (hform t').2]
        linear_combination -(ρ t' ^ 2) * h1'
      rw [e, e', hxe, hye]
    exact (pow_left_inj₀ hr.le hr'.le (by norm_num)).1 h2
  have hs2 : sin (2 * α t) = sin (2 * α t') := by
    have h2 := (hform t).1
    rw [hxe, (hform t').1, hρe] at h2
    exact (mul_left_cancel₀ hr'.ne' h2).symm
  have hc2 : cos (2 * α t) = cos (2 * α t') := by
    have h2 := (hform t).2
    rw [hye, (hform t').2, hρe] at h2
    exact (mul_left_cancel₀ hr'.ne' (by linarith)).symm
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc2 hs2)
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  · refine Or.inl ⟨-j, hα.injective ?_⟩
    rw [hαk t (-j)]
    push_cast at hm ⊢
    linarith
  · right
    have e : α t' = α t - π + (-j : ℤ) * (2 * π) := by
      push_cast at hm ⊢
      linarith
    have hs : sin (α t') = -sin (α t) := by rw [e, sin_add_int_mul_two_pi, sin_sub_pi]
    have hc : cos (α t') = -cos (α t) := by rw [e, cos_add_int_mul_two_pi, cos_sub_pi]
    rcases lt_trichotomy (sin (α t)) 0 with hneg | hzero | hpos
    · exfalso
      have := hin t' t (by linarith) (by linarith) (by linarith)
      linarith
    · have h3 := sin_sq_add_cos_sq (α t)
      rw [hzero] at h3
      have h4 : (cos (α t) - 1) * (cos (α t) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h4 with h | h
      · have h5 : cos (α t) = 1 := by linarith
        exact Or.inr ⟨h5, by rw [hc, h5]⟩
      · have h5 : cos (α t) = -1 := by linarith
        exact Or.inl ⟨h5, by rw [hc, h5, neg_neg]⟩
    · exfalso
      have := hin t t' hpos hs hc
      linarith

end HalfAngle

/-- **The half-angle of a curve with a small loop inside a big loop.**  Let `(x, y)` be a smooth
closed plane curve of period `1` which turns counterclockwise about the point `X = (0, y₀)`.
Suppose that `x` is positive on `(0, ta)` and `(1 / 2, tb)` and negative on `(ta, 1 / 2)` and
`(tb, 1)`, and that the part `(0, 1 / 2)` of the curve lies inside the part `(1 / 2, 1)` as seen
from `X`.  Then the curve is `X + ρ (sin 2α, -cos 2α)` for a smooth positive radius `ρ` of
period `1` and a smooth increasing half-angle `α` which gains `2π` in a period, with `α 0 = π`
and `α (1 / 2) = 2π`, so that `sin α` is negative on `(0, 1 / 2)` and positive on `(1 / 2, 1)`.
Whenever `sin α` is positive at a parameter and `(cos α, sin α)` is opposite at a second one,
the radius is smaller at the second one; and two parameters with the same point differ by an
integer, or are the two parameters of the double point below `X`, where `cos α` is `-1` and
`1`. -/
theorem exists_doubleAngle {x y : ℝ → ℝ} {y₀ ta tb : ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hxp : Function.Periodic x 1) (hyp : Function.Periodic y 1)
    (hturn : ∀ t, 0 < x t * deriv y t - (y t - y₀) * deriv x t)
    (hta : 0 < ta) (hta' : ta < 1 / 2) (htb : 1 / 2 < tb) (htb' : tb < 1)
    (hx1 : ∀ t ∈ Ioo 0 ta, 0 < x t) (hx2 : ∀ t ∈ Ioo ta (1 / 2), x t < 0)
    (hx3 : ∀ t ∈ Ioo (1 / 2) tb, 0 < x t) (hx4 : ∀ t ∈ Ioo tb 1, x t < 0)
    (hin : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ t' ∈ Ioo (1 / 2 : ℝ) 1, ∀ r, 0 < r → x t' = r * x t →
      y t' - y₀ = r * (y t - y₀) → 1 < r) :
    ∃ α α' ρ : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ t, HasDerivAt α (α' t) t) ∧ (∀ t, 0 < α' t) ∧
      (∀ t, α (t + 1) = α t + 2 * π) ∧ α 0 = π ∧ α (1 / 2) = 2 * π ∧
      ContDiff ℝ ∞ ρ ∧ Function.Periodic ρ 1 ∧ (∀ t, 0 < ρ t) ∧
      (∀ t, x t = ρ t * sin (2 * α t) ∧ y t = y₀ - ρ t * cos (2 * α t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1 / 2), sin (α t) < 0) ∧ (∀ t ∈ Ioo (1 / 2 : ℝ) 1, 0 < sin (α t)) ∧
      (∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
        ρ t' < ρ t) ∧
      ∀ t t', x t = x t' → y t = y t' → (∃ k : ℤ, t' = t + k) ∨
        (cos (α t) = -1 ∧ cos (α t') = 1) ∨ (cos (α t) = 1 ∧ cos (α t') = -1) := by
  obtain ⟨α, α', ρ, hαs, hαd, hαpos, hαp, hα0, hαh, hρs, hρp, hρpos, hform⟩ :=
    exists_halfAngle hx hy hxp hyp hturn hta hta' htb htb' hx1 hx2 hx3 hx4
  have hmono : StrictMono α := strictMono_of_deriv_pos fun t => by
    rw [(hαd t).deriv]
    exact hαpos t
  have hin₀ : ∀ t t', 0 < sin (α t) → sin (α t') = -sin (α t) → cos (α t') = -cos (α t) →
      ρ t' < ρ t := fun t t' =>
    radius_lt_of_halfAngle hmono hαp hα0 hαh hρp hρpos hform hin
  exact ⟨α, α', ρ, hαs, hαd, hαpos, hαp, hα0, hαh, hρs, hρp, hρpos, hform,
    fun t ht => sin_halfAngle_neg hmono hα0 hαh ht,
    fun t ht => sin_halfAngle_pos hmono hαp hα0 hαh ht, hin₀,
    fun t t' => eq_add_int_or_cos_halfAngle_eq hmono hαp hρpos hform hin₀⟩

end Skein.TwicePuncturedDisc

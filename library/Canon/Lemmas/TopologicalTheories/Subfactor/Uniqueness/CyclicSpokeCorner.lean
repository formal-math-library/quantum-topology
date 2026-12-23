import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleCorner
import Mathlib.Tactic.FieldSimp

/-!
# The corner of the square of the spoke `3333` with one pair of duals and its forked dual graph

After a gauge the corner at the fork has rows for the three arms of the spoke and columns of
weights `P - 1`, `P + 1`, `P`. The row of the self-dual arm is forced by the triangle inequality,
then the entries of the two other rows are conjugate to one another and linear in one phase.

## Main results

* `FarTopology.Subfactor.cyclic_spoke_corner`: the classification.
-/

open scoped ComplexConjugate

namespace FarTopology.Subfactor

/-- Two phases with a real sum other than zero are conjugate. -/
private theorem eq_conj_of_add_eq {u v : ℂ} {r : ℝ} (hr : r ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : u + v = r) : v = conj u := by
  have nu : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have nv : v * conj v = 1 := by rw [Complex.mul_conj', hv]; norm_num
  have h' : conj u + conj v = r := by
    rw [← map_add, h, Complex.conj_ofReal]
  have h1 : (r : ℂ) * (u * v - 1) = 0 := by
    linear_combination -(u * v) * h' + v * nu + u * nv + h
  have huv : u * v = 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hr))
  linear_combination conj u * huv - v * nu

/-- A sum of three vectors of lengths `a`, `b`, `c` that cancels `1` when `1 + a + c = b` has all
of them on the real axis. -/
private theorem eq_of_triangle {u v w : ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : 1 + a + c = b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : 1 + (a : ℂ) * u + b * v + c * w = 0) : u = 1 ∧ v = -1 ∧ w = 1 := by
  have re : ∀ {z : ℂ}, ‖z‖ = 1 → z.re * z.re + z.im * z.im = 1 := fun hz => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  have ru := re hu
  have rv := re hv
  have rw' := re hw
  have lu : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
  have lw : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  have ldot : u.re * w.re + u.im * w.im ≤ 1 := by
    nlinarith [sq_nonneg (u.re - w.re), sq_nonneg (u.im - w.im)]
  have h0 : a * (1 - u.re) + c * (1 - w.re) +
      a * c * (1 - (u.re * w.re + u.im * w.im)) = 0 := by
    linear_combination (-(1 + a * u.re + c * w.re - b * v.re) / 2) * hr +
      (-(a * u.im + c * w.im - b * v.im) / 2) * hi + a ^ 2 / 2 * ru + c ^ 2 / 2 * rw' -
      b ^ 2 / 2 * rv + (1 + a + c + b) / 2 * hab
  have hu0 : 0 ≤ a * (1 - u.re) := mul_nonneg ha.le (by linarith)
  have hw0 : 0 ≤ c * (1 - w.re) := mul_nonneg hc.le (by linarith)
  have hd0 : 0 ≤ a * c * (1 - (u.re * w.re + u.im * w.im)) :=
    mul_nonneg (mul_nonneg ha.le hc.le) (by linarith)
  obtain rfl : u = 1 := by
    have h1 : u.re = 1 := by
      have := (mul_eq_zero.1 (show a * (1 - u.re) = 0 by linarith)).resolve_left ha.ne'
      linarith
    have h2 : u.im = 0 := by rw [h1] at ru; exact mul_self_eq_zero.1 (by linarith)
    exact Complex.ext (by simp [h1]) (by simp [h2])
  obtain rfl : w = 1 := by
    have h1 : w.re = 1 := by
      have := (mul_eq_zero.1 (show c * (1 - w.re) = 0 by linarith)).resolve_left hc.ne'
      linarith
    have h2 : w.im = 0 := by rw [h1] at rw'; exact mul_self_eq_zero.1 (by linarith)
    exact Complex.ext (by simp [h1]) (by simp [h2])
  refine ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb.ne') ?_, rfl⟩
  rw [← hab] at h ⊢
  push_cast at h ⊢
  linear_combination h

/-- **The classification of the corner.** The rows `a e p`, `c f q`, `h k l` have the sum `-1`
with the weights `P - 1`, `P + 1`, `P`, the columns the sum `-1 / P`, and two columns are
orthogonal. -/
theorem cyclic_spoke_corner {a e p c f q h k l : ℂ} {P : ℝ} (hP : 4 < P)
    (hP2 : P ^ 2 = 4 * P + 1) (na : ‖a‖ = 1) (np : ‖p‖ = 1) (nc : ‖c‖ = 1) (nq : ‖q‖ = 1)
    (nh : ‖h‖ = 1) (nk : ‖k‖ = 1) (nl : ‖(P : ℂ) * l‖ = 1)
    (r₀ : 1 + ((P : ℂ) - 1) * a + (P + 1) * e + P * p = 0)
    (r₁ : 1 + ((P : ℂ) - 1) * c + (P + 1) * f + P * q = 0)
    (r₂ : 1 + ((P : ℂ) - 1) * h + (P + 1) * k + P * l = 0)
    (c₀ : a + c + h = -1 / P) (c₂ : p + q + l = -1 / P)
    (o : 1 + a * conj p + c * conj q + h * conj l = 0) :
    (P : ℂ) * (a + conj a) = -(P + 1) ∧ c = conj a ∧ q = conj p ∧ f = conj e ∧ h = 1 ∧ k = -1 ∧
      l = 1 / P ∧ e = (P - 1 + 2 * a) / (P + 1) ∧ p = -1 - (P + 1) / P * a := by
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hP1 : (P : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]; linarith
  have hP2c : (P : ℂ) ^ 2 = 4 * P + 1 := by exact_mod_cast hP2
  obtain ⟨rfl, rfl, hl⟩ := eq_of_triangle (a := P - 1) (b := P + 1) (c := 1) (u := h) (v := k)
    (w := (P : ℂ) * l) (by linarith) (by linarith) one_pos (by ring) nh nk nl
    (by push_cast; linear_combination r₂)
  have hl' : l = 1 / P := by rw [eq_div_iff hPc]; linear_combination hl
  subst hl'
  have hca : c = conj a := eq_conj_of_add_eq (r := -(1 + 1 / P))
    (by have : (0 : ℝ) < 1 + 1 / P := by positivity
        linarith) na nc (by push_cast; linear_combination c₀)
  have hqp : q = conj p := eq_conj_of_add_eq (r := -(2 / P))
    (by have : (0 : ℝ) < 2 / P := by positivity
        linarith) np nq (by push_cast; linear_combination c₂)
  subst hca hqp
  have na' : a * conj a = 1 := by rw [Complex.mul_conj', na]; norm_num
  have ha : (P : ℂ) * (a + conj a) = -(P + 1) := by
    field_simp at c₀
    linear_combination c₀
  have hp : (P : ℂ) * (p + conj p) = -2 := by
    field_simp at c₂
    linear_combination c₂
  have ho : (P : ℂ) + 1 + P * (a * conj p + conj a * p) = 0 := by
    simp only [Complex.conj_conj, map_div₀, map_one, Complex.conj_ofReal] at o
    field_simp at o
    linear_combination o
  have key : ((P : ℂ) * p + P + (P + 1) * a) * ((P : ℂ) + 1 + 2 * P * a) = 0 := by
    linear_combination -(P : ℂ) * ho + ((P : ℂ) * a) * hp + ((P : ℂ) * p + 2 * (P + 1) * a) * ha -
      2 * (P : ℂ) * (P + 1) * na' + a * hP2c
  have hne : (P : ℂ) + 1 + 2 * P * a ≠ 0 := by
    intro h0
    have h1 := congrArg (‖·‖) (show 2 * (P : ℂ) * a = -((P + 1 : ℝ) : ℂ) by
      push_cast; linear_combination h0)
    simp only [norm_mul, norm_neg, na, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      abs_of_pos (show (0 : ℝ) < P + 1 by linarith),
      abs_of_pos (show (0 : ℝ) < P by linarith)] at h1
    linarith
  have hp' : (P : ℂ) * p + P + (P + 1) * a = 0 := (mul_eq_zero.1 key).resolve_right hne
  have he : e = (P - 1 + 2 * a) / (P + 1) := by
    rw [eq_div_iff hP1]; linear_combination r₀ - hp'
  refine ⟨ha, rfl, rfl, ?_, rfl, rfl, rfl, he, ?_⟩
  · have r₀' := congrArg conj r₀
    simp at r₀'
    exact mul_left_cancel₀ hP1 (by linear_combination r₁ - r₀')
  · field_simp
    linear_combination hp'

end FarTopology.Subfactor

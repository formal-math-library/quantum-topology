import Canon.Other.Proofs.Lemmas.Braid.Braiding.Push
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Pushed curves have no short secants of slope zero

The linear algebra behind the injectivity of a pushed and lifted curve near one parameter. A
secant (or the velocity) of the curve has shadow `w` and height `a`; the pushed and lifted one
vanishes only if `w` and `a` satisfy the equations below, which is impossible once the lifts are
large compared with the rest and with each other.
-/

namespace Canon.Braiding

open Link (planeCross)

variable {u v w P Q r : ℝ × ℝ}

theorem abs_planeCross_le (u v : ℝ × ℝ) : |planeCross u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 := norm_fst_le u; have h2 := norm_snd_le u
  have h3 := norm_fst_le v; have h4 := norm_snd_le v
  simp only [Real.norm_eq_abs] at h1 h2 h3 h4
  calc |planeCross u v| ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by rw [abs_mul, abs_mul]; gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem abs_planeDot_le (u v : ℝ × ℝ) : |planeDot u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have h1 := norm_fst_le u; have h2 := norm_snd_le u
  have h3 := norm_fst_le v; have h4 := norm_snd_le v
  simp only [Real.norm_eq_abs] at h1 h2 h3 h4
  calc |planeDot u v| ≤ |u.1 * v.1| + |u.2 * v.2| := abs_add_le _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by rw [abs_mul, abs_mul]; gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem sq_norm_le_planeDot_self (u : ℝ × ℝ) : ‖u‖ ^ 2 ≤ planeDot u u := by
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs, planeDot]
  rcases max_choice |u.1| |u.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]

theorem norm_push_le (u q : ℝ × ℝ) : ‖push u q‖ ≤ 3 * ‖q‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [push]
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := sq_norm_le_planeDot_self u
  have h2 := abs_planeDot_le q u
  rw [push, norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (planeDot_self_pos hu), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
    div_mul_eq_mul_div, div_le_iff₀ (planeDot_self_pos hu)]
  nlinarith [mul_le_mul_of_nonneg_right h2 h0.le,
    mul_le_mul_of_nonneg_left h1 (norm_nonneg q)]

/-- One lift: either the component at right angles to `u` moves, or the lift is steep. -/
theorem single_secant {q : ℝ × ℝ} {a M d τ c c₁ s C R : ℝ} (hw : c ≤ ‖w‖)
    (hc : 0 < c) (ha : |a| ≤ C) (hq : ‖q‖ ≤ R) (hτ : |τ| ≤ s) (hc₁ : 0 < c₁)
    (hcore : planeCross u w = 0 → c₁ * s ≤ |d|) (hM : 0 < |M|)
    (hbig : 6 * C / c₁ < |M| ∧ 6 * (C * R) / c < |M|)
    (e₁ : w + d • push u q + τ • push u w = 0) (e₂ : a + M * d = 0) : False := by
  have h0 : planeCross u w = 0 := by
    have := congrArg (planeCross u) e₁
    rw [planeCross_add_right, planeCross_add_right, planeCross_smul_right, planeCross_smul_right,
      planeCross_comm u (push u q), planeCross_comm u (push u w), planeCross_push_self,
      planeCross_push_self] at this
    simpa [planeCross] using this
  have hd : |M| * |d| ≤ C := by
    rw [← abs_mul, show M * d = -a by linarith, abs_neg]
    exact ha
  have hC : 0 ≤ C := (abs_nonneg a).trans ha
  have h1 : |τ| * (3 * ‖w‖) ≤ ‖w‖ / 2 := by
    have hs : |M| * (c₁ * |τ|) ≤ C := (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hτ hc₁.le).trans (hcore h0)) hM.le).trans hd
    have h6 : 6 * C < |M| * c₁ := (div_lt_iff₀ hc₁).1 hbig.1
    have : 6 * |τ| ≤ 1 := by nlinarith [abs_nonneg τ]
    nlinarith [norm_nonneg w]
  have h2 : ‖w‖ ≤ |d| * (3 * R) + |τ| * (3 * ‖w‖) := by
    calc ‖w‖ = ‖-(d • push u q + τ • push u w)‖ := by
          congr 1
          rw [eq_neg_iff_add_eq_zero, ← add_assoc]
          exact e₁
      _ ≤ ‖d • push u q‖ + ‖τ • push u w‖ := by rw [norm_neg]; exact norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        exacts [(norm_push_le u q).trans (by linarith), norm_push_le u w]
  have h6 : 6 * (C * R) < |M| * c := (div_lt_iff₀ hc).1 hbig.2
  have hR : 0 ≤ R := (norm_nonneg q).trans hq
  have : |M| * ‖w‖ ≤ 6 * (C * R) := by nlinarith
  nlinarith

/-- Two lifts of which the first falls and the second rises, the second much the higher. -/
private theorem double_secant_aux {a M N x y c C U R K : ℝ} (hc : 0 < c) (hU : ‖u‖ ≤ U)
    (hcross : c ≤ |planeCross u w|) (hP : planeCross u P = 0) (hPd : c ≤ |planeDot P u|)
    (hPn : ‖P‖ ≤ R) (hQn : ‖Q‖ ≤ R) (hw : ‖w‖ ≤ C) (ha : |a| ≤ C) (hr : 4 * U * ‖r‖ < c)
    (hr' : ‖r‖ ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 1 ≤ K) (hM : K ≤ |M|)
    (hMN : K * |M| ≤ |N|)
    (hbig : 8 * U * R * (C + 4 * U * (2 * C + C * R) / c) < c * K) (hbig' : 4 * U * R < c * K)
    (e₁ : w - x • P + y • Q + r = 0) (e₂ : a - x * M + y * N = 0) : False := by
  have hR : 0 ≤ R := (norm_nonneg P).trans hPn
  have hU0 : 0 ≤ U := (norm_nonneg u).trans hU
  have hC : 0 ≤ C := (norm_nonneg w).trans hw
  have hNpos : K ≤ |N| := le_trans (by nlinarith [abs_nonneg M]) hMN
  have hy1 : y * K ≤ C + x := by
    have h1 : y * |N| ≤ C + x * |M| := by
      calc y * |N| = |x * M - a| := by
            rw [show x * M - a = y * N by linarith, abs_mul, abs_of_nonneg hy]
        _ ≤ |x * M| + |a| := abs_sub _ _
        _ ≤ C + x * |M| := by rw [abs_mul, abs_of_nonneg hx]; linarith
    have h2 : y * K * |M| ≤ (C + x) * |M| := by
      nlinarith [mul_le_mul_of_nonneg_left hMN hy]
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hdot : x * c ≤ 2 * U * (2 * C + y * R) := by
    have h1 : x * planeDot P u = planeDot (w + y • Q + r) u := by
      rw [← planeDot_smul_left]
      congr 1
      refine (sub_eq_zero.1 ?_).symm
      rw [← e₁]
      module
    calc x * c ≤ x * |planeDot P u| := mul_le_mul_of_nonneg_left hPd hx
      _ = |planeDot (w + y • Q + r) u| := by rw [← h1, abs_mul, abs_of_nonneg hx]
      _ ≤ 2 * ‖w + y • Q + r‖ * ‖u‖ := abs_planeDot_le _ _
      _ ≤ 2 * (C + y * R + C) * U := by
        gcongr
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy]
        gcongr
      _ = _ := by ring
  have hy2 : y * K ≤ C + 4 * U * (2 * C + C * R) / c := by
    have h4 : x * (c * K) * 1 ≤ 2 * U * (2 * C * K + (C + x) * R) := by
      nlinarith [mul_le_mul_of_nonneg_left hy1 (mul_nonneg hU0 hR)]
    have h5 : x * (c * K) ≤ 4 * U * (2 * C + C * R) * K := by
      nlinarith [mul_le_mul_of_nonneg_left hbig'.le hx,
        mul_nonneg (mul_nonneg hU0 hR) hC, mul_nonneg hU0 hC]
    have h6 : x * c ≤ 4 * U * (2 * C + C * R) :=
      le_of_mul_le_mul_right (by rwa [mul_assoc]) (by linarith)
    have : x ≤ 4 * U * (2 * C + C * R) / c := by rw [le_div_iff₀ hc]; exact h6
    linarith
  have h3 : c ≤ 2 * U * (y * R + ‖r‖) := by
    have h : planeCross u w + planeCross u (y • Q + r) = 0 := by
      have := congrArg (planeCross u) e₁
      rw [show w - x • P + y • Q + r = w + ((-x) • P + (y • Q + r)) by module,
        planeCross_add_right, planeCross_add_right, planeCross_smul_right, hP] at this
      simpa [planeCross] using this
    calc c ≤ |planeCross u w| := hcross
      _ = |planeCross u (y • Q + r)| := by rw [eq_neg_of_add_eq_zero_left h, abs_neg]
      _ ≤ 2 * ‖u‖ * ‖y • Q + r‖ := abs_planeCross_le _ _
      _ ≤ 2 * U * (y * R + ‖r‖) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy]
        gcongr
  have : c * K ≤ 4 * U * R * (y * K) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hy2 (mul_nonneg hU0 hR)]

/-- Two lifts of which the first falls and the second rises, either much the higher. -/
theorem double_secant {u₁ u₂ : ℝ × ℝ} {a M N x y c C U R K : ℝ} (hc : 0 < c)
    (hU₁ : ‖u₁‖ ≤ U) (hU₂ : ‖u₂‖ ≤ U)
    (hcross₁ : c ≤ |planeCross u₁ w|) (hcross₂ : c ≤ |planeCross u₂ w|)
    (hP : planeCross u₁ P = 0) (hQ : planeCross u₂ Q = 0)
    (hPd : c ≤ |planeDot P u₁|) (hQd : c ≤ |planeDot Q u₂|)
    (hPn : ‖P‖ ≤ R) (hQn : ‖Q‖ ≤ R) (hw : ‖w‖ ≤ C) (ha : |a| ≤ C) (hr : 4 * U * ‖r‖ < c)
    (hr' : ‖r‖ ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 1 ≤ K)
    (hsize : K ≤ |M| ∧ K * |M| ≤ |N| ∨ K ≤ |N| ∧ K * |N| ≤ |M|)
    (hbig : 8 * U * R * (C + 4 * U * (2 * C + C * R) / c) < c * K) (hbig' : 4 * U * R < c * K)
    (e₁ : w - x • P + y • Q + r = 0) (e₂ : a - x * M + y * N = 0) : False := by
  rcases hsize with ⟨hM, hMN⟩ | ⟨hN, hNM⟩
  · exact double_secant_aux hc hU₁ hcross₁ hP hPd hPn hQn hw ha hr hr' hx hy hK hM hMN hbig hbig'
      e₁ e₂
  · refine double_secant_aux (u := u₂) (w := -w) (a := -a) (r := -r) hc hU₂ ?_ hQ hQd hQn hPn
      (by rwa [norm_neg]) (by rwa [abs_neg]) (by rwa [norm_neg]) (by rwa [norm_neg]) hy hx hK hN
      hNM hbig hbig' ?_ ?_
    · rwa [← neg_one_smul ℝ w, planeCross_smul_right, abs_mul, abs_neg, abs_one, one_mul]
    · rw [← neg_zero, ← e₁]
      module
    · linarith

end Canon.Braiding

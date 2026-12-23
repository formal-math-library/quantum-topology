/-
Weighted energy of solutions of finitely many scalar equations `u' + a u = r` on the line.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted energy on the line

With a weight of logarithmic derivative at most half the least `|a|` the two terms of
`u' + a u = r` are orthogonal up to the weight, so the weighted squares of `a u` and the value of
`|a| u²` at the centre are bounded by those of `r`.  A part of the right hand side small relative
to `a u` is absorbed.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.energyWeight`: the weight.

## Main results

* `FarTopology.InstantonClosed.Cylinder.energy_le`: one equation on an interval.
* `FarTopology.InstantonClosed.Cylinder.sum_energy_le`: a finite family with an absorbed part.
-/

open Real Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- The weight centred at `t₀` with logarithmic derivative at most `σ`. -/
def energyWeight (σ t₀ t : ℝ) : ℝ :=
  exp (-σ * √(1 + (t - t₀) ^ 2))

variable {σ t₀ : ℝ}

/-- The weight is positive. -/
theorem energyWeight_pos (σ t₀ t : ℝ) : 0 < energyWeight σ t₀ t :=
  exp_pos _

/-- The weight is continuous. -/
theorem continuous_energyWeight (σ t₀ : ℝ) : Continuous (energyWeight σ t₀) := by
  unfold energyWeight
  fun_prop

/-- The weight at its centre. -/
@[simp]
theorem energyWeight_self (σ t₀ : ℝ) : energyWeight σ t₀ t₀ = exp (-σ) := by
  simp [energyWeight]

/-- The derivative of the weight is at most `σ` times the weight. -/
theorem exists_hasDerivAt_energyWeight (hσ : 0 ≤ σ) (t₀ t : ℝ) :
    ∃ d, HasDerivAt (energyWeight σ t₀) d t ∧ |d| ≤ σ * energyWeight σ t₀ t := by
  have hpos : 0 < 1 + (t - t₀) ^ 2 := by positivity
  have h := (((((hasDerivAt_id t).sub_const t₀).pow 2).const_add 1).sqrt hpos.ne').const_mul (-σ)
  refine ⟨_, h.exp, ?_⟩
  simp only [id_eq, Pi.pow_apply, mul_one, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
  rw [abs_mul, abs_exp, abs_mul, abs_neg, abs_of_nonneg hσ, mul_comm (exp _)]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hσ ?_) (exp_pos _).le
  rw [abs_div, abs_mul, abs_two, abs_mul, abs_two, abs_of_nonneg (sqrt_nonneg _),
    div_le_one (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith)

/-- The weight is at most the exponential on either side. -/
theorem energyWeight_le (hσ : 0 ≤ σ) (t₀ t : ℝ) :
    energyWeight σ t₀ t ≤ exp (σ * (t - t₀)) ∧ energyWeight σ t₀ t ≤ exp (-σ * (t - t₀)) := by
  have h : |t - t₀| ≤ √(1 + (t - t₀) ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨exp_le_exp.2 (by nlinarith), exp_le_exp.2 (by nlinarith)⟩

/-- The mass of the weight. -/
theorem integral_energyWeight_le (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, energyWeight σ t₀ t ≤ 2 / σ := by
  have hc := continuous_energyWeight σ t₀
  have key : ∀ s : ℝ, s ≠ 0 → ∀ p q : ℝ, p ≤ q →
      ∫ t in p..q, exp (s * (t - t₀)) = (exp (s * (q - t₀)) - exp (s * (p - t₀))) / s := by
    intro s hs p q hpq
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => exp (s * (t - t₀)) / s) (fun t _ => ?_)
      ((Continuous.intervalIntegrable (by fun_prop) _ _)), sub_div]
    simpa [hs] using ((((hasDerivAt_id t).sub_const t₀).const_mul s).exp).div_const s
  set p := min a t₀
  set q := max b t₀
  have hp : p ≤ t₀ := min_le_right _ _
  have hq : t₀ ≤ q := le_max_right _ _
  calc ∫ t in a..b, energyWeight σ t₀ t
      ≤ ∫ t in p..q, energyWeight σ t₀ t :=
        integral_mono_interval (min_le_left _ _) hab (le_max_left _ _)
          (Eventually.of_forall fun t => (energyWeight_pos σ t₀ t).le) (hc.intervalIntegrable _ _)
    _ = (∫ t in p..t₀, energyWeight σ t₀ t) + ∫ t in t₀..q, energyWeight σ t₀ t :=
        (integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)).symm
    _ ≤ (∫ t in p..t₀, exp (σ * (t - t₀))) + ∫ t in t₀..q, exp (-σ * (t - t₀)) := by
        gcongr
        · exact integral_mono_on hp (hc.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun t _ => (energyWeight_le hσ.le t₀ t).1
        · exact integral_mono_on hq (hc.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun t _ => (energyWeight_le hσ.le t₀ t).2
    _ ≤ 2 / σ := by
        rw [key σ hσ.ne' p t₀ hp, key (-σ) (neg_ne_zero.2 hσ.ne') t₀ q hq]
        simp only [sub_self, mul_zero, exp_zero, div_neg]
        rw [← sub_eq_add_neg, ← sub_div]
        exact div_le_div_of_nonneg_right
          (by linarith [exp_pos (σ * (p - t₀)), exp_pos (-σ * (q - t₀))]) hσ.le

/-- **The energy of one equation** on an interval, up to the values at its ends. -/
theorem energy_le (hσ : 0 < σ) {u r : ℝ → ℝ} {l a b t : ℝ} (hl : 2 * σ ≤ |l|)
    (hu : ∀ s, HasDerivAt u (r s - l * u s) s) (hr : Continuous r) (ht : t ∈ Icc a b) :
    let B := |l| * (energyWeight σ t₀ a * u a ^ 2 + energyWeight σ t₀ b * u b ^ 2)
    (∫ s in a..b, energyWeight σ t₀ s * (l * u s) ^ 2) ≤
        2 * ((∫ s in a..b, energyWeight σ t₀ s * r s ^ 2) + B) ∧
      energyWeight σ t₀ t * (|l| * u t ^ 2) ≤
        4 * ((∫ s in a..b, energyWeight σ t₀ s * r s ^ 2) + B) := by
  intro B
  set w := energyWeight σ t₀
  choose d hd hdle using exists_hasDerivAt_energyWeight (σ := σ) hσ.le t₀
  have hwc : Continuous w := continuous_energyWeight σ t₀
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hab : a ≤ b := ht.1.trans ht.2
  have hg : ∀ (m : ℝ) s, HasDerivAt (fun s => w s * (m * u s ^ 2))
      (d s * (m * u s ^ 2) + w s * (2 * m * u s * (r s - l * u s))) s := fun m s =>
    ((hd s).mul (((hu s).pow 2).const_mul m)).congr_deriv (by simp; ring)
  have hdd : Continuous d := by
    have : d = fun s => deriv w s := funext fun s => (hd s).deriv.symm
    rw [this]
    have hsm : ContDiff ℝ 1 w := by
      refine contDiff_exp.comp (contDiff_const.mul ?_)
      exact (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).sqrt
        fun s => by positivity
    exact hsm.continuous_deriv le_rfl
  -- the energy density and the pointwise identity
  set E := fun s => w s * ((r s - l * u s) ^ 2 + (l * u s) ^ 2 / 2) with hE
  have hEc : Continuous E := by fun_prop
  have hid : ∀ s, E s ≤ w s * r s ^ 2 -
      (d s * (l * u s ^ 2) + w s * (2 * l * u s * (r s - l * u s))) := fun s => by
    have hw := (energyWeight_pos σ t₀ s).le
    have h1 : d s * (l * u s ^ 2) ≤ w s * ((l * u s) ^ 2 / 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u s))]
      refine (mul_le_mul_of_nonneg_right (hdle s) (by positivity)).trans ?_
      have h2 : σ * |l| ≤ l ^ 2 / 2 := by
        rw [← sq_abs l]
        nlinarith [abs_nonneg l]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg (u s))) hw]
    simp only [hE]
    nlinarith
  have hgint : ∀ m p q, ∫ s in p..q,
      (d s * (m * u s ^ 2) + w s * (2 * m * u s * (r s - l * u s))) =
        w q * (m * u q ^ 2) - w p * (m * u p ^ 2) := fun m p q =>
    integral_eq_sub_of_hasDerivAt (fun s _ => hg m s)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hbound : ∫ s in a..b, E s ≤ (∫ s in a..b, w s * r s ^ 2) + B := by
    refine (integral_mono_on hab (hEc.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s _ => hid s).trans ?_
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), hgint]
    have ha := mul_le_mul_of_nonneg_right (le_abs_self l)
      (mul_nonneg (energyWeight_pos σ t₀ a).le (sq_nonneg (u a)))
    have hb := mul_le_mul_of_nonneg_right (neg_le_abs l)
      (mul_nonneg (energyWeight_pos σ t₀ b).le (sq_nonneg (u b)))
    simp only [B]
    linarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound zero_le_two)
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((hEc.const_mul 2).intervalIntegrable _ _) fun s _ => ?_
    simp only [hE]
    nlinarith [mul_nonneg (energyWeight_pos σ t₀ s).le (sq_nonneg (r s - l * u s))]
  · have hle : ∫ s in a..t, E s ≤ ∫ s in a..b, E s :=
      integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s => by
          simp only [hE, Pi.zero_apply]
          exact mul_nonneg (energyWeight_pos σ t₀ s).le (by positivity))
        (hEc.intervalIntegrable _ _)
    have hrise : w t * (|l| * u t ^ 2) - w a * (|l| * u a ^ 2) ≤ 3 * ∫ s in a..t, E s := by
      rw [← hgint |l| a t, ← intervalIntegral.integral_const_mul]
      refine integral_mono_on ht.1 ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((hEc.const_mul 3).intervalIntegrable _ _) fun s _ => ?_
      have hw := (energyWeight_pos σ t₀ s).le
      have h1 : d s * (|l| * u s ^ 2) ≤ w s * ((l * u s) ^ 2 / 2) := by
        refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hdle s))
          (by positivity)).trans ?_
        have h2 : σ * |l| ≤ l ^ 2 / 2 := by
          rw [← sq_abs l]
          nlinarith [abs_nonneg l]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg (u s))) hw]
      have h3 : 2 * |l| * u s * (r s - l * u s) ≤ (r s - l * u s) ^ 2 + (l * u s) ^ 2 := by
        nlinarith [sq_nonneg (|l| * u s - (r s - l * u s)), sq_abs l]
      simp only [hE]
      nlinarith [mul_le_mul_of_nonneg_left h3 hw, mul_nonneg hw (sq_nonneg (r s - l * u s))]
    have hB : w a * (|l| * u a ^ 2) ≤ B := by
      have : 0 ≤ |l| * (w b * u b ^ 2) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg (energyWeight_pos σ t₀ b).le (sq_nonneg _))
      simp only [B]
      linarith
    have hR : (0 : ℝ) ≤ ∫ s in a..b, w s * r s ^ 2 :=
      integral_nonneg hab fun s _ => mul_nonneg (energyWeight_pos σ t₀ s).le (sq_nonneg _)
    linarith

/-- **The energy of a family.**  In `c k' + lam k c k = g k - q k` with bounded `c` and `q` small
relative to `lam c` only `g` counts. -/
theorem sum_energy_le {ι : Type*} {F : Finset ι} {lam : ι → ℝ} {c g q : ι → ℝ → ℝ} {ε C D : ℝ}
    (hσ : 0 < σ) (hlam : ∀ k ∈ F, 2 * σ ≤ |lam k|)
    (hc : ∀ k ∈ F, ∀ t, HasDerivAt (c k) (g k t - q k t - lam k * c k t) t)
    (hg : ∀ k ∈ F, Continuous (g k)) (hq : ∀ k ∈ F, Continuous (q k))
    (hC : ∀ k ∈ F, ∀ t, |c k t| ≤ C) (hε : 8 * ε ^ 2 ≤ 1)
    (hqs : ∀ t, ∑ k ∈ F, q k t ^ 2 ≤ ε ^ 2 * ∑ k ∈ F, (lam k * c k t) ^ 2)
    (hD : ∀ a b, a ≤ b → ∫ t in a..b, energyWeight σ t₀ t * ∑ k ∈ F, g k t ^ 2 ≤ D) :
    (∀ a b, a ≤ b → ∫ t in a..b, energyWeight σ t₀ t * ∑ k ∈ F, (lam k * c k t) ^ 2 ≤ 8 * D) ∧
      exp (-σ) * ∑ k ∈ F, |lam k| * c k t₀ ^ 2 ≤ 16 * D := by
  set w := energyWeight σ t₀
  have hw := continuous_energyWeight σ t₀
  have hcc : ∀ k ∈ F, Continuous (c k) := fun k hk =>
    continuous_iff_continuousAt.2 fun t => (hc k hk t).continuousAt
  have hIc : Continuous fun t => w t * ∑ k ∈ F, (lam k * c k t) ^ 2 :=
    hw.mul (continuous_finsetSum _ fun k hk => (continuous_const.mul (hcc k hk)).pow 2)
  set I := fun a b => ∫ t in a..b, w t * ∑ k ∈ F, (lam k * c k t) ^ 2
  set W := fun a b => ∑ k ∈ F, |lam k| * (w a * c k a ^ 2 + w b * c k b ^ 2)
  -- both bounds with the values at the ends
  have key : ∀ a b, a ≤ b → I a b ≤ 8 * D + 4 * W a b ∧
      (t₀ ∈ Icc a b → exp (-σ) * ∑ k ∈ F, |lam k| * c k t₀ ^ 2 ≤ 16 * D + 8 * W a b) := by
    intro a b hab
    have hint : ∀ k ∈ F, Continuous fun t => g k t - q k t := fun k hk => (hg k hk).sub (hq k hk)
    have hone := fun k (hk : k ∈ F) t (ht : t ∈ Icc a b) =>
      energy_le (t₀ := t₀) hσ (hlam k hk) (hc k hk) (hint k hk) ht
    have hGc : Continuous fun t => 2 * (w t * ∑ k ∈ F, g k t ^ 2) :=
      continuous_const.mul (hw.mul (continuous_finsetSum _ fun k hk => (hg k hk).pow 2))
    have hLc : Continuous fun t => 1 / 4 * (w t * ∑ k ∈ F, (lam k * c k t) ^ 2) :=
      continuous_const.mul hIc
    have hrc : Continuous fun t => w t * ∑ k ∈ F, (g k t - q k t) ^ 2 :=
      hw.mul (continuous_finsetSum _ fun k hk => (hint k hk).pow 2)
    have hR : ∫ t in a..b, w t * ∑ k ∈ F, (g k t - q k t) ^ 2 ≤ 2 * D + I a b / 4 := by
      calc ∫ t in a..b, w t * ∑ k ∈ F, (g k t - q k t) ^ 2
          ≤ ∫ t in a..b, (2 * (w t * ∑ k ∈ F, g k t ^ 2) +
              1 / 4 * (w t * ∑ k ∈ F, (lam k * c k t) ^ 2)) := by
            refine integral_mono_on hab (hrc.intervalIntegrable _ _)
              ((hGc.add hLc).intervalIntegrable _ _) fun t _ => ?_
            have h1 : ∑ k ∈ F, (g k t - q k t) ^ 2 ≤
                2 * ∑ k ∈ F, g k t ^ 2 + 2 * ∑ k ∈ F, q k t ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (g k t + q k t)]
            have h2 : (0 : ℝ) ≤ ∑ k ∈ F, (lam k * c k t) ^ 2 :=
              Finset.sum_nonneg fun k _ => sq_nonneg _
            nlinarith [mul_le_mul_of_nonneg_left h1 (energyWeight_pos σ t₀ t).le,
              mul_le_mul_of_nonneg_left (hqs t) (energyWeight_pos σ t₀ t).le,
              mul_le_mul_of_nonneg_right hε (mul_nonneg (energyWeight_pos σ t₀ t).le h2)]
        _ ≤ 2 * D + I a b / 4 := by
            rw [intervalIntegral.integral_add (hGc.intervalIntegrable _ _)
              (hLc.intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            show _ + 1 / 4 * I a b ≤ _
            linarith [hD a b hab]
    have hsum : ∀ f : ι → ℝ → ℝ, (∀ k ∈ F, Continuous (f k)) →
        ∫ t in a..b, w t * ∑ k ∈ F, f k t = ∑ k ∈ F, ∫ t in a..b, w t * f k t := fun f hf => by
      simp only [Finset.mul_sum]
      exact intervalIntegral.integral_finsetSum fun k hk =>
        (hw.mul (hf k hk)).intervalIntegrable _ _
    rw [hsum (fun k t => (g k t - q k t) ^ 2) fun k hk => (hint k hk).pow 2] at hR
    have hI : I a b ≤ 2 * (2 * D + I a b / 4 + W a b) := by
      show (∫ t in a..b, w t * ∑ k ∈ F, (lam k * c k t) ^ 2) ≤ _
      rw [hsum (fun k t => (lam k * c k t) ^ 2) fun k hk => (continuous_const.mul (hcc k hk)).pow 2]
      refine le_trans (Finset.sum_le_sum fun k hk => (hone k hk a (left_mem_Icc.2 hab)).1) ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hR le_rfl) zero_le_two
    refine ⟨by linarith, fun ht => ?_⟩
    have hpt := Finset.sum_le_sum fun k hk => (hone k hk t₀ ht).2
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, energyWeight_self] at hpt
    linarith
  -- the values at the ends go to zero
  have hlim : ∀ p q : ℝ, Tendsto (fun n : ℕ => W (p - n) (q + n)) atTop (𝓝 0) := by
    intro p q
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => exp (σ * (p - n - t₀))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_atBot_add_const_right atTop (-t₀)
        (tendsto_atBot_add_const_left atTop p
          (tendsto_neg_atTop_atBot.comp hn))).const_mul_atBot hσ)
    have h2 : Tendsto (fun n : ℕ => exp (-σ * (q + n - t₀))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (-t₀)
        (tendsto_atTop_add_const_left atTop q hn)).const_mul_atTop_of_neg (neg_lt_zero.2 hσ))
    have h := ((h1.add h2).const_mul (∑ k ∈ F, |lam k| * C ^ 2))
    rw [add_zero, mul_zero] at h
    refine squeeze_zero (fun n => Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg (energyWeight_pos _ _ _).le (sq_nonneg _))
        (mul_nonneg (energyWeight_pos _ _ _).le (sq_nonneg _)))) (fun n => ?_) h
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_assoc |lam k|, mul_add (C ^ 2), mul_comm (C ^ 2), mul_comm (C ^ 2)]
    have hsq : ∀ t, c k t ^ 2 ≤ C ^ 2 := fun t => sq_le_sq' (abs_le.1 (hC k hk t)).1
      (abs_le.1 (hC k hk t)).2
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (energyWeight_le hσ.le t₀ _).1 (hsq _) (sq_nonneg _) (exp_pos _).le)
      (mul_le_mul (energyWeight_le hσ.le t₀ _).2 (hsq _) (sq_nonneg _) (exp_pos _).le))
      (abs_nonneg _)
  refine ⟨fun a b hab => ?_, ?_⟩
  · have h := ((hlim a b).const_mul 4).const_add (8 * D)
    rw [mul_zero, add_zero] at h
    refine ge_of_tendsto' h fun n => ?_
    have hn := n.cast_nonneg (α := ℝ)
    refine le_trans ?_ (key (a - n) (b + n) (by linarith)).1
    exact integral_mono_interval (by linarith) hab (by linarith)
      (Eventually.of_forall fun t => mul_nonneg (energyWeight_pos σ t₀ t).le
        (Finset.sum_nonneg fun k _ => sq_nonneg _)) (hIc.intervalIntegrable _ _)
  · have h := ((hlim t₀ t₀).const_mul 8).const_add (16 * D)
    rw [mul_zero, add_zero] at h
    refine ge_of_tendsto' h fun n => ?_
    have hn := n.cast_nonneg (α := ℝ)
    exact (key (t₀ - n) (t₀ + n) (by linarith)).2 ⟨by linarith, by linarith⟩

end FarTopology.InstantonClosed.Cylinder

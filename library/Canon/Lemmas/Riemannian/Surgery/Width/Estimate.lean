/-
The estimate of the time derivative at a critical map of small entropy.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.EntropyPoincare
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The time derivative at a critical map of small entropy

Everything here is about scalar densities on the sphere.  A map of perturbed exponent `a = 1 + ε`
has an energy density `e` against the round area, of entropy small against `1 / ε`, and a curvature
density `c`, at most a multiple of `e`.  The integrated Bochner inequality compares
`e (e + δ)^(k - 1)` with `c e (e + δ)^(k - 1)`, and the square root of `(e + δ)^k` has Dirichlet
integral `O(k)`.  As `δ` tends to zero this leaves `∫ ρ e^k ≤ ∫ ρ c e^k`; the Poincaré inequality
against the density `e` and the lower bound on the energy force `e^(k / 2)` to one in mean, and the
entropy removes the power on the right.  So `∫ ρ c` is almost `4 π`, as for Gauss–Bonnet.

## Main results

* `Riemannian.Width.exists_curvature_ge`: the curvature of a critical map of small entropy.
* `Riemannian.Width.exists_timeDeriv_le`: the time derivative of its perturbed energy.
-/

open MeasureTheory Filter Set
open scoped Real ENNReal Topology

noncomputable section

namespace Riemannian.Width

variable {a k t x : ℝ}

/-- Small powers of `e` are dominated by powers of `1 + 2 e`. -/
private theorem rpow_le_rpow_one_add (hx : 0 ≤ x) (ht : 0 ≤ t) (hta : t ≤ a) :
    x ^ t ≤ (1 + 2 * x) ^ a :=
  (Real.rpow_le_rpow hx (by linarith) ht).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hta)

/-- The perturbed density is dominated by the entropy. -/
private theorem rpow_le_nine_add (ha : 1 ≤ a) (ha2 : a ≤ 2) (hx : 0 ≤ x) :
    (1 + 2 * x) ^ a ≤ 9 + (1 + 2 * x) ^ a * Real.log (1 + 2 * x) := by
  have h0 : 0 ≤ (1 + 2 * x) ^ a := Real.rpow_nonneg (by linarith) a
  rcases le_total x 1 with h | h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg h0 (Real.log_nonneg (by linarith)))
    refine (Real.rpow_le_rpow (by linarith) (by linarith : 1 + 2 * x ≤ 3) (by linarith)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha2).trans_eq ?_
    norm_num
  · refine le_add_of_nonneg_of_le (by norm_num) (le_mul_of_one_le_right h0 ?_)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]

/-- The energy changes little when multiplied by a small power of itself. -/
private theorem mul_abs_rpow_sub_one_le (ht : 0 < t) (hta : t ≤ a - 1) (hx : 0 ≤ x) :
    x * |x ^ t - 1| ≤ t * (1 + (1 + 2 * x) ^ a * Real.log (1 + 2 * x)) := by
  have hb : 0 ≤ (1 + 2 * x) ^ a * Real.log (1 + 2 * x) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) a) (Real.log_nonneg (by linarith))
  rcases eq_or_lt_of_le hx with rfl | hx'
  · rw [zero_mul]
    exact mul_nonneg ht.le (by linarith)
  have he : x ^ t = Real.exp (Real.log x * t) := Real.rpow_def_of_pos hx' t
  rcases le_total x 1 with h | h
  · have h1 : x ^ t ≤ 1 := Real.rpow_le_one hx h ht.le
    rw [abs_of_nonpos (by linarith)]
    have h2 : 1 - x ^ t ≤ t * -Real.log x := by
      rw [he]
      linarith [Real.add_one_le_exp (Real.log x * t)]
    have h3 : x * -Real.log x ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hx')
      rw [Real.log_inv] at this
      refine (mul_le_mul_of_nonneg_left this hx).trans ?_
      rw [mul_sub, mul_inv_cancel₀ hx'.ne']
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hx, mul_le_mul_of_nonneg_left h3 ht.le]
  · have h1 : 1 ≤ x ^ t := Real.one_le_rpow h ht.le
    rw [abs_of_nonneg (by linarith)]
    have h2 : x ^ t - 1 ≤ t * (x ^ t * Real.log x) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(Real.log x * t)))
        (Real.exp_nonneg (Real.log x * t))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      rw [he]
      linarith
    have h3 : x * (x ^ t * Real.log x) ≤ (1 + 2 * x) ^ a * Real.log (1 + 2 * x) := by
      rw [← mul_assoc]
      refine mul_le_mul ?_ (Real.log_le_log hx' (by linarith)) (Real.log_nonneg h)
        (Real.rpow_nonneg (by linarith) a)
      rw [← Real.rpow_one_add' hx (by linarith)]
      exact rpow_le_rpow_one_add hx (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hx, mul_le_mul_of_nonneg_left h3 ht.le]

/-- A small regularised power times the energy is dominated. -/
private theorem mul_rpow_regularised_le {δ : ℝ} (hk : 0 < k) (hka : k ≤ a) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hx : 0 ≤ x) : x * (x + δ) ^ (k - 1) ≤ (1 + 2 * x) ^ a := by
  have h0 : 0 < x + δ := by linarith
  calc x * (x + δ) ^ (k - 1) ≤ (x + δ) * (x + δ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h0.le _)
    _ = (x + δ) ^ k := by rw [Real.rpow_sub_one h0.ne', mul_div_cancel₀ _ h0.ne']
    _ ≤ (1 + 2 * x) ^ a := (Real.rpow_le_rpow h0.le (by linarith) hk.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hka)

/-- The regularised power tends to the power. -/
private theorem tendsto_mul_rpow_regularised (hk : 0 < k) (hx : 0 ≤ x) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => x * (x + δ n) ^ (k - 1)) atTop (𝓝 (x ^ k)) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [Real.zero_rpow hk.ne']
  · have h : Tendsto (fun n => x + δ n) atTop (𝓝 x) := by simpa using hδ.const_add x
    have := ((Real.continuousAt_rpow_const x (k - 1) (.inl hx'.ne')).tendsto.comp h).const_mul x
    rwa [Real.rpow_sub_one hx'.ne', mul_div_cancel₀ _ hx'.ne'] at this

/-- **The curvature of a critical map of small entropy.**  If the energy lies in `[p, E]`, the
exponent is near one, its entropy times `a - 1` is small, the integrated Bochner inequality holds
at some `k ≤ a - 1` and `(e + δ)^(k / 2)` are limits of functions of Dirichlet integral `k B`,
then the curvature is almost `4 π`. -/
theorem exists_curvature_ge {η : ℝ} (hη : 0 < η) (E : ℝ) {p : ℝ} (hp : 0 < p) (K B : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (a k : ℝ) (e c : ℂ → ℝ), 1 < a → a - 1 ≤ θ → 0 < k → k ≤ a - 1 →
      Measurable e → Measurable c → (∀ z, 0 ≤ e z) → (∀ z, |c z| ≤ K * e z) →
      p ≤ ∫ z, roundDensity z * e z → (∫ z, roundDensity z * e z) ≤ E →
      Integrable (fun z => roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))) →
      (a - 1) * (∫ z, roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))) ≤ θ →
      (∀ δ, 0 < δ → δ ≤ 1 → ∫ z, roundDensity z * (e z * (e z + δ) ^ (k - 1)) ≤
        ∫ z, roundDensity z * (c z * (e z * (e z + δ) ^ (k - 1)))) →
      (∀ δ, 0 < δ → δ ≤ 1 → ∃ f h : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 1 (f n)) ∧
        (∀ n, ContDiff ℝ 1 (h n)) ∧ (∀ n, ∀ z, z ≠ 0 → h n z = f n z⁻¹) ∧
        (∀ n, ∫⁻ z, ‖fderiv ℝ (f n) z‖ₑ ^ 2 ≤ ENNReal.ofReal (k * B)) ∧
        ∀ᵐ z, Tendsto (fun n => f n z) atTop (𝓝 ((e z + δ) ^ (k / 2)))) →
      4 * π - η ≤ ∫ z, roundDensity z * c z := by
  obtain ⟨C, hC, hosc⟩ := exists_oscillation_le
  set A := 4 * π with hA
  have hA0 : 0 < A := by positivity
  set E' := max E 0
  set K' := max K 0
  set B' := max B 0
  have hE' : 0 ≤ E' := le_max_right _ _
  have hK' : 0 ≤ K' := le_max_right _ _
  have hB' : 0 ≤ B' := le_max_right _ _
  have hlim : Tendsto (fun θ => 2 * A * (C * √(B' * E' * (E' + 2) * θ) + θ * (A + 1)) / p +
      2 * (C * √(B' * A * (2 * A + 1) * θ)) + K' * (θ * (A + 1))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous fun θ => 2 * A * (C * √(B' * E' * (E' + 2) * θ) + θ * (A + 1)) / p +
        2 * (C * √(B' * A * (2 * A + 1) * θ)) + K' * (θ * (A + 1)) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto 0)
  obtain ⟨θ, hθs, hθpos, hθ1⟩ := ((hlim.eventually (eventually_le_nhds hη)).and
    (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (zero_lt_one' ℝ))))).exists
  replace hθpos : 0 < θ := hθpos
  refine ⟨θ, hθpos, fun a k e c ha haθ hk hka hem hcm he hc hep heE hSi hS hboch hdir => ?_⟩
  have ha2 : a ≤ 2 := by linarith
  have hρ0 : ∀ z, 0 ≤ roundDensity z := fun z => (roundDensity_pos z).le
  have hcE : ∀ z, |c z| ≤ K' * e z := fun z =>
    (hc z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (he z))
  set s := fun z => (1 + 2 * e z) ^ a * Real.log (1 + 2 * e z) with hs
  have hs0 : ∀ z, 0 ≤ s z := fun z => mul_nonneg (Real.rpow_nonneg (by linarith [he z]) _)
    (Real.log_nonneg (by linarith [he z]))
  -- everything dominated by the perturbed density is integrable
  have hdom : ∀ {u : ℂ → ℝ}, Measurable u → ∀ M : ℝ, (∀ z, |u z| ≤ M * (1 + 2 * e z) ^ a) →
      Integrable fun z => roundDensity z * u z := fun {u} hu M hM => by
    refine (((integrable_roundDensity.mul_const 9).add hSi).const_mul (max M 0)).mono'
      (continuous_roundDensity.measurable.mul hu).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 z)]
    simp only [Pi.add_apply, ← mul_add]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hM z).trans (mul_le_mul (le_max_left _ _)
      (rpow_le_nine_add ha.le ha2 (he z)) (Real.rpow_nonneg (by linarith [he z]) _)
      (le_max_right _ _))) (hρ0 z)
  have hX1 : ∀ z, 1 ≤ (1 + 2 * e z) ^ a := fun z =>
    Real.one_le_rpow (by linarith [he z]) (by linarith)
  have hXe : ∀ z, e z ≤ (1 + 2 * e z) ^ a := fun z => by
    simpa using rpow_le_rpow_one_add (he z) zero_le_one ha.le
  have hXg : ∀ z, ∀ t, 0 ≤ t → t ≤ a - 1 → e z * e z ^ t ≤ (1 + 2 * e z) ^ a := fun z t h0 h1 => by
    rw [← Real.rpow_one_add' (he z) (by linarith)]
    exact rpow_le_rpow_one_add (he z) (by linarith) (by linarith)
  have habs1 : ∀ z, ∀ t, 0 ≤ t → t ≤ a → |e z ^ t| ≤ 1 * (1 + 2 * e z) ^ a := fun z t h0 h1 => by
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (he z) t)]
    exact rpow_le_rpow_one_add (he z) h0 h1
  set g := fun z => e z ^ (k / 2) with hg
  have hgm : Measurable g := hem.pow_const _
  have hsm : Measurable s :=
    ((hem.const_mul 2).const_add 1).pow_const a |>.mul ((hem.const_mul 2).const_add 1).log
  set P := ∫ z, roundDensity z * e z with hP
  set S := ∫ z, roundDensity z * s z with hSdef
  have hP0 : 0 ≤ P := hp.le.trans hep
  have hS0 : 0 ≤ S := integral_nonneg fun z => mul_nonneg (hρ0 z) (hs0 z)
  have hPi : Integrable fun z => roundDensity z * e z :=
    hdom hem 1 fun z => by rw [one_mul, abs_of_nonneg (he z)]; exact hXe z
  have hkS : k * S ≤ θ := (mul_le_mul_of_nonneg_right hka hS0).trans hS
  -- the oscillation of the regularised powers and of their limit
  set b₀ := C * √(B' * A * (2 * A + 1) * θ)
  set b₁ := C * √(B' * E' * (E' + 2) * θ)
  have hδpos : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hδle : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hδ0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, hr₀, hr₁⟩ : ∃ r : ℝ,
      ∫⁻ z, ENNReal.ofReal (roundDensity z * |g z - r|) ≤ ENNReal.ofReal b₀ ∧
      ∫⁻ z, ENNReal.ofReal (roundDensity z * (e z * |g z - r|)) ≤ ENNReal.ofReal b₁ := by
    refine exists_oscillation_of_tendsto (F := fun n z => (e z + 1 / (n + 1)) ^ (k / 2))
      (fun n => (hem.add_const _).pow_const _) hem (.of_forall fun z => ?_) fun n => ?_
    · have h : Tendsto (fun n : ℕ => e z + 1 / ((n : ℝ) + 1)) atTop (𝓝 (e z)) := by
        simpa using hδ0.const_add (e z)
      exact ((Real.continuous_rpow_const (by linarith : 0 ≤ k / 2)).tendsto (e z)).comp h
    obtain ⟨f, h, hf, hh, hfh, hD, hf'⟩ := hdir _ (hδpos n) (hδle n)
    refine exists_oscillation_of_tendsto (fun m => (hf m).continuous.measurable) hem hf'
      fun m => ?_
    obtain ⟨r, hr⟩ := hosc (hf m) (hh m) (hfh m) (mul_nonneg hk.le hB')
      ((hD m).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le)))
    refine ⟨r, ?_, ?_⟩
    · have h2 : ∫⁻ z, ENNReal.ofReal (roundDensity z * 1) ≤ ENNReal.ofReal A := by
        simp only [mul_one]
        rw [hA, ← integral_roundDensity, ofReal_integral_eq_lintegral_ofReal
          integrable_roundDensity (.of_forall hρ0)]
      have h3 : ∫⁻ z, ENNReal.ofReal (roundDensity z * (1 * Real.log (1 + 1))) ≤
          ENNReal.ofReal A :=
        (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 by norm_num)]) (hρ0 z))).trans
          h2
      have h4 := hr measurable_const (fun _ => zero_le_one) hA0.le hA0.le h2 h3
      simp only [one_mul] at h4
      refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le
      calc k * B' * A * (A + A + 1) = B' * A * (2 * A + 1) * k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hka.trans haθ) (by positivity)
    · have hQ : ∫⁻ z, ENNReal.ofReal (roundDensity z * (e z * Real.log (1 + e z))) ≤
          ENNReal.ofReal S := by
        rw [hSdef, ofReal_integral_eq_lintegral_ofReal hSi
          (.of_forall fun z => mul_nonneg (hρ0 z) (hs0 z))]
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ?_ (hρ0 z))
        exact mul_le_mul (hXe z) (Real.log_le_log (by linarith [he z]) (by linarith [he z]))
          (Real.log_nonneg (by linarith [he z])) (Real.rpow_nonneg (by linarith [he z]) _)
      have hPl : ∫⁻ z, ENNReal.ofReal (roundDensity z * e z) ≤ ENNReal.ofReal P := by
        rw [hP, ofReal_integral_eq_lintegral_ofReal hPi
          (.of_forall fun z => mul_nonneg (hρ0 z) (he z))]
      refine (hr hem he hP0 hS0 hPl hQ).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le
      calc k * B' * P * (P + S + 1) = B' * P * (k * P + k * S + k) := by ring
        _ ≤ B' * E' * (θ * E' + θ + θ) := by
            gcongr
            · exact heE.trans (le_max_left _ _)
            · exact hka.trans haθ
            · exact heE.trans (le_max_left _ _)
            · exact hka.trans haθ
        _ = _ := by ring
  have hb₁ : 0 ≤ b₁ := by positivity
  have hb₀ : 0 ≤ b₀ := by positivity
  have hgr : ∀ z, |g z - r| ≤ (1 + |r|) * (1 + 2 * e z) ^ a := fun z => by
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    exact add_le_add (habs1 z _ (by linarith) (by linarith))
      (le_mul_of_one_le_right (abs_nonneg r) (hX1 z))
  have hi₀ : Integrable fun z => roundDensity z * |g z - r| :=
    hdom (continuous_abs.measurable.comp (hgm.sub_const r)) _ fun z => by
      rw [abs_abs]; exact hgr z
  have hI₀ : ∫ z, roundDensity z * |g z - r| ≤ b₀ := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hb₀, ofReal_integral_eq_lintegral_ofReal hi₀
      (.of_forall fun z => mul_nonneg (hρ0 z) (abs_nonneg _))]
  have hi₁ : Integrable fun z => roundDensity z * (e z * |g z - r|) :=
    hdom (hem.mul (continuous_abs.measurable.comp (hgm.sub_const r))) (1 + |r|) fun z => by
      rw [abs_mul, abs_abs, abs_of_nonneg (he z), add_mul, one_mul]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (he z)).trans ?_
      rw [mul_add, abs_of_nonneg (Real.rpow_nonneg (he z) _), mul_comm (e z) |r|]
      exact add_le_add (hXg z _ (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_left (hXe z) (abs_nonneg r))
  have hI₁ : ∫ z, roundDensity z * (e z * |g z - r|) ≤ b₁ := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hb₁, ofReal_integral_eq_lintegral_ofReal hi₁
      (.of_forall fun z => mul_nonneg (hρ0 z) (mul_nonneg (he z) (abs_nonneg _)))]
  -- powers of `e` change little against `e`
  have hsum : Integrable fun z => roundDensity z * (1 + s z) := by
    simpa [mul_add] using integrable_roundDensity.fun_add hSi
  have hsumI : ∫ z, roundDensity z * (1 + s z) = A + S := by
    rw [hA, ← integral_roundDensity, hSdef, ← integral_add integrable_roundDensity hSi]
    simp only [mul_add, mul_one]
    rfl
  have hpow : ∀ t, 0 < t → t ≤ k →
      (Integrable fun z => roundDensity z * (e z * |e z ^ t - 1|)) ∧
      ∫ z, roundDensity z * (e z * |e z ^ t - 1|) ≤ θ * (A + 1) := fun t ht htk => by
    have hle : ∀ z, roundDensity z * (e z * |e z ^ t - 1|) ≤
        t * (roundDensity z * (1 + s z)) := fun z => by
      rw [mul_left_comm t]
      exact mul_le_mul_of_nonneg_left
        (mul_abs_rpow_sub_one_le ht (htk.trans hka) (he z)) (hρ0 z)
    have hi : Integrable fun z => roundDensity z * (e z * |e z ^ t - 1|) :=
      (hsum.const_mul t).mono' (continuous_roundDensity.measurable.mul
        (hem.mul (continuous_abs.measurable.comp ((hem.pow_const t).sub_const 1)))
          ).aestronglyMeasurable (.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ0 z) (mul_nonneg (he z) (abs_nonneg _)))]
          exact hle z)
    refine ⟨hi, (integral_mono hi (hsum.const_mul t) hle).trans ?_⟩
    rw [integral_const_mul, hsumI, mul_add, mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right ((htk.trans hka).trans haθ) hA0.le)
      ((mul_le_mul_of_nonneg_right htk hS0).trans hkS)
  -- the mean of `e ^ (k / 2)` is almost one
  have hr1 : P * |r - 1| ≤ b₁ + θ * (A + 1) := by
    obtain ⟨hi, hI⟩ := hpow (k / 2) (by linarith) (by linarith)
    calc P * |r - 1| = ∫ z, roundDensity z * e z * |r - 1| := by rw [integral_mul_const]
      _ ≤ ∫ z, (roundDensity z * (e z * |g z - r|) + roundDensity z * (e z * |g z - 1|)) :=
          integral_mono (hPi.mul_const _) (hi₁.add hi) fun z => by
            rw [← mul_assoc, ← mul_assoc, ← mul_add, abs_sub_comm (g z) r]
            exact mul_le_mul_of_nonneg_left (abs_sub_le r (g z) 1) (mul_nonneg (hρ0 z) (he z))
      _ ≤ _ := by
          rw [integral_add hi₁ hi]
          exact add_le_add hI₁ hI
  have hlow : A - (2 * A * (b₁ + θ * (A + 1)) / p + 2 * b₀) ≤
      ∫ z, roundDensity z * e z ^ k := by
    have hgi : Integrable fun z => roundDensity z * g z :=
      hdom hgm 1 fun z => habs1 z _ (by linarith) (by linarith)
    have h1 : A * r - b₀ ≤ ∫ z, roundDensity z * g z := by
      rw [hA, ← integral_roundDensity, ← integral_mul_const, sub_le_iff_le_add]
      refine le_trans ?_ (add_le_add le_rfl hI₀)
      rw [← integral_add hgi hi₀]
      refine integral_mono (integrable_roundDensity.mul_const r) (hgi.add hi₀) fun z => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (g z - r)]) (hρ0 z)
    have h2 : 2 * (∫ z, roundDensity z * g z) - A ≤ ∫ z, roundDensity z * e z ^ k := by
      rw [hA, ← integral_roundDensity, ← integral_const_mul,
        ← integral_sub (hgi.const_mul 2) integrable_roundDensity]
      refine integral_mono ((hgi.const_mul 2).sub integrable_roundDensity)
        (hdom (hem.pow_const k) 1 fun z => habs1 z _ hk.le (by linarith)) fun z => ?_
      have h3 : e z ^ k = g z * g z := by
        rw [← Real.rpow_add' (he z) (by linarith), add_halves]
      rw [h3]
      nlinarith [mul_nonneg (hρ0 z) (sq_nonneg (g z - 1))]
    have h4 : |r - 1| ≤ (b₁ + θ * (A + 1)) / p := by
      rw [le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hep (abs_nonneg (r - 1))]
    have h5 : 2 * A * (1 - r) ≤ 2 * A * (b₁ + θ * (A + 1)) / p := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_trans (by linarith [neg_abs_le (r - 1)]) h4) (by positivity)
    linarith
  -- the regularisation disappears
  have hbound : Integrable fun z => roundDensity z * ((1 + 2 * e z) ^ a * (K' + 1)) :=
    hdom ((((hem.const_mul 2).const_add 1).pow_const a).mul_const _) (K' + 1) fun z => by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [he z]) _),
        abs_of_nonneg (by linarith), mul_comm]
  have hA0' : ∫ z, roundDensity z * e z ^ k ≤ ∫ z, roundDensity z * (c z * e z ^ k) := by
    refine le_of_tendsto_of_tendsto'
      (tendsto_integral_of_dominated_convergence _
        (fun n => (continuous_roundDensity.measurable.mul
          (hem.mul ((hem.add_const _).pow_const _))).aestronglyMeasurable) hbound
        (fun n => .of_forall fun z => ?_) (.of_forall fun z =>
          (tendsto_mul_rpow_regularised hk (he z) hδ0).const_mul (roundDensity z)))
      (tendsto_integral_of_dominated_convergence _
        (fun n => (continuous_roundDensity.measurable.mul
          (hcm.mul (hem.mul ((hem.add_const _).pow_const _)))).aestronglyMeasurable) hbound
        (fun n => .of_forall fun z => ?_) (.of_forall fun z =>
          (((tendsto_mul_rpow_regularised hk (he z) hδ0).const_mul (c z)).const_mul
            (roundDensity z))))
      fun n => hboch _ (hδpos n) (hδle n)
    · have h := mul_rpow_regularised_le hk (by linarith : k ≤ a) (hδpos n) (hδle n) (he z)
      have h' : 0 ≤ e z * (e z + 1 / (n + 1)) ^ (k - 1) :=
        mul_nonneg (he z) (Real.rpow_nonneg (add_nonneg (he z) (hδpos n).le) _)
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (hρ0 z) h')]
      refine mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_right ?_ (by linarith))) (hρ0 z)
      exact Real.rpow_nonneg (by linarith [he z]) _
    · have h := mul_rpow_regularised_le hk (hka : k ≤ a - 1) (hδpos n) (hδle n) (he z)
      have h' : 0 ≤ e z * (e z + 1 / (n + 1)) ^ (k - 1) :=
        mul_nonneg (he z) (Real.rpow_nonneg (add_nonneg (he z) (hδpos n).le) _)
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 z), abs_mul, abs_of_nonneg h']
      refine mul_le_mul_of_nonneg_left ?_ (hρ0 z)
      calc |c z| * (e z * (e z + 1 / (n + 1)) ^ (k - 1))
          ≤ K' * (1 + 2 * e z) * (1 + 2 * e z) ^ (a - 1) :=
            mul_le_mul ((hcE z).trans (mul_le_mul_of_nonneg_left (by linarith [he z]) hK')) h h'
              (mul_nonneg hK' (by linarith [he z]))
        _ = (1 + 2 * e z) ^ a * K' := by
            rw [Real.rpow_sub_one (by linarith [he z]), mul_assoc,
              mul_div_cancel₀ _ (by linarith [he z]), mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by linarith [he z]) _)
  -- the power on the right disappears
  have hci : Integrable fun z => roundDensity z * c z :=
    hdom hcm K' fun z => (hcE z).trans (mul_le_mul_of_nonneg_left (hXe z) hK')
  have hcki : Integrable fun z => roundDensity z * (c z * e z ^ k) :=
    hdom (hcm.mul (hem.pow_const k)) K' fun z => by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (he z) _)]
      refine (mul_le_mul_of_nonneg_right (hcE z) (Real.rpow_nonneg (he z) _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hXg z k hk.le hka) hK'
  have hA1 : (∫ z, roundDensity z * (c z * e z ^ k)) - ∫ z, roundDensity z * c z ≤
      K' * (θ * (A + 1)) := by
    obtain ⟨hi, hI⟩ := hpow k hk le_rfl
    rw [← integral_sub hcki hci]
    refine (integral_mono (hcki.sub hci) (hi.const_mul K') fun z => ?_).trans ?_
    · simp only [Pi.sub_apply]
      rw [← mul_sub, ← mul_sub_one, mul_left_comm K', ← mul_assoc K']
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _) |>.trans
        (mul_le_mul_of_nonneg_right (hcE z) (abs_nonneg _))) (hρ0 z)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hI hK'
  linarith

/-- **The time derivative at a critical map of small entropy.**  The density `T` of the time
derivative is at most minus the curvature and half the least scalar curvature times the energy, up
to a multiple of the Hopf density `φ`, which is small in mean. -/
theorem exists_timeDeriv_le {η : ℝ} (hη : 0 < η) (E : ℝ) {p : ℝ} (hp : 0 < p) (K B R₀ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (a k : ℝ) (e c T φ : ℂ → ℝ), 1 < a → a - 1 ≤ θ → 0 < k → k ≤ a - 1 →
      Measurable e → Measurable c → Measurable T → (∀ z, 0 ≤ e z) → (∀ z, |c z| ≤ K * e z) →
      (∀ z, |T z| ≤ K * (roundDensity z * e z)) → Integrable φ → (∫ z, |φ z|) ≤ θ →
      (∀ z, T z ≤ -(roundDensity z * (c z + R₀ / 2 * e z)) + K * |φ z|) →
      p ≤ ∫ z, roundDensity z * e z → (∫ z, roundDensity z * e z) ≤ E →
      Integrable (fun z => roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))) →
      (a - 1) * (∫ z, roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))) ≤ θ →
      (∀ δ, 0 < δ → δ ≤ 1 → ∫ z, roundDensity z * (e z * (e z + δ) ^ (k - 1)) ≤
        ∫ z, roundDensity z * (c z * (e z * (e z + δ) ^ (k - 1)))) →
      (∀ δ, 0 < δ → δ ≤ 1 → ∃ f h : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 1 (f n)) ∧
        (∀ n, ContDiff ℝ 1 (h n)) ∧ (∀ n, ∀ z, z ≠ 0 → h n z = f n z⁻¹) ∧
        (∀ n, ∫⁻ z, ‖fderiv ℝ (f n) z‖ₑ ^ 2 ≤ ENNReal.ofReal (k * B)) ∧
        ∀ᵐ z, Tendsto (fun n => f n z) atTop (𝓝 ((e z + δ) ^ (k / 2)))) →
      ∫ z, (1 + 2 * e z) ^ (a - 1) * T z ≤
        -(4 * π) - R₀ / 2 * (∫ z, roundDensity z * perturb a (e z)) + η := by
  obtain ⟨θ₀, hθ₀, hcurv⟩ := exists_curvature_ge (half_pos hη) E hp K B
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  set M := 2 * K' + |R₀| / 2 + 1
  have hM : 0 < M := by positivity
  refine ⟨min (min θ₀ 1) (η / 2 / M), by positivity,
    fun a k e c T φ ha haθ hk hka hem hcm hTm he hc hT hφi hφ hle hep heE hSi hS hboch hdir => ?_⟩
  set θ := min (min θ₀ 1) (η / 2 / M)
  have hθθ₀ : θ ≤ θ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hθM : M * θ ≤ η / 2 := by
    rw [mul_comm, ← le_div_iff₀ hM]
    exact min_le_right _ _
  have hmain := hcurv a k e c ha (haθ.trans hθθ₀) hk hka hem hcm he hc hep heE hSi
    (hS.trans hθθ₀) hboch hdir
  have ha2 : a ≤ 2 := by linarith
  have hρ0 : ∀ z, 0 ≤ roundDensity z := fun z => (roundDensity_pos z).le
  set S := ∫ z, roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))
  -- dominated densities
  have hdom : ∀ {u : ℂ → ℝ}, Measurable u →
      (∀ z, |u z| ≤ (K' + 1) * (roundDensity z * (1 + 2 * e z) ^ a)) → Integrable u :=
    fun {u} hu hb => (((integrable_roundDensity.mul_const 9).add hSi).const_mul (K' + 1)).mono'
      hu.aestronglyMeasurable (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        refine (hb z).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        simp only [Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (rpow_le_nine_add ha.le ha2 (he z)) (hρ0 z))
  have hw : ∀ z, 1 ≤ (1 + 2 * e z) ^ (a - 1) := fun z =>
    Real.one_le_rpow (by linarith [he z]) (by linarith)
  have hwe : ∀ z, (1 + 2 * e z) ^ (a - 1) * e z ≤ (1 + 2 * e z) ^ a := fun z => by
    refine (mul_le_mul_of_nonneg_left (by linarith [he z] : e z ≤ 1 + 2 * e z)
      (zero_le_one.trans (hw z))).trans_eq ?_
    rw [Real.rpow_sub_one (by linarith [he z]), div_mul_cancel₀ _ (by linarith [he z])]
  have hTK : ∀ z, |T z| ≤ K' * (roundDensity z * e z) := fun z => (hT z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hρ0 z) (he z)))
  have hXe : ∀ z, e z ≤ (1 + 2 * e z) ^ a := fun z =>
    (le_mul_of_one_le_left (he z) (hw z)).trans (hwe z)
  have hei : Integrable fun z => roundDensity z * e z :=
    hdom (continuous_roundDensity.measurable.mul hem) fun z => by
      rw [abs_of_nonneg (mul_nonneg (hρ0 z) (he z))]
      exact (mul_le_mul_of_nonneg_left (hXe z) (hρ0 z)).trans (le_mul_of_one_le_left
        (mul_nonneg (hρ0 z) ((he z).trans (hXe z))) (by linarith))
  have hci : Integrable fun z => roundDensity z * c z :=
    hdom (continuous_roundDensity.measurable.mul hcm) fun z => by
      rw [abs_mul, abs_of_nonneg (hρ0 z), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((hc z).trans ?_) (hρ0 z)
      exact mul_le_mul ((le_max_left K 0).trans (by linarith)) (hXe z) (he z) (by linarith)
  have hTi : Integrable T := (hei.const_mul K').mono' hTm.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hTK z)
  have hwT : Integrable fun z => (1 + 2 * e z) ^ (a - 1) * T z :=
    hdom ((((hem.const_mul 2).const_add 1).pow_const _).mul hTm) fun z => by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hw z))]
      refine (mul_le_mul_of_nonneg_left (hTK z) (zero_le_one.trans (hw z))).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hwe z) (mul_nonneg hK' (hρ0 z))
      have h2 : 0 ≤ roundDensity z * (1 + 2 * e z) ^ a :=
        mul_nonneg (hρ0 z) ((he z).trans (hXe z))
      linarith
  have hpi : Integrable fun z => roundDensity z * perturb a (e z) :=
    hdom (continuous_roundDensity.measurable.mul
      (((((hem.const_mul 2).const_add 1).pow_const a).sub_const 1).div_const _)) fun z => by
      rw [abs_of_nonneg (mul_nonneg (hρ0 z) ((he z).trans (le_perturb ha.le (he z))))]
      exact (mul_le_mul_of_nonneg_left ((perturb_le_rpow_mul ha.le (he z)).trans (hwe z))
        (hρ0 z)).trans (le_mul_of_one_le_left (mul_nonneg (hρ0 z) ((he z).trans (hXe z)))
          (by linarith))
  -- the weight
  have h1 : ∫ z, (1 + 2 * e z) ^ (a - 1) * T z ≤ (∫ z, T z) + K' * ((a - 1) * S) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add hTi ((hSi.const_mul _).const_mul _)]
    refine integral_mono hwT (hTi.add ((hSi.const_mul _).const_mul _)) fun z => ?_
    have hb : ((1 + 2 * e z) ^ (a - 1) - 1) * T z ≤
        ((1 + 2 * e z) ^ (a - 1) - 1) * (K' * (roundDensity z * e z)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hTK z)) (by linarith [hw z])
    have hb' := mul_le_mul_of_nonneg_left (mul_rpow_sub_one_le ha.le (he z))
      (mul_nonneg hK' (hρ0 z))
    linarith
  have h2 : ∫ z, T z ≤ -(∫ z, roundDensity z * c z) -
      R₀ / 2 * (∫ z, roundDensity z * e z) + K' * ∫ z, |φ z| := by
    have i1 : Integrable fun z => -(roundDensity z * c z) := hci.neg
    have i2 : Integrable fun z => -(roundDensity z * c z) - R₀ / 2 * (roundDensity z * e z) :=
      i1.sub (hei.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_neg,
      ← integral_sub i1 (hei.const_mul _), ← integral_add i2 (hφi.abs.const_mul _)]
    refine integral_mono hTi (i2.add (hφi.abs.const_mul _)) fun z => (hle z).trans ?_
    linarith [mul_le_mul_of_nonneg_right (le_max_left K 0) (abs_nonneg (φ z))]
  have h3 : |(∫ z, roundDensity z * perturb a (e z)) - ∫ z, roundDensity z * e z| ≤
      (a - 1) * S := by
    rw [← integral_sub hpi hei, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hpi.sub hei).abs (hSi.const_mul _) fun z => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hρ0 z),
      abs_of_nonneg (sub_nonneg.2 (le_perturb ha.le (he z))), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hρ0 z)
    linarith [perturb_le_rpow_mul ha.le (he z), mul_rpow_sub_one_le ha.le (he z)]
  have h4 : R₀ / 2 * ((∫ z, roundDensity z * perturb a (e z)) - ∫ z, roundDensity z * e z) ≤
      |R₀| / 2 * θ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left (h3.trans hS) (by positivity)
  have h5 : K' * ((a - 1) * S) ≤ K' * θ := mul_le_mul_of_nonneg_left hS hK'
  have h6 : K' * ∫ z, |φ z| ≤ K' * θ := mul_le_mul_of_nonneg_left hφ hK'
  have h7 : (2 * K' + |R₀| / 2 + 1) * θ ≤ η / 2 := hθM
  have h8 : 0 ≤ θ := by linarith
  linarith

end Riemannian.Width

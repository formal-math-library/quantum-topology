/-
The Hopf density of a critical map of small entropy is small.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.HopfModulus
import Canon.Lemmas.Riemannian.Surgery.Width.Perturbed

/-!
# The Hopf density vanishes as the perturbation does

For a map of exponent `a = 1 + ε` with energy density `e` against the round area, Hopf density
`Φ` and weighted Hopf density `F` solving `∂̄F = ∂h + k` with a right-hand side of order `ε`, the
Cauchy estimate applies with `L = exp (2 √θ / ε)`: cutting `e` off at `L` and the weight cost
little when `ε` times the entropy is at most `θ`, and a derivative polynomial in `L / ε` costs
`O(√θ)` after multiplication by `ε`.

## Main results

* `Riemannian.Width.exists_hopf_vanish`: the Hopf density is small on the unit disc.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace Riemannian.Width

/-- The exponential of a non-positive number is small. -/
theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-- The logarithm of the derivative bound, times `ε`, is small. -/
theorem mul_log_bound_le {A ε θ : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hεθ : ε ≤ θ) (hθ : θ ≤ 1) (N : ℕ) :
    ε * (1 + Real.log (A * (Real.exp (2 * Real.sqrt θ / ε) / ε) ^ N)) ≤
      (1 + A + 4 * N) * Real.sqrt θ := by
  have hθ0 : 0 < θ := hε.trans_le hεθ
  have hsq : θ ≤ Real.sqrt θ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt θ := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / Real.sqrt ε by positivity)
    rw [one_div, Real.log_inv, Real.log_sqrt hε.le] at h
    rw [one_div, Real.log_inv]
    have h2 : -Real.log ε ≤ 2 * (Real.sqrt ε)⁻¹ := by linarith
    calc ε * -Real.log ε ≤ ε * (2 * (Real.sqrt ε)⁻¹) := mul_le_mul_of_nonneg_left h2 hε.le
      _ = 2 * Real.sqrt ε := by
          field_simp
          rw [Real.sq_sqrt hε.le]
      _ ≤ 2 * Real.sqrt θ := by gcongr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (Real.exp_ne_zero _) hε.ne', Real.log_exp]
  have hlA := Real.log_le_sub_one_of_pos (show (0 : ℝ) < A by linarith)
  have h1 : ε * (2 * Real.sqrt θ / ε) = 2 * Real.sqrt θ := by field_simp
  rw [one_div, Real.log_inv] at hs
  have h2 : ε * (1 + Real.log A) ≤ Real.sqrt θ * A :=
    (mul_le_mul_of_nonneg_left (by linarith) hε.le).trans
      (mul_le_mul_of_nonneg_right (hεθ.trans hsq) (by linarith))
  have hN := N.cast_nonneg (α := ℝ)
  nlinarith

/-- A function integrable against the round density is measurable. -/
theorem aestronglyMeasurable_of_roundDensity {e : ℂ → ℝ}
    (h : Integrable fun z => roundDensity z * e z) : AEStronglyMeasurable e volume :=
  ((continuous_roundDensity.inv₀ fun z => (roundDensity_pos z).ne').aestronglyMeasurable.mul
    h.aestronglyMeasurable).congr (Eventually.of_forall fun z => by
      show (roundDensity z)⁻¹ * (roundDensity z * e z) = e z
      rw [← mul_assoc, inv_mul_cancel₀ (roundDensity_pos z).ne', one_mul])

/-- **The Hopf density is small.**  For every bound `E`, derivative bound `A (L/ε) ^ N` and `η`
there is `θ`: if `ε = a - 1 ≤ θ`, `ε` times the entropy is at most `θ`, `F` is the weighted Hopf
density with a weak equation `∂̄F = ∂h + k` whose right-hand side is at most `ε E`, and translates
of `Φ L / (L + e)` move by at most `‖y‖ A (L/ε) ^ N`, then `∫ ‖Φ‖ ≤ η` on the unit disc. -/
theorem exists_hopf_vanish {η : ℝ} (hη : 0 < η) (E : ℝ) {A : ℝ} (hA : 1 ≤ A) (N : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (a : ℝ) (e : ℂ → ℝ) (Φ F h k : ℂ → ℂ), 1 < a → a - 1 ≤ θ →
      (∀ z, 0 ≤ e z) → Integrable (fun z => roundDensity z * e z) →
      (∫ z, roundDensity z * e z) ≤ E →
      Integrable (fun z => roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))) →
      (a - 1) * (∫ z, roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z))) ≤ θ →
      Integrable Φ → (∀ z, ‖Φ z‖ ≤ roundDensity z * e z) →
      (∀ z, ‖F z - Φ z‖ ≤ roundDensity z * (e z * ((1 + 2 * e z) ^ (a - 1) - 1))) →
      Integrable F → Integrable h → Integrable k → (∫ z, ‖F z‖) ≤ E →
      (∫ z, (‖h z‖ + ‖k z‖)) ≤ (a - 1) * E →
      (∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, F x * wirtingerBar ψ x = (∫ x, h x * wirtinger ψ x) - ∫ x, k x * ψ x) →
      (∀ L : ℝ, 1 ≤ L → ∀ y : ℂ, ‖y‖ ≤ 1 → ∫ z in closedBall (0 : ℂ) 1,
        ‖((L / (L + e z) : ℝ) : ℂ) * Φ z - ((L / (L + e (z - y)) : ℝ) : ℂ) * Φ (z - y)‖ ≤
          ‖y‖ * (A * (L / (a - 1)) ^ N)) →
      ∫ z in closedBall (0 : ℂ) 1, ‖Φ z‖ ≤ η := by
  obtain ⟨θ₀, hθ₀, hsmall⟩ := exists_hopf_small (half_pos hη) E
  set E' := max E 0
  have hlim : Tendsto
      (fun θ => θ + 4 * Real.sqrt θ * (1 + E') + E' * ((1 + A + 4 * (N : ℝ)) * Real.sqrt θ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous fun θ =>
        θ + 4 * Real.sqrt θ * (1 + E') + E' * ((1 + A + 4 * (N : ℝ)) * Real.sqrt θ) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto 0)
  obtain ⟨θ, hθs, hθpos, hθ1⟩ := ((hlim.eventually (eventually_le_nhds
    (lt_min hθ₀ (half_pos hη)))).and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (zero_lt_one' ℝ))))).exists
  replace hθpos : 0 < θ := hθpos
  obtain ⟨hθs₀, hθs₁⟩ := le_min_iff.1 hθs
  have hE'0 : 0 ≤ E' := le_max_right _ _
  refine ⟨θ, hθpos, fun a e Φ F h k ha haθ he hei heE hSi hS hΦi hΦ hFΦ hFi hhi hki hFE hhk
    heq hmod => ?_⟩
  set ε := a - 1 with hε
  have hε0 : 0 < ε := by linarith
  set M := Real.sqrt θ / ε with hM
  have hM0 : 0 < M := by positivity
  set L := Real.exp (2 * Real.sqrt θ / ε) with hL
  have hL1 : 1 ≤ L := Real.one_le_exp (by positivity)
  set S := fun z => roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z)) with hSdef
  have hS0 : ∀ z, 0 ≤ S z := fun z => mul_nonneg (roundDensity_pos z).le
    (mul_nonneg (Real.rpow_nonneg (by linarith [he z]) _) (Real.log_nonneg (by linarith [he z])))
  -- the weight
  have hwt : ∀ z, ‖F z - Φ z‖ ≤ ε * S z := fun z => (hFΦ z).trans (by
    refine (mul_le_mul_of_nonneg_left (mul_rpow_sub_one_le ha.le (he z))
      (roundDensity_pos z).le).trans_eq ?_
    simp only [hSdef]
    ring)
  -- the cut-off
  set g := fun z => ((L / (L + e z) : ℝ) : ℂ) * Φ z with hg
  set P := fun z => M⁻¹ * S z + Real.exp M / L * (roundDensity z * e z) with hP
  have hcut : ∀ z, ‖Φ z - g z‖ ≤ P z := fun z => by
    have hLe : 0 < L + e z := by linarith [he z]
    have hfac : Φ z - g z = ((e z / (L + e z) : ℝ) : ℂ) * Φ z := by
      have hne : ((L + e z : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hLe.ne'
      simp only [hg]
      push_cast at hne ⊢
      field_simp
      ring
    rw [hfac, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (he z) hLe.le)]
    have hρ := (roundDensity_pos z).le
    have h2 := mul_div_add_le_entropy (he z) (zero_lt_one.trans_le hL1) hM0
    have h3 : e z * Real.log (1 + e z) ≤ (1 + 2 * e z) ^ a * Real.log (1 + 2 * e z) :=
      mul_le_mul (le_trans (by linarith [he z]) (Real.self_le_rpow_of_one_le (by linarith [he z])
          ha.le))
        (Real.log_le_log (by linarith [he z]) (by linarith [he z]))
        (Real.log_nonneg (by linarith [he z])) (Real.rpow_nonneg (by linarith [he z]) _)
    calc e z / (L + e z) * ‖Φ z‖ ≤ e z / (L + e z) * (roundDensity z * e z) :=
          mul_le_mul_of_nonneg_left (hΦ z) (div_nonneg (he z) hLe.le)
      _ = roundDensity z * (e z * (e z / (L + e z))) := by ring
      _ ≤ roundDensity z * ((1 + 2 * e z) ^ a * Real.log (1 + 2 * e z) / M +
          e z * (Real.exp M / L)) :=
          mul_le_mul_of_nonneg_left (h2.trans (add_le_add
            (div_le_div_of_nonneg_right h3 hM0.le) le_rfl)) hρ
      _ = P z := by simp only [hP, hSdef]; ring
  have hPi : Integrable P := (hSi.const_mul _).add (hei.const_mul _)
  have hP0 : ∀ z, 0 ≤ P z := fun z => (norm_nonneg _).trans (hcut z)
  have hgm : AEStronglyMeasurable g volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((aestronglyMeasurable_of_roundDensity hei).aemeasurable.const_add L).const_div L
        ).aestronglyMeasurable).mul hΦi.aestronglyMeasurable
  have hgi : Integrable g := hΦi.norm.mono' hgm (Eventually.of_forall fun z => by
    simp only [hg, norm_mul, norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (zero_le_one.trans hL1) (by linarith [he z]))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one (by linarith [he z])).2 (by linarith [he z])))
  -- the integrals of the errors
  have hεθ : ε ≤ θ := haθ
  have hsq : θ ≤ Real.sqrt θ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hexp : Real.exp M / L ≤ Real.sqrt θ := by
    rw [hL, ← Real.exp_sub, show M - 2 * Real.sqrt θ / ε = -M by rw [hM]; ring]
    refine (exp_neg_le_inv hM0).trans ?_
    rw [hM, inv_div, div_le_iff₀ (by positivity), Real.mul_self_sqrt hθpos.le]
    exact hεθ
  have hIS : M⁻¹ * ∫ z, S z ≤ Real.sqrt θ := by
    rw [hM, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      Real.mul_self_sqrt hθpos.le]
    exact hS
  have hIP : ∫ z, P z ≤ Real.sqrt θ * (1 + E') := by
    rw [hP, integral_add (hSi.const_mul _) (hei.const_mul _), integral_const_mul,
      integral_const_mul, mul_add, mul_one]
    refine add_le_add hIS ?_
    calc Real.exp M / L * ∫ z, roundDensity z * e z ≤ Real.exp M / L * E' :=
          mul_le_mul_of_nonneg_left (heE.trans (le_max_left _ _)) (by positivity)
      _ ≤ Real.sqrt θ * E' := mul_le_mul_of_nonneg_right hexp hE'0
  have hIw : ∫ z, ‖F z - Φ z‖ ≤ θ := by
    refine (integral_mono (hFi.sub hΦi).norm (hSi.const_mul ε) hwt).trans ?_
    rw [integral_const_mul]
    exact hS
  -- the Cauchy estimate
  set l := Real.log (A * (L / ε) ^ N) with hl
  have hLε : 1 ≤ A * (L / ε) ^ N :=
    one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ ((one_le_div hε0).2 (by linarith)))
  have hFg : ∫ z in closedBall (0 : ℂ) 2, ‖F z - g z‖ ≤ θ + Real.sqrt θ * (1 + E') := by
    refine (setIntegral_le_integral (hFi.sub hgi).norm
      (Eventually.of_forall fun z => norm_nonneg _)).trans ?_
    refine (integral_mono (hFi.sub hgi).norm ((hFi.sub hΦi).norm.add hPi)
      fun z => (norm_sub_le_norm_sub_add_norm_sub (F z) (Φ z) (g z)).trans
        (add_le_add le_rfl (hcut z))).trans ?_
    rw [integral_add' (hFi.sub hΦi).norm hPi]
    exact add_le_add hIw hIP
  have hmain := hsmall F h k l hFi hhi hki (Real.log_nonneg hLε) heq hFE ?_ fun y hy => ?_
  · calc ∫ z in closedBall (0 : ℂ) 1, ‖Φ z‖
        ≤ ∫ z in closedBall (0 : ℂ) 1, (‖F z‖ + ‖F z - Φ z‖) :=
          setIntegral_mono hΦi.norm.integrableOn (hFi.norm.add (hFi.sub hΦi).norm).integrableOn
            fun z => by
              have := norm_sub_le_norm_sub_add_norm_sub (Φ z) (F z) 0
              simp only [sub_zero] at this
              linarith [norm_sub_rev (Φ z) (F z)]
      _ ≤ η / 2 + η / 2 := by
          have i1 : IntegrableOn (fun z => ‖F z‖) (closedBall (0 : ℂ) 1) := hFi.norm.integrableOn
          have i2 : IntegrableOn (fun z => ‖F z - Φ z‖) (closedBall (0 : ℂ) 1) :=
            (hFi.sub hΦi).norm.integrableOn
          rw [integral_add i1 i2]
          refine add_le_add hmain ((setIntegral_le_integral (hFi.sub hΦi).norm
            (Eventually.of_forall fun z => norm_nonneg _)).trans (hIw.trans ?_))
          nlinarith [Real.sqrt_nonneg θ, mul_nonneg hE'0 (mul_nonneg (Real.sqrt_nonneg θ)
            (show (0 : ℝ) ≤ 1 + A + 4 * N by positivity))]
      _ = η := add_halves η
  · have h1 := mul_log_bound_le hA hε0 hεθ hθ1 N
    have hl1 : 0 ≤ 1 + l := by linarith [Real.log_nonneg hLε]
    calc (∫ z, (‖h z‖ + ‖k z‖)) * (1 + l) ≤ E' * (ε * (1 + l)) := by
          rw [← mul_assoc, mul_comm E']
          exact mul_le_mul_of_nonneg_right
            (hhk.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε0.le)) hl1
      _ ≤ E' * ((1 + A + 4 * N) * Real.sqrt θ) := mul_le_mul_of_nonneg_left h1 hE'0
      _ ≤ θ₀ := by nlinarith [Real.sqrt_nonneg θ]
  · refine (modulus_of_near hFi.integrableOn hgi.integrableOn hFg hy (hmod L hL1 y hy)).trans ?_
    rw [hl, Real.exp_log (by linarith)]
    nlinarith [Real.sqrt_nonneg θ, mul_nonneg hE'0 (mul_nonneg (Real.sqrt_nonneg θ)
      (show (0 : ℝ) ≤ 1 + A + 4 * N by positivity))]

end Riemannian.Width

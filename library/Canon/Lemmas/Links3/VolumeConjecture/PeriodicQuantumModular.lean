/-
Quantum modularity of periodic functions.
-/
import Canon.Published3.VolumeConjecture.QuantumModular
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Quantum modularity of periodic functions

The series in the definition of quantum modularity depend on the value `γ ∞` only. For a function
`J` of period one it is enough to find a series for every matrix `γ`, as two matrices with the same
value at infinity differ by a sign and a translation.

## Main result

* `Published3.exists_isQuantumModular_of_periodic`
-/

open scoped Real MatrixGroups

open Filter Asymptotics

namespace Published3

/-- Two matrices with the same value at infinity differ by a sign and a translation. -/
theorem exists_translation {γ γ' : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) (hc' : γ' 1 0 ≠ 0)
    (h : (γ 0 0 : ℚ) / γ 1 0 = γ' 0 0 / γ' 1 0) :
    ∃ e m : ℤ, e * e = 1 ∧ γ 0 0 = e * γ' 0 0 ∧ γ 1 0 = e * γ' 1 0 ∧
      γ 0 1 = e * (γ' 0 1 + m * γ' 0 0) ∧ γ 1 1 = e * (γ' 1 1 + m * γ' 1 0) := by
  have h1 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have h2 : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
    have := γ'.det_coe
    rwa [Matrix.det_fin_two] at this
  have h3 : γ 0 0 * γ' 1 0 = γ' 0 0 * γ 1 0 := by
    rw [div_eq_div_iff (by exact_mod_cast hc) (by exact_mod_cast hc')] at h
    exact_mod_cast h
  generalize γ 0 0 = a at *
  generalize γ 0 1 = b at *
  generalize γ 1 0 = c at *
  generalize γ 1 1 = d at *
  generalize γ' 0 0 = a' at *
  generalize γ' 0 1 = b' at *
  generalize γ' 1 0 = c' at *
  generalize γ' 1 1 = d' at *
  have ha : a = (a * d' - b' * c) * a' := by linear_combination -a * h2 - b' * h3
  have hcc : c = (a * d' - b' * c) * c' := by linear_combination -c * h2 - d' * h3
  have he : (a * d' - b' * c) * (a' * d - b * c') = 1 := by
    linear_combination h1 - d * ha + b * hcc
  have hee : a' * d - b * c' = a * d' - b' * c := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 he with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5]
  rw [hee] at he
  refine ⟨a * d' - b' * c, (a * d' - b' * c) * (b * d' - b' * d), he, ha, hcc, ?_, ?_⟩
  · linear_combination -b * h2 + b' * hee - a' * (b * d' - b' * d) * he
  · linear_combination -d * h2 + d' * hee - c' * (b * d' - b' * d) * he

/-- The small parameter is eventually not zero. -/
theorem eventually_modularityParameter_ne_zero (γ : SL(2, ℤ)) :
    ∀ᶠ x : ℚ in atTop, modularityParameter γ x ≠ 0 := by
  filter_upwards [eventually_gt_atTop (-((γ 1 1 : ℚ) / γ 1 0))] with x hx
  have h : x + (γ 1 1 : ℚ) / γ 1 0 ≠ 0 := by linarith
  exact div_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast h)

/-- The leading part is not zero if the parameter is not. -/
theorem modularityFactor_ne_zero {V ħ : ℂ} (h : ħ ≠ 0) : modularityFactor V ħ ≠ 0 :=
  mul_ne_zero (fun h1 => (div_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) h) ((Complex.cpow_eq_zero_iff _ _).1 h1).1)
    (Complex.exp_ne_zero _)

/-- The expansion at one matrix. -/
theorem IsQuantumModular.isBigO {J : ℚ → ℂ} {V : ℂ} {C : ℚ → ℂ} {D : ℚ → ℕ → ℂ}
    (h : IsQuantumModular J V C D) {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) (M N : ℕ) :
    (fun x : ℚ =>
      J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x /
          modularityFactor V (modularityParameter γ x) -
        ∑ n ∈ Finset.range M, C (γ 0 0 / γ 1 0) * D (γ 0 0 / γ 1 0) n * modularityParameter γ x ^ n)
      =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N}] fun x => modularityParameter γ x ^ M := by
  obtain ⟨K, hK⟩ := h (γ 0 0 / γ 1 0) M N
  refine .of_bound (‖C (γ 0 0 / γ 1 0)‖ * K) ?_
  filter_upwards [hK γ hc rfl, (eventually_modularityParameter_ne_zero γ).filter_mono inf_le_left]
    with x ⟨e, he, h1⟩ h0
  rw [h1, mul_assoc, mul_div_cancel_left₀ _ (modularityFactor_ne_zero h0), mul_add, Finset.mul_sum]
  simp only [mul_assoc, add_sub_cancel_left, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

/-- **A periodic function is quantum modular if there is a series for every matrix.** -/
theorem exists_isQuantumModular_of_periodic {J : ℚ → ℂ} {V : ℂ}
    (hJ : ∀ (x : ℚ) (m : ℤ), J (x + m) = J x)
    (h : ∀ γ : SL(2, ℤ), γ 1 0 ≠ 0 → ∃ φ : ℕ → ℂ, φ 0 ≠ 0 ∧ ∀ M N : ℕ,
      (fun x : ℚ =>
        J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x /
            modularityFactor V (modularityParameter γ x) -
          ∑ n ∈ Finset.range M, φ n * modularityParameter γ x ^ n)
        =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N}] fun x => modularityParameter γ x ^ M) :
    ∃ D : ℚ → ℕ → ℂ, (∀ α, D α 0 ≠ 0) ∧ IsQuantumModular J V 1 D := by
  suffices H : ∀ α : ℚ, ∃ φ : ℕ → ℂ, φ 0 ≠ 0 ∧ ∀ M N : ℕ, ∃ K : ℝ, ∀ γ : SL(2, ℤ), γ 1 0 ≠ 0 →
      (γ 0 0 : ℚ) / γ 1 0 = α → ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N}, ∃ e : ℂ,
        ‖e‖ ≤ K * ‖modularityParameter γ x‖ ^ M ∧
          J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x =
            modularityFactor V (modularityParameter γ x) * 1 *
              (∑ n ∈ Finset.range M, φ n * modularityParameter γ x ^ n + e) by
    choose D h0 hD using H
    exact ⟨D, h0, hD⟩
  intro α
  by_cases hex : ∃ γ' : SL(2, ℤ), γ' 1 0 ≠ 0 ∧ (γ' 0 0 : ℚ) / γ' 1 0 = α
  swap
  · exact ⟨fun _ => 1, one_ne_zero, fun _ _ => ⟨0, fun γ hc hγ => (hex ⟨γ, hc, hγ⟩).elim⟩⟩
  obtain ⟨γ', hc', hα⟩ := hex
  obtain ⟨φ, hφ, h⟩ := h γ' hc'
  refine ⟨φ, hφ, fun M N => ?_⟩
  obtain ⟨K, hK⟩ := (h M N).bound
  refine ⟨K, fun γ hc hγ => ?_⟩
  obtain ⟨e, m, he, h00, h10, h01, h11⟩ := exists_translation hc hc' (hγ.trans hα.symm)
  have he1 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hpar : ∀ x : ℚ, modularityParameter γ x = modularityParameter γ' (x + m) := fun x => by
    have h1 : (γ 1 1 : ℂ) / γ 1 0 = m + γ' 1 1 / γ' 1 0 := by
      have h2 : (γ' 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc'
      have h3 : (e : ℂ) ≠ 0 := by exact_mod_cast he1
      rw [h10, h11]
      push_cast
      field_simp
      ring
    rw [modularityParameter, modularityParameter, h1]
    push_cast
    rw [add_assoc]
  have hmoeb : ∀ x : ℚ, ((γ 0 0 : ℚ) * x + γ 0 1) / (γ 1 0 * x + γ 1 1) =
      (γ' 0 0 * (x + m : ℚ) + γ' 0 1) / (γ' 1 0 * (x + m : ℚ) + γ' 1 1) := fun x => by
    rw [h00, h01, h10, h11, ← mul_div_mul_left (γ' 0 0 * (x + m : ℚ) + γ' 0 1) _
      (show (e : ℚ) ≠ 0 by exact_mod_cast he1)]
    push_cast
    congr 1 <;> ring
  have htend : Tendsto (fun x : ℚ => x + m) (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N})
      (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N}) := by
    refine tendsto_inf.2 ⟨(tendsto_atTop_add_const_right _ _ tendsto_id).mono_left inf_le_left,
      tendsto_principal.2 (mem_inf_of_right fun x hx => ?_)⟩
    have h1 := Rat.add_den_dvd x (m : ℚ)
    rw [Rat.den_intCast, mul_one] at h1
    exact (Nat.le_of_dvd x.den_pos h1).trans hx
  filter_upwards [htend.eventually hK,
    (eventually_modularityParameter_ne_zero γ).filter_mono inf_le_left] with x h1 h0
  refine ⟨_, by rwa [norm_pow, ← hpar] at h1, ?_⟩
  rw [hmoeb, hJ, mul_one, add_sub_cancel, mul_div_cancel₀ _ (modularityFactor_ne_zero h0)]

end Published3

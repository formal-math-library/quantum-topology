/-
Quantum modularity and the expansions at the cusps.
-/
import Canon.Lemmas.Links3.VolumeConjecture.PeriodicQuantumModular
import Canon.VolumeConjecture.Modularity.Proofs.StatementAssembly

/-!
# Quantum modularity and the expansions at the cusps

The proofs on the modularity of the Kashaev invariant expand a function `J` at the cusp `a / c`
along the classes `ρ + k`, in powers of `M = c x + d` in place of `ħ = 2 π i c / M`.  For a function
with period one this is quantum modularity.

## Main results

* `Published3.Links.QuantumModular.factor_eq`: the leading part of the expansions.
* `Published3.Links.QuantumModular.hasCuspExpansion_iff`: the expansions at the cusps are quantum
  modularity with the rate `2 π i r`.
-/

open VolumeConjecture.ModularityAux Filter Asymptotics Complex
open scoped Real MatrixGroups

namespace Published3.Links.QuantumModular

variable {γ : SL(2, ℤ)} {c : ℕ} {x : ℚ} {J : ℚ → ℂ} {r : ℂ}

/-- The constant by which the leading parts of the expansions differ. -/
noncomputable def ratio (c : ℕ) : ℂ :=
  (-I) ^ (3 / 2 : ℂ) / (((c : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)

theorem ratio_ne_zero (hc : 0 < c) : ratio c ≠ 0 :=
  div_ne_zero (by simp [cpow_eq_zero_iff])
    (ofReal_ne_zero.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hc) _).ne')

/-- The small parameter of the expansions. -/
theorem parameter_eq (hc : 0 < c) (hγ : γ 1 0 = c) :
    modularityParameter γ x = 2 * π * I * c / (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) := by
  have h : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have e : (x : ℂ) + (γ 1 1 : ℂ) / (c : ℂ) = (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) / c := by
    push_cast
    field_simp
  rw [modularityParameter, hγ, Int.cast_natCast, e, div_div_eq_mul_div]

/-- The leading part of the expansions. -/
theorem factor_eq (hc : 0 < c) (hγ : γ 1 0 = c) (hx : 0 < c * x + γ 1 1) :
    modularityFactor (2 * π * I * r) (modularityParameter γ x) =
      ratio c * (exp (r * (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) / c) *
        ((((c * x + γ 1 1 : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
  rw [modularityFactor, parameter_eq hc hγ, ratio]
  have hM : (0 : ℝ) < ((c * x + γ 1 1 : ℚ) : ℝ) := Rat.cast_pos.2 hx
  generalize ((c * x + γ 1 1 : ℚ) : ℝ) = M at hM
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have h : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have e1 : (2 * π / (2 * π * I * c / M) : ℂ) = ((M / c : ℝ) : ℂ) * -I := by
    push_cast
    field_simp
    simp
  have e2 : (2 * π * I * r / (2 * π * I * c / M) : ℂ) = r * M / c := by
    field_simp
  have e3 : (((M / c : ℝ) : ℂ) * -I) ^ (3 / 2 : ℂ) =
      (((M / c) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (-I) ^ (3 / 2 : ℂ) := by
    have h0 : ((M / c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (div_pos hM hc').ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero h0 (neg_ne_zero.2 I_ne_zero)),
      log_ofReal_mul (div_pos hM hc') (neg_ne_zero.2 I_ne_zero), add_mul, exp_add,
      ← cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), ofReal_cpow (div_pos hM hc').le,
      cpow_def_of_ne_zero h0, ofReal_log (div_pos hM hc').le]
    norm_num
  rw [e1, e2, e3, Real.div_rpow hM.le hc'.le, ofReal_div]
  ring

/-- The errors of the two expansions are proportional. -/
theorem error_eq (hc : 0 < c) (hγ : γ 1 0 = c) (hx : 0 < c * x + γ 1 1) {φ κ : ℕ → ℂ}
    (h : ∀ k, κ k = ratio c * φ k * (2 * π * I * c) ^ k) (j : ℂ) (n : ℕ) :
    j / J x / modularityFactor (2 * π * I * r) (modularityParameter γ x) -
        ∑ k ∈ Finset.range n, φ k * modularityParameter γ x ^ k =
      (ratio c)⁻¹ * (j / (J x * exp (r * (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) / c) *
              ((((c * x + γ 1 1 : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
          ∑ i ∈ Finset.range n, κ i / (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) ^ i) := by
  have h0 := ratio_ne_zero hc
  rw [factor_eq hc hγ hx, parameter_eq hc hγ, mul_sub, Finset.mul_sum]
  congr 1
  · rw [div_div, mul_left_comm, mul_assoc, ← div_div_eq_mul_div]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, div_pow]
    field_simp

/-- The two errors have the same order. -/
theorem isBigO_iff (hc : 0 < c) (hγ : γ 1 0 = c) {φ κ : ℕ → ℂ}
    (h : ∀ k, κ k = ratio c * φ k * (2 * π * I * c) ^ k) (n : ℕ) {l : Filter ℚ} (hl : l ≤ atTop) :
    (fun x : ℚ => J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x /
          modularityFactor (2 * π * I * r) (modularityParameter γ x) -
        ∑ k ∈ Finset.range n, φ k * modularityParameter γ x ^ k) =O[l]
      (fun x => modularityParameter γ x ^ n) ↔
    (fun x : ℚ => J ((γ 0 0 * x + γ 0 1) / (c * x + γ 1 1)) /
          (J x * exp (r * (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) / c) *
            ((((c * x + γ 1 1 : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
        ∑ i ∈ Finset.range n, κ i / (((c * x + γ 1 1 : ℚ) : ℝ) : ℂ) ^ i) =O[l]
      fun x : ℚ => (((c * x + γ 1 1 : ℚ) : ℝ) ^ n)⁻¹ := by
  have hpos : ∀ᶠ x : ℚ in l, 0 < c * x + γ 1 1 :=
    ((tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop (Nat.cast_pos.2 hc))).eventually_gt_atTop 0).filter_mono hl
  have h2 : (2 * π * I * c : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (mul_ne_zero two_pi_I_ne_zero (Nat.cast_ne_zero.2 hc.ne'))
  have h3 : (fun x => modularityParameter γ x ^ n) =
      fun x => (2 * π * I * c) ^ n * (((((c * x + γ 1 1 : ℚ) : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
    funext x
    rw [parameter_eq hc hγ, div_pow, div_eq_mul_inv, ofReal_inv, ofReal_pow]
  rw [h3, isBigO_const_mul_right_iff h2, isBigO_ofReal_right]
  refine (isBigO_congr ?_ EventuallyEq.rfl).trans
    (isBigO_const_mul_left_iff (inv_ne_zero (ratio_ne_zero hc)))
  filter_upwards [hpos] with x hx
  rw [hγ, Int.cast_natCast, error_eq hc hγ hx h]

/-- **For a function with period one the expansions at the cusps are quantum modularity** with
series whose constant terms are not zero. -/
theorem hasCuspExpansion_iff (hJ : ∀ x, J (x + 1) = J x) :
    HasCuspExpansion J r ↔
      ∃ D : ℚ → ℕ → ℂ, (∀ α, D α 0 ≠ 0) ∧ IsQuantumModular J (2 * π * I * r) 1 D := by
  have hper : ∀ (x : ℚ) (j : ℤ), J (x + j) = J x := fun x j => by
    simpa using Function.Periodic.int_mul (f := J) (c := 1) hJ j x
  refine ⟨fun h => exists_isQuantumModular_of_periodic hper fun γ hγ => ?_,
    fun ⟨D, h0, h⟩ a b e c hc hdet => ?_⟩
  · wlog hpos : 0 < γ 1 0 generalizing γ
    · obtain ⟨φ, h0, hφ⟩ := this (-γ) (by simpa using hγ) (by simp; omega)
      refine ⟨φ, h0, fun n D => ?_⟩
      have e1 : ∀ x : ℚ, modularityParameter (-γ) x = modularityParameter γ x := fun x => by
        simp [modularityParameter, neg_div_neg_eq]
      have e2 : ∀ x : ℚ, ((-γ) 0 0 * x + (-γ) 0 1) / ((-γ) 1 0 * x + (-γ) 1 1) =
          (γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1) := fun x => by
        rw [← neg_div_neg_eq]
        simp
        ring_nf
      simpa only [e1, e2] using hφ n D
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hc0 : 0 < c := by omega
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * c = 1 := by
      rw [← hc, ← Matrix.det_fin_two]
      exact γ.det_coe
    obtain ⟨κ, h0, hκ⟩ := h _ _ _ c hc0 hdet
    refine ⟨fun k => κ k / (ratio c * (2 * π * I * c) ^ k), ?_, fun n D => ?_⟩
    · simp [h0, ratio_ne_zero hc0]
    · refine (isBigO_iff hc0 hc (κ := κ) (fun k => ?_) n inf_le_left).2
        (HasCuspExpansion.isBigO_atTop hper hκ D n)
      have h1 := ratio_ne_zero hc0
      have h2 := mul_ne_zero two_pi_I_ne_zero (Nat.cast_ne_zero (R := ℂ).2 hc0.ne')
      field_simp
  · set γ : SL(2, ℤ) := ⟨!![a, b; c, e], by rw [Matrix.det_fin_two_of, hdet]⟩
    have hc1 : γ 1 0 = c := rfl
    set φ := D (γ 0 0 / γ 1 0)
    replace h0 : φ 0 ≠ 0 := h0 _
    have hφ := h.isBigO (γ := γ) (by rw [hc1]; exact_mod_cast hc.ne')
    simp only [Pi.one_apply, one_mul] at hφ
    refine ⟨fun k => ratio c * φ k * (2 * π * I * c) ^ k, ?_, fun ρ m => ?_⟩
    · simp [h0, ratio_ne_zero hc]
    · have h1 := (isBigO_iff hc hc1 (fun _ => rfl) m inf_le_left).1 (hφ m ρ.den)
      have h2 : Tendsto (fun k : ℕ => ρ + k) atTop (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ ρ.den}) :=
        tendsto_inf.2 ⟨tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop,
          tendsto_principal.2 (Eventually.of_forall fun k => (Rat.add_natCast_den ρ k).le)⟩
      have h3 := h1.comp_tendsto h2
      have h4 : ∀ k : ℕ, J (ρ + k) = J ρ := fun k => by exact_mod_cast hper ρ k
      simp only [Function.comp_def, h4] at h3
      exact h3

end Published3.Links.QuantumModular

/-
The loop Cartan elements on a joint eigenvector of the Cartan currents of the Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.ShiftOperator

/-!
# Joint eigenvectors

If `ξ_i(u)` acts on a vector by `∏ (u - a) / ∏ (u - b)`, then `(q_i - q_i⁻¹) H_{i,n}` acts on it by
`(∑ exp(2πinb) - ∑ exp(2πina)) / n`, the logarithm of the function of `z` with the zeros
`exp(2πia)` and the poles `exp(2πib)`.

## Main results

* `QuantumGroup.Yangian.IsGTLAction.h_smul_of_eigenvector`
-/

noncomputable section

open Finset
open scoped Real

namespace QuantumGroup.GTL

open PowerSeries

/-- The logarithmic derivative of `∏ (1 - a t)`. -/
theorem derivative_prod_one_sub (A : Multiset ℂ) :
    derivative ℂ (A.map fun a => 1 - C a * (X : PowerSeries ℂ)).prod =
      -(PowerSeries.mk fun m => (A.map (· ^ (m + 1))).sum) *
        (A.map fun a => 1 - C a * (X : PowerSeries ℂ)).prod := by
  induction A using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    rw [show (PowerSeries.mk fun _ : ℕ => (0 : ℂ)) = 0 from PowerSeries.ext fun n => by simp]
    simp
  | cons a A ih =>
    have ha : (PowerSeries.mk fun m => a ^ (m + 1)) * (1 - C a * (X : PowerSeries ℂ)) = C a := by
      ext n
      rcases n with _ | n
      · simp
      · rw [mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_succ_mul_X, coeff_mk,
          coeff_mk, coeff_C, if_neg n.succ_ne_zero]
        ring
    have hs : (PowerSeries.mk fun m => ((a ::ₘ A).map (· ^ (m + 1))).sum) =
        (PowerSeries.mk fun m => a ^ (m + 1)) + PowerSeries.mk fun m => (A.map (· ^ (m + 1))).sum :=
      PowerSeries.ext fun n => by simp
    have hd : derivative ℂ (1 - C a * (X : PowerSeries ℂ)) = -C a := by
      simp [Derivation.leibniz, derivative_C]
    rw [hs, Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, ih, hd, smul_eq_mul,
      smul_eq_mul]
    linear_combination (A.map fun a => 1 - C a * (X : PowerSeries ℂ)).prod * ha

/-- The logarithm of `∏ (1 - a t) / ∏ (1 - b t)`. -/
theorem logCoeff_of_mul_prod {S : ℕ → ℂ} (h0 : S 0 = 1) {A B : Multiset ℂ}
    (h : PowerSeries.mk S * (B.map fun b => 1 - C b * (X : PowerSeries ℂ)).prod =
      (A.map fun a => 1 - C a * (X : PowerSeries ℂ)).prod) (p : ℕ) :
    ((p : ℂ) + 1) * logCoeff S (p + 1) =
      (B.map (· ^ (p + 1))).sum - (A.map (· ^ (p + 1))).sum := by
  set N : Multiset ℂ → PowerSeries ℂ := fun A =>
    PowerSeries.mk fun m => (A.map (· ^ (m + 1))).sum
  set F := PowerSeries.mk S
  set L : PowerSeries ℂ := PowerSeries.mk fun m => ((m : ℂ) + 1) * logCoeff S (m + 1)
  have hF : F ≠ 0 := fun e => one_ne_zero
    (h0.symm.trans ((coeff_mk 0 S).symm.trans (by rw [show PowerSeries.mk S = 0 from e, map_zero])))
  have hB : (B.map fun b => 1 - C b * (X : PowerSeries ℂ)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun hmem => by
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 hmem
      simpa using congrArg constantCoeff hb
  have h1 : derivative ℂ F = L * F := by
    ext n
    have := logCoeff_spec h0 (n + 1)
    rw [sum_range_succ', Nat.cast_zero, zero_smul, add_zero] at this
    rw [coeff_derivative, coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_comm]
    simpa [L, F, mul_assoc] using this
  have h2 := congrArg (derivative ℂ) h
  rw [Derivation.leibniz, derivative_prod_one_sub, derivative_prod_one_sub, ← h, h1, smul_eq_mul,
    smul_eq_mul] at h2
  have h3 : L = N B - N A := by
    refine mul_right_cancel₀ (mul_ne_zero hF hB) ?_
    linear_combination h2
  simpa [L, N] using congrArg (coeff p) h3

/-- The operators of a logarithm on a joint eigenvector. -/
theorem logCoeff_apply_of_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : ℕ → Module.End ℂ V} {s : ℕ → ℂ} {v : V} (h : ∀ n, S n v = s n • v) (n : ℕ) :
    logCoeff S n v = logCoeff s n • v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [logCoeff]
    | succ n =>
      rw [logCoeff, logCoeff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, h,
        sub_smul, smul_eq_mul, mul_smul, sum_smul]
      congr 2
      refine sum_congr rfl fun m _ => ?_
      rw [LinearMap.smul_apply, Module.End.mul_apply, h, map_smul, ih m.1 m.2, smul_smul, smul_smul,
        smul_eq_mul]
      congr 1
      ring

/-- A sum of exponentials, without the constant terms. -/
theorem hasSum_exp_multiset (w : ℂ) (B : Multiset ℂ) :
    HasSum (fun p : ℕ => w ^ (p + 1) / (p + 1).factorial * (B.map (· ^ (p + 1))).sum)
      ((B.map fun b => Complex.exp (w * b)).sum - B.card) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    have h := (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (w * b))
    rw [← Complex.exp_eq_exp_ℂ] at h
    have e : ((b ::ₘ B).map fun b => Complex.exp (w * b)).sum - ((b ::ₘ B).card : ℂ) =
        Complex.exp (w * b) - ∑ i ∈ range 1, ((i.factorial : ℂ)⁻¹ • (w * b) ^ i) +
          ((B.map fun b => Complex.exp (w * b)).sum - B.card) := by
      simp
      ring
    rw [e]
    refine (h.add ih).congr_fun fun p => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons, smul_eq_mul, mul_pow]
    ring

end QuantumGroup.GTL

namespace QuantumGroup.Yangian

open GTL PowerSeries

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] {c : Bool → I → ℂ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] {e : V ≃ₗ[ℂ] W}

/-- **The zeros and poles of an eigenvalue are exponentiated.**  If `ξ_i(u)` acts on `v` by
`∏ (u - a) / ∏ (u - b)`, with `a` in `A` and `b` in `B`, as many in each, then
`n (q_i - q_i⁻¹) H_{i,n}` acts on `v` by `∑ exp(2πib)ⁿ - ∑ exp(2πia)ⁿ`. -/
theorem IsGTLAction.h_smul_of_eigenvector [Fintype I]
    (he : @IsGTLAction I C ħ V _ _ _ _ W _ _ q _ c e) {i : I} {γ : ℕ → ℂ} {v : V}
    (hv : ∀ r, xiOp C ħ V i r v = γ r • v) {A B : Multiset ℂ} (hAB : A.card = B.card)
    (hγ : PowerSeries.mk (unitSeries ħ γ) *
        (B.map fun b => 1 - PowerSeries.C b * (X : PowerSeries ℂ)).prod =
      (A.map fun a => 1 - PowerSeries.C a * (X : PowerSeries ℂ)).prod) (n : {n : ℤ // n ≠ 0}) :
    ((n : ℂ) * ((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ))) •
        e.symm (QuantumAffine.h C q i n • e v) =
      ((B.map fun b => Complex.exp (2 * π * Complex.I * b) ^ (n : ℤ)).sum -
        (A.map fun a => Complex.exp (2 * π * Complex.I * a) ^ (n : ℤ)).sum) • v := by
  have := he.nonCongruent.1
  obtain ⟨g, hg⟩ := exists_isRegularizedProduct C ħ V (by simpa using he.irrational 0)
  have hsum := ((isGTLAction_iff_shiftOp he.nonCongruent he.q_eq he.irrational he.const hg e).1
    he).2.2.1 i n v
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  have hexp : ∀ D : Multiset ℂ, (D.map fun b => Complex.exp (2 * π * Complex.I * b) ^ (n : ℤ)) =
      D.map fun b => Complex.exp (2 * π * Complex.I * n * b) := fun D =>
    Multiset.map_congr rfl fun b _ => by
      rw [← Complex.exp_int_mul]
      congr 1
      ring
  have h1 := ((hasSum_exp_multiset (2 * π * Complex.I * n) B).sub
    (hasSum_exp_multiset (2 * π * Complex.I * n) A)).mul_right (φ v)
  have h2 := (hsum φ).mul_left (n : ℂ)
  have h3 := h2.unique (h1.congr_fun fun p => ?_)
  · rw [map_sub, LinearMap.map_smul φ, LinearMap.map_smul φ, hexp, hexp, sub_eq_zero, smul_eq_mul,
      smul_eq_mul, mul_assoc, h3, hAB]
    ring
  have hu : ∀ m, unitSeries ħ (xiSeq (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) i) m v =
      unitSeries ħ γ m • v := fun m => by
    cases m with
    | zero => simp
    | succ m =>
      rw [unitSeries_succ, unitSeries_succ, LinearMap.smul_apply, smul_eq_mul, mul_smul]
      exact congrArg _ (hv m)
  have hlog := logCoeff_of_mul_prod (unitSeries_zero ħ γ) hγ p
  rw [xiLogOp_eq, logCoeff_apply_of_eigenvector hu, map_smul, smul_eq_mul, ← mul_sub, ← hlog,
    Nat.factorial_succ]
  have hp : ((p : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero p
  have hf : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.factorial_ne_zero
  push_cast
  field_simp
  ring

end QuantumGroup.Yangian

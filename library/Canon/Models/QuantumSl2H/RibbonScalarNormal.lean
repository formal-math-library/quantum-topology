import Canon.Models.QuantumSl2H.RibbonScalarEval

noncomputable section

open PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace RibbonScalar

open RibbonAlg

theorem shiftS_zero (p : PR⟦X⟧) : shiftS 0 p = p := by
  ext n
  simp only [shiftS, coeff_map, shift_zero]

theorem Fq_eq : Fq = Fc * ev phiR := by
  rw [Fq, ev_phiR]

theorem Fq_mul_ev (p : PR⟦X⟧) : Fq * ev p = ev (shiftS 2 p) * Fq := by
  rw [Fq_eq, mul_assoc, (commute_ev phiR p).eq, ← mul_assoc, Fc_mul_ev, mul_assoc]

theorem ev_mul_E_pow (p : PR⟦X⟧) (m : ℕ) : ev p * E ^ m = E ^ m * ev (shiftS (2 * m) p) := by
  induction m with
  | zero => simp [shiftS_zero]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, ev_mul_E, ← mul_assoc, shiftS_shiftS, ← pow_succ,
      show (2 : ℚ) + 2 * m = 2 * ((m + 1 : ℕ) : ℚ) by push_cast; ring]

theorem E_pow_mul_ev (p : PR⟦X⟧) (m : ℕ) : E ^ m * ev p = ev (shiftS (-2 * m) p) * E ^ m := by
  induction m with
  | zero => simp [shiftS_zero]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, E_mul_ev, mul_assoc, shiftS_shiftS, ← pow_succ',
      show (-2 : ℚ) + -2 * m = -2 * ((m + 1 : ℕ) : ℚ) by push_cast; ring]

theorem Fq_pow_mul_ev (p : PR⟦X⟧) (m : ℕ) :
    Fq ^ m * ev p = ev (shiftS (2 * m) p) * Fq ^ m := by
  induction m with
  | zero => simp [shiftS_zero]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, Fq_mul_ev, mul_assoc, shiftS_shiftS, ← pow_succ',
      show (2 : ℚ) + 2 * m = 2 * ((m + 1 : ℕ) : ℚ) by push_cast; ring]

/-- `fe = (μ - (x + 1)²)/4`. -/
def feR : PR := (1 / 4 : ℚ) •
  (Polynomial.C Polynomial.X - (Polynomial.X + Polynomial.C (Polynomial.C 1)) ^ 2)

/-- `ef = (μ - (x - 1)²)/4`. -/
def efR : PR := (1 / 4 : ℚ) •
  (Polynomial.C Polynomial.X - (Polynomial.X + Polynomial.C (Polynomial.C (-1))) ^ 2)

/-- `Fq E = (μ - (x + 1)²)/4 · Φ(x + 2, μ)`. -/
def psiR : PR⟦X⟧ := C feR * shiftS 2 phiR

/-- `E Fq = (μ - (x - 1)²)/4 · Φ(x, μ)`. -/
def psi2R : PR⟦X⟧ := C efR * phiR

theorem ev0_feR : ev0 feR = fU * eU := by
  rw [Deform.four_fe, feR, ev0_smul, map_sub, map_pow, ev0_muP, ev0_xa, Deform.nu, Deform.hA,
    map_one]

theorem ev0_efR : ev0 efR = eU * fU := by
  rw [Deform.four_ef, efR, ev0_smul, map_sub, map_pow, ev0_muP, ev0_xa, Deform.nu, Deform.hA]

theorem Fq_mul_E : Fq * E = ev psiR := by
  rw [Fq_eq, mul_assoc, ev_mul_E, ← mul_assoc, psiR, map_mul, ev_C, ev0_feR, map_mul]
  rfl

theorem E_mul_Fq' : E * Fq = ev psi2R := by
  rw [Fq_eq, ← mul_assoc, psi2R, map_mul, ev_C, ev0_efR, map_mul]
  rfl

/-- `Π_{i<m} ψ(x + 2i)`. -/
def prodR (m : ℕ) : PR⟦X⟧ := ∏ i ∈ Finset.range m, shiftS (2 * i) psiR

/-- `Π_{i<m} ψ'(x - 2i)`. -/
def prod2R (m : ℕ) : PR⟦X⟧ := ∏ i ∈ Finset.range m, shiftS (-2 * i) psi2R

theorem Fq_pow_mul_E_pow (m : ℕ) : Fq ^ m * E ^ m = ev (prodR m) := by
  induction m with
  | zero => simp [prodR]
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc Fq, Fq_mul_E, ev_mul_E_pow, ← mul_assoc, ih,
      ← map_mul, prodR, prodR, Finset.prod_range_succ]

theorem E_pow_mul_Fq_pow (m : ℕ) : E ^ m * Fq ^ m = ev (prod2R m) := by
  induction m with
  | zero => simp [prod2R]
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc E, E_mul_Fq', ← mul_assoc, E_pow_mul_ev,
      mul_assoc, ih, ← map_mul, prod2R, prod2R, Finset.prod_range_succ, mul_comm]

/-- `Π_{i<m} K(x + 2(i+1))`, with `(Fq K)ᵐ = ev (this) Fqᵐ`. -/
def kProdR (m : ℕ) : PR⟦X⟧ := ∏ i ∈ Finset.range m, shiftS (2 * (i + 1)) (expX (1 / 8))

theorem K_eq : K = ev (expX (1 / 8)) := (ev_expX _).symm

theorem Kinv_eq : Kinv = ev (expX (-1 / 8)) := (ev_expX _).symm

theorem Fq_K_pow (m : ℕ) : (Fq * K) ^ m = ev (kProdR m) * Fq ^ m := by
  induction m with
  | zero => simp [kProdR]
  | succ m ih =>
    rw [pow_succ, ih, K_eq, mul_assoc, ← mul_assoc (Fq ^ m), ← pow_succ, Fq_pow_mul_ev,
      ← mul_assoc, ← map_mul, kProdR, kProdR, Finset.prod_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]

/-- The `m`-th term `θₘ (-1)ᵐ Π K(x+2(i+1)) · (g K⁻¹)(x + 2m) · Π ψ(x + 2i)` of the ribbon sum. -/
def ribTermR (m : ℕ) : PR⟦X⟧ := scR (thetaCoeff m) *
  ((-1) ^ m * (kProdR m * shiftS (2 * m) (gaussX * expX (-1 / 8)) * prodR m))

/-- `Σ_{m ≤ N} θₘ (-F K)ᵐ exp(-h H²/16) K⁻¹ Eᵐ` in `ℚ[μ][x]⟦h⟧`. -/
def ribbonR (N : ℕ) : PR⟦X⟧ := ∑ m ∈ Finset.range (N + 1), ribTermR m

theorem ribbonSum_eq (N : ℕ) : ribbonSum N = ev (ribbonR N) := by
  rw [ribbonSum, ribbonR, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ev ((-1) ^ m * (kProdR m * shiftS (2 * m) (gaussX * expX (-1 / 8)) * prodR m)) =
      (-1) ^ m * (ev (kProdR m) * (ev (shiftS (2 * m) (gaussX * expX (-1 / 8))) *
        (Fq ^ m * E ^ m))) := by
    rw [Fq_pow_mul_E_pow]
    simp only [map_mul, map_pow, map_neg, map_one, mul_assoc]
  rw [ribTermR, ← smul_ev, neg_pow, Fq_K_pow, Kinv_eq, ← ev_gaussX, ← map_mul ev gaussX, e]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc (Fq ^ m), Fq_pow_mul_ev]
  simp only [mul_assoc]

/-- `Π_{i<m} K⁻¹(x - 2i)`, with `(K⁻¹ E)ᵐ = ev (this) Eᵐ`. -/
def kinvProdR (m : ℕ) : PR⟦X⟧ := ∏ i ∈ Finset.range m, shiftS (-2 * i) (expX (-1 / 8))

theorem Kinv_E_pow (m : ℕ) : (Kinv * E) ^ m = ev (kinvProdR m) * E ^ m := by
  induction m with
  | zero => simp [kinvProdR]
  | succ m ih =>
    rw [pow_succ, ih, Kinv_eq, mul_assoc, ← mul_assoc (E ^ m), E_pow_mul_ev, mul_assoc,
      ← pow_succ, ← mul_assoc, ← map_mul, kinvProdR, kinvProdR, Finset.prod_range_succ]

/-- The `m`-th term `θₘ (-1)ᵐ Π K⁻¹(x-2i) · g(x - 2m) · Π ψ'(x - 2i)` of the Drinfeld sum. -/
def driTermR (m : ℕ) : PR⟦X⟧ := scR (thetaCoeff m) *
  ((-1) ^ m * (kinvProdR m * shiftS (-2 * m) gaussX * prod2R m))

/-- `Σ_{m ≤ N} θₘ (-K⁻¹ E)ᵐ exp(-h H²/16) Fqᵐ` in `ℚ[μ][x]⟦h⟧`. -/
def drinfeldR (N : ℕ) : PR⟦X⟧ := ∑ m ∈ Finset.range (N + 1), driTermR m

theorem drinfeldSum_eq (N : ℕ) : ∑ m ∈ Finset.range (N + 1),
    thetaCoeff m • ((-(Kinv * E)) ^ m * gaussU * Fq ^ m) = ev (drinfeldR N) := by
  rw [drinfeldR, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ev ((-1) ^ m * (kinvProdR m * shiftS (-2 * m) gaussX * prod2R m)) =
      (-1) ^ m * (ev (kinvProdR m) * (ev (shiftS (-2 * m) gaussX) * (E ^ m * Fq ^ m))) := by
    rw [E_pow_mul_Fq_pow]
    simp only [map_mul, map_pow, map_neg, map_one, mul_assoc]
  rw [driTermR, ← smul_ev, neg_pow, Kinv_E_pow, ← ev_gaussX, e]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc (E ^ m), E_pow_mul_ev]
  simp only [mul_assoc]

theorem drinfeldTrunc_eq (N : ℕ) : drinfeldTrunc N = ∑ m ∈ Finset.range (N + 1),
    thetaCoeff m • ((-(Kinv * E)) ^ m * gaussTrunc N * Fq ^ m) := by
  rw [drinfeldTrunc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [gaussTrunc, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (thetaCoeff m)]
  simp only [mul_assoc]

theorem drinfeldTrunc_sub_ev_mem (N : ℕ) :
    drinfeldTrunc N - ev (drinfeldR N) ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  have hg : gaussTrunc N - gaussU ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ UU) :=
    (mem_pow_smul_top_iff _ _).2 fun k hk => by rw [map_sub, coeff_gaussTrunc hk, sub_self]
  rw [drinfeldTrunc_eq, ← drinfeldSum_eq, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [← smul_sub, ← sub_mul, ← mul_sub]
  exact Submodule.smul_mem _ _ (Deform.mem_pow_mul (Deform.mul_mem_pow hg))

end RibbonScalar

end UhSl2

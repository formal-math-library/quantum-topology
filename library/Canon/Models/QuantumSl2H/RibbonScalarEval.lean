import Canon.Models.QuantumSl2H.RibbonSum
import Canon.Models.QuantumSl2H.RibbonFirst
import Canon.Models.QuantumSl2H.RMatEval

noncomputable section

open PowerSeries

namespace UhSl2

namespace RibbonScalar

/-- `ℚ[μ][x]`: polynomials in `x` (standing for `H`) over `ℚ[μ]` (standing for `4c + 1`). -/
abbrev PR : Type := Polynomial (Polynomial ℚ)

theorem commute_aeval_muU (a : Polynomial ℚ) (u : U) :
    Commute (Polynomial.aeval Deform.muU a) u := by
  induction a using Polynomial.induction_on with
  | C b => rw [Polynomial.aeval_C]; exact Algebra.commutes b u
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n b h =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact h.mul_left (Deform.commute_muU u)

/-- `p(x, μ) ↦ p(H, 4c + 1)` in `U`. -/
def ev0 : PR →+* U :=
  Polynomial.eval₂RingHom' (Polynomial.aeval Deform.muU : Polynomial ℚ →ₐ[ℚ] U).toRingHom hU
    fun a => commute_aeval_muU a hU

theorem ev0_X : ev0 Polynomial.X = hU := Polynomial.eval₂_X _ _

theorem ev0_C (a : Polynomial ℚ) : ev0 (Polynomial.C a) = Polynomial.aeval Deform.muU a :=
  Polynomial.eval₂_C _ _

theorem ev0_algebraMap (q : ℚ) : ev0 (algebraMap ℚ PR q) = algebraMap ℚ U q :=
  congrArg (fun f : ℚ →+* U => f q) (RingHom.ext_rat (ev0.comp (algebraMap ℚ PR)) _)

theorem ev0_smul (q : ℚ) (p : PR) : ev0 (q • p) = q • ev0 p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ev0_algebraMap]

theorem ev0_muP : ev0 (Polynomial.C Polynomial.X) = Deform.muU := by
  rw [ev0_C, Polynomial.aeval_X]

theorem ev0_xa (a : ℚ) :
    ev0 (Polynomial.X + Polynomial.C (Polynomial.C a)) = hU + algebraMap ℚ U a := by
  rw [map_add, ev0_X, ev0_C, Polynomial.aeval_C]

theorem commute_ev0 (p q : PR) : Commute (ev0 p) (ev0 q) := by
  simp only [Commute, SemiconjBy, ← map_mul, mul_comm]

/-- The shift `p(x) ↦ p(x + a)`. -/
def shift (a : ℚ) : PR →+* PR :=
  Polynomial.compRingHom (Polynomial.X + Polynomial.C (Polynomial.C a))

theorem shift_apply (a : ℚ) (p : PR) :
    shift a p = p.comp (Polynomial.X + Polynomial.C (Polynomial.C a)) := rfl

theorem shift_shift (a b : ℚ) (p : PR) : shift a (shift b p) = shift (a + b) p := by
  simp only [shift_apply, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, map_add, add_assoc]

theorem shift_zero (p : PR) : shift 0 p = p := by
  simp [shift_apply]

theorem ev0_mul_of {z : U} {a : ℚ} (hz : hU * z = z * (hU + algebraMap ℚ U a)) (p : PR) :
    ev0 p * z = z * ev0 (shift a p) := by
  induction p using Polynomial.induction_on with
  | C b =>
    rw [shift_apply, Polynomial.C_comp, ev0_C]
    exact commute_aeval_muU b z
  | add p q hp hq => rw [map_add, map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial n b h =>
    rw [pow_succ, ← mul_assoc, map_mul ev0 _ Polynomial.X, mul_assoc, ev0_X, hz, ← mul_assoc, h,
      mul_assoc, map_mul (shift a) _ Polynomial.X, map_mul ev0 _ (shift a Polynomial.X),
      shift_apply a Polynomial.X, Polynomial.X_comp, ev0_xa]

theorem mul_ev0_of {z : U} {a : ℚ} (hz : hU * z = z * (hU + algebraMap ℚ U a)) (p : PR) :
    z * ev0 p = ev0 (shift (-a) p) * z := by
  rw [ev0_mul_of hz, shift_shift, add_neg_cancel, shift_zero]

/-- `ev`, coefficientwise: `ℚ[μ][x]⟦h⟧ → 𝕌`. -/
def ev : PR⟦X⟧ →+* UU := PowerSeries.map ev0

/-- The shift `p(x) ↦ p(x + a)`, coefficientwise. -/
def shiftS (a : ℚ) : PR⟦X⟧ →+* PR⟦X⟧ := PowerSeries.map (shift a)

/-- Scalars `ℚ⟦h⟧ → ℚ[μ][x]⟦h⟧`. -/
abbrev scR : ℚ⟦X⟧ →+* PR⟦X⟧ := PowerSeries.map (algebraMap ℚ PR)

theorem shiftS_shiftS (a b : ℚ) (p : PR⟦X⟧) : shiftS a (shiftS b p) = shiftS (a + b) p := by
  ext n
  simp only [shiftS, coeff_map, shift_shift]

theorem commute_ev (p q : PR⟦X⟧) : Commute (ev p) (ev q) := by
  simp only [Commute, SemiconjBy, ← map_mul, mul_comm]

theorem ev_C (p : PR) : ev (C p) = C (ev0 p) := by
  rw [ev, map_C]

theorem ev_scR (c : ℚ⟦X⟧) : ev (scR c) = PowerSeries.map (algebraMap ℚ U) c := by
  ext n
  simp only [ev, coeff_map, ev0_algebraMap]

theorem smul_ev (c : ℚ⟦X⟧) (p : PR⟦X⟧) : c • ev p = ev (scR c * p) := by
  rw [Topo.smul_eq, map_mul, ev_scR]

theorem ev_X_pow_mul (N : ℕ) (p : PR⟦X⟧) : ev (X ^ N * p) = X ^ N * ev p := by
  rw [map_mul, map_pow, ev, map_X]

theorem ev_mul_C_of {z : U} {a : ℚ} (hz : hU * z = z * (hU + algebraMap ℚ U a)) (p : PR⟦X⟧) :
    ev p * C z = C z * ev (shiftS a p) := by
  ext n
  simp only [ev, shiftS, coeff_mul_C, coeff_C_mul, coeff_map, ev0_mul_of hz]

theorem C_mul_ev_of {z : U} {a : ℚ} (hz : hU * z = z * (hU + algebraMap ℚ U a)) (p : PR⟦X⟧) :
    C z * ev p = ev (shiftS (-a) p) * C z := by
  ext n
  simp only [ev, shiftS, coeff_mul_C, coeff_C_mul, coeff_map, mul_ev0_of hz]

theorem hU_mul_eU' : hU * eU = eU * (hU + algebraMap ℚ U 2) := by
  rw [hU_mul_eU, map_ofNat]

theorem hU_mul_fU' : hU * fU = fU * (hU + algebraMap ℚ U (-2)) := by
  rw [hU_mul_fU, map_neg, map_ofNat, sub_eq_add_neg]

theorem ev_mul_E (p : PR⟦X⟧) : ev p * E = E * ev (shiftS 2 p) := ev_mul_C_of hU_mul_eU' p

theorem E_mul_ev (p : PR⟦X⟧) : E * ev p = ev (shiftS (-2) p) * E := C_mul_ev_of hU_mul_eU' p

theorem Fc_mul_ev (p : PR⟦X⟧) : Fc * ev p = ev (shiftS 2 p) * Fc := by
  have h := C_mul_ev_of hU_mul_fU' p
  rwa [neg_neg] at h

/-- `exp(s h x)`. -/
def expX (s : ℚ) : PR⟦X⟧ := mk fun n => (s ^ n / n.factorial : ℚ) • Polynomial.X ^ n

/-- `exp(-h x²/16)`. -/
def gaussX : PR⟦X⟧ :=
  mk fun n => coeff n (rescale (-1 / 16 : ℚ) (exp ℚ)) • (Polynomial.X ^ 2) ^ n

/-- `c = (μ - 1)/4`. -/
def casR : PR := (1 / 4 : ℚ) • (Polynomial.C Polynomial.X - 1)

/-- `exp(-h c/4)`. -/
def expR : PR⟦X⟧ := mk fun n => ((-1 / 4 : ℚ) ^ n / n.factorial : ℚ) • casR ^ n

/-- The `hᵏ` coefficient of `σ(2)² Φ(x, μ)` (as `Deform.phiCoeff` at `(μ, (x - 1)²)`). -/
def phiCoeffR (k : ℕ) : PR :=
  if Even k then (2 / (8 ^ k * (k + 2).factorial) : ℚ) •
    ∑ i ∈ Finset.range (k / 2 + 1), Polynomial.C Polynomial.X ^ i *
      ((Polynomial.X + Polynomial.C (Polynomial.C (-1))) ^ 2) ^ (k / 2 + 1 - 1 - i) else 0

/-- `Φ(x, μ)`. -/
def phiR : PR⟦X⟧ := scR Deform.phiScalar * mk phiCoeffR

theorem ev_expX (s : ℚ) : ev (expX s) = expH s := by
  ext n
  simp only [ev, expX, expH, coeff_map, coeff_mk, ev0_smul, map_pow, ev0_X]

theorem ev_gaussX : ev gaussX = RibbonAlg.gaussU := by
  ext n
  simp only [ev, gaussX, RibbonAlg.gaussU, RibbonAlg.evalU, coeff_map, coeff_mk, ev0_smul,
    map_pow, ev0_X]

theorem ev0_casR : ev0 casR = casU := by
  rw [casU_eq, casR, ev0_smul, map_sub, ev0_muP, map_one]

theorem ev_expR : ev expR = expCas := by
  ext n
  rw [coeff_expCas, ev, expR, coeff_map, coeff_mk, ev0_smul, map_pow, ev0_casR]

theorem ev_phiR : ev phiR = Deform.Phi := by
  rw [phiR, map_mul, ev_scR, Deform.Phi, Topo.smul_eq]
  congr 1
  ext k
  simp only [ev, coeff_map, coeff_mk, Deform.phiSeries, phiCoeffR, Deform.phiCoeff]
  split_ifs
  · simp only [ev0_smul, map_sum, map_mul, map_pow, ev0_muP, ev0_xa, Deform.nu, Deform.hA]
  · exact map_zero ev0

theorem H_eq : H = ev (C Polynomial.X) := by
  rw [ev_C, ev0_X]
  rfl

end RibbonScalar

end UhSl2

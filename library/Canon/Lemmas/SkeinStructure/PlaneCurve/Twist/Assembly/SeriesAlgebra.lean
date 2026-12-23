/-
The twist and the evaluation on series of symmetric functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ

/-!
# Linear algebra of the series of symmetric functions

A series of symmetric functions is determined by its series of Schur coefficients; the twist
multiplies that of `μ` by a power of `Q`.  So the twist and the evaluation at the alphabet
`(1 - A) / (1 - Q)` are additive and commute with `Q`.

## Main statements

* `SkeinStructure.PlaneCurve.ext_schurSeries`: the Schur coefficients determine the series.
* `SkeinStructure.PlaneCurve.schurSeries_twistSeries`: the Schur coefficients of the twist.
-/

open SymmetricFunction (schur schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- Schur coefficients are additive. -/
theorem schurSeries_add (μ : YoungDiagram) (G H : PowerSeries (MvPolynomial ℕ ℤ)) :
    schurSeries μ (G + H) = schurSeries μ G + schurSeries μ H := by
  ext l
  simp [schurSeries]

/-- Schur coefficients commute with `Q`. -/
theorem schurSeries_X_mul (μ : YoungDiagram) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    schurSeries μ (PowerSeries.X * G) = PowerSeries.X * schurSeries μ G := by
  ext l
  cases l <;> simp [schurSeries]

/-- Schur coefficients commute with the powers of `Q`. -/
theorem schurSeries_X_pow_mul (μ : YoungDiagram) (k : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    schurSeries μ (PowerSeries.X ^ k * G) = PowerSeries.X ^ k * schurSeries μ G := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_assoc, schurSeries_X_mul, ih]

/-- A series with the same Schur coefficients is the same series. -/
theorem ext_schurSeries {G H : PowerSeries (MvPolynomial ℕ ℤ)}
    (h : ∀ μ, schurSeries μ G = schurSeries μ H) : G = H := by
  ext1 l
  refine (schurBasis ℤ).ext_elem fun μ => ?_
  simpa [schurSeries] using congrArg (PowerSeries.coeff l) (h μ)

/-- The Schur coefficients of the constant series of a Schur function. -/
theorem schurSeries_C_schur [DecidableEq YoungDiagram] (μ ν : YoungDiagram) :
    schurSeries μ (PowerSeries.C (schur ℤ ν)) = if ν = μ then 1 else 0 := by
  ext l
  rw [schurSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases eq_or_ne l 0 with rfl | hl
  · rw [if_pos rfl, ← SymmetricFunction.schurBasis_apply, (schurBasis ℤ).repr_self_apply]
    split_ifs <;> simp
  · simp [apply_ite (PowerSeries.coeff l), PowerSeries.coeff_one, hl]

/-- The twist multiplies each Schur coefficient by its power of `Q`. -/
theorem schurSeries_twistSeries (μ : YoungDiagram) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    schurSeries μ (twistSeries G) = PowerSeries.X ^ twistExponent μ * schurSeries μ G := by
  classical
  ext l
  rw [schurSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', twistSeries,
    PowerSeries.coeff_mk]
  set g : YoungDiagram → MvPolynomial ℕ ℤ := fun ν =>
    if twistExponent ν ≤ l then
      PowerSeries.coeff (l - twistExponent ν) (schurSeries ν G) • schur ℤ ν else 0 with hg
  have hfin : (Function.support g).Finite := by
    refine (Finset.finite_toSet ((Finset.range (l + 1)).biUnion fun j =>
      ((schurBasis ℤ).repr (PowerSeries.coeff j G)).support)).subset fun ν hν => ?_
    simp only [hg, Function.mem_support] at hν
    split_ifs at hν with h
    · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finsupp.mem_support_iff]
      refine ⟨l - twistExponent ν, by omega, fun e => hν ?_⟩
      rw [schurSeries, PowerSeries.coeff_mk, e, zero_smul]
    · exact absurd rfl hν
  rw [finsum_eq_sum g hfin, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single μ]
  · simp only [hg]
    split_ifs
    · rw [map_smul, ← SymmetricFunction.schurBasis_apply, (schurBasis ℤ).repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · simp
  · intro ν _ hν
    simp only [hg]
    split_ifs
    · rw [map_smul, ← SymmetricFunction.schurBasis_apply, (schurBasis ℤ).repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hν), smul_zero]
    · simp
  · intro h
    have : g μ = 0 := by simpa using h
    rw [this, map_zero, Finsupp.zero_apply]

/-- The twist is additive. -/
theorem twistSeries_add (G H : PowerSeries (MvPolynomial ℕ ℤ)) :
    twistSeries (G + H) = twistSeries G + twistSeries H :=
  ext_schurSeries fun μ => by
    simp only [schurSeries_twistSeries, schurSeries_add, mul_add]

/-- The twist commutes with `Q`. -/
theorem twistSeries_X_mul (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    twistSeries (PowerSeries.X * G) = PowerSeries.X * twistSeries G :=
  ext_schurSeries fun μ => by
    simp only [schurSeries_twistSeries, schurSeries_X_mul, mul_left_comm]

/-- The twist commutes with the powers of `Q`. -/
theorem twistSeries_X_pow_mul (k : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    twistSeries (PowerSeries.X ^ k * G) = PowerSeries.X ^ k * twistSeries G := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, twistSeries_X_mul, ih, ← mul_assoc]

/-- The twist of a constant Schur function is its power of `Q` times it. -/
theorem twistSeries_C_schur (μ : YoungDiagram) :
    twistSeries (PowerSeries.C (schur ℤ μ)) =
      PowerSeries.X ^ twistExponent μ * PowerSeries.C (schur ℤ μ) :=
  ext_schurSeries fun ν => by
    classical
    rw [schurSeries_twistSeries, schurSeries_X_pow_mul, schurSeries_C_schur]
    split_ifs with e
    · rw [e]
    · simp

/-- The evaluation is additive. -/
theorem evalSeries_add (G H : PowerSeries (MvPolynomial ℕ ℤ)) :
    evalSeries (G + H) = evalSeries G + evalSeries H := by
  ext1 l
  simp [evalSeries, map_add, Finset.sum_add_distrib]

/-- The evaluation commutes with `Q`. -/
theorem evalSeries_X_mul (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    evalSeries (PowerSeries.X * G) = PowerSeries.X * evalSeries G := by
  ext1 l
  rcases l with - | l
  · simp [evalSeries]
  · rw [PowerSeries.coeff_succ_X_mul, evalSeries, PowerSeries.coeff_mk, evalSeries,
      PowerSeries.coeff_mk, Finset.sum_range_succ']
    simp [PowerSeries.coeff_succ_X_mul]

end SkeinStructure.PlaneCurve

end

/-
A matrix of power series whose conjugation is polynomial is polynomial.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Matrices of power series with a polynomial conjugation

Let `U` be a matrix of determinant one with entries in the ring of power series over a domain of
characteristic zero.  If the products of the entries of `U` with those of its inverse are
polynomials, so are the entries of `U`.

## Main results

* `StatementNotions.exists_polynomial_matrix`: the statement.
-/

open scoped Polynomial PowerSeries

namespace StatementNotions

/-- A power series with a constant power is constant. -/
theorem eq_C_of_pow_eq_C {F : Type*} [Field F] [CharZero F] {u : F⟦X⟧} {n : ℕ} (hn : n ≠ 0) {c : F}
    (hc : c ≠ 0) (h : u ^ n = PowerSeries.C c) : u = PowerSeries.C u.constantCoeff := by
  have h0 : u ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn] at h
    exact hc (by simpa using congrArg PowerSeries.constantCoeff h.symm)
  have h1 := PowerSeries.derivative_pow (R := F) u n
  rw [h, PowerSeries.derivative_C, eq_comm] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by
    rw [← map_natCast (PowerSeries.C (R := F)), ← map_zero (PowerSeries.C (R := F))]
    exact fun h ↦ hn (Nat.cast_injective (R := F) (by simpa using PowerSeries.C_injective h)))
    (pow_ne_zero _ h0))
  exact PowerSeries.derivative.ext (by rw [h2, PowerSeries.derivative_C]) (by simp)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The statement over a field. -/
private theorem exists_polynomial_of_field {F : Type*} [Field F] [CharZero F]
    {U W : Matrix n n F⟦X⟧} (hUW : U * W = 1) (hdet : U.det = 1)
    (h : ∀ a i j b, ∃ p : F[X], (p : F⟦X⟧) = U a i * W j b) (a i : n) :
    ∃ p : F[X], (p : F⟦X⟧) = U a i := by
  have : Nonempty n := ⟨a⟩
  have hinj := Polynomial.coe_injective F
  choose p hp using h
  obtain ⟨j₀, b₀, hw⟩ : ∃ j b, W j b ≠ 0 := by
    by_contra! h0
    have h1 := congrFun (congrFun hUW a) a
    simp [Matrix.mul_apply, h0] at h1
  obtain ⟨D, hD⟩ := (IsPrincipalIdealRing.principal
    (Ideal.span (Set.range fun q : n × n ↦ p q.1 q.2 j₀ b₀))).principal
  have hDmem : D ∈ Ideal.span (Set.range fun q : n × n ↦ p q.1 q.2 j₀ b₀) :=
    hD ▸ Submodule.mem_span_singleton_self D
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hDmem
  have hdvd : ∀ a i, D ∣ p a i j₀ b₀ := fun a i ↦ by
    have h1 : p a i j₀ b₀ ∈ Ideal.span (Set.range fun q : n × n ↦ p q.1 q.2 j₀ b₀) :=
      Ideal.subset_span ⟨(a, i), rfl⟩
    rw [hD] at h1
    exact Ideal.mem_span_singleton.1 h1
  choose P hP using hdvd
  let u : F⟦X⟧ := ∑ q, (c q : F⟦X⟧) * U q.1 q.2
  have hcoe : ∀ v : n × n → F[X], ((∑ q, v q : F[X]) : F⟦X⟧) = ∑ q, (v q : F⟦X⟧) := fun v ↦
    map_sum (Polynomial.coeToPowerSeries.ringHom (R := F)) v _
  have hDu : (D : F⟦X⟧) = u * W j₀ b₀ := by
    rw [← hc, hcoe, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [Polynomial.coe_mul, hp, mul_assoc]
  have hU : ∀ a i, U a i = u * P a i := fun a i ↦ mul_right_cancel₀ hw (by
    rw [← hp, hP, Polynomial.coe_mul, hDu]
    ring)
  let Q : Matrix n n F[X] := fun j b ↦ ∑ q, c q * p q.1 q.2 j b
  have hQ : ∀ j b, (Q j b : F⟦X⟧) = u * W j b := fun j b ↦ by
    rw [hcoe, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [Polynomial.coe_mul, hp, mul_assoc]
  let φ : F[X] →+* F⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hUP : U = u • φ.mapMatrix (Matrix.of P) := Matrix.ext fun a i ↦ hU a i
  have hQW : φ.mapMatrix Q = u • W := Matrix.ext fun j b ↦ hQ j b
  have hPQ : Matrix.of P * Q = 1 := by
    refine Matrix.map_injective (f := φ) hinj ((map_mul φ.mapMatrix _ _).trans ?_)
    rw [hQW, Matrix.mul_smul, ← Matrix.smul_mul, ← hUP, hUW]
    exact (map_one φ.mapMatrix).symm
  obtain ⟨δ, hδ, hδP⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one _
    (by rw [← Matrix.det_mul, hPQ, Matrix.det_one]) : IsUnit (Matrix.of P).det)
  rw [hUP, Matrix.det_smul, ← RingHom.map_det, ← hδP] at hdet
  have hu := eq_C_of_pow_eq_C (u := u) Fintype.card_ne_zero (inv_ne_zero hδ.ne_zero) (by
    have h1 : φ (Polynomial.C δ) * PowerSeries.C δ⁻¹ = 1 := by
      rw [show φ (Polynomial.C δ) = PowerSeries.C δ from Polynomial.coe_C δ, ← map_mul,
        mul_inv_cancel₀ hδ.ne_zero, map_one]
    rw [← one_mul (PowerSeries.C δ⁻¹), ← hdet, mul_assoc, h1, mul_one])
  refine ⟨Polynomial.C u.constantCoeff * P a i, ?_⟩
  rw [hU, Polynomial.coe_mul, Polynomial.coe_C, ← hu]

/-- **A matrix of power series whose conjugation is polynomial is polynomial**, if its determinant
is one. -/
theorem exists_polynomial_matrix {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    {U W : Matrix n n B⟦X⟧} (hUW : U * W = 1) (hdet : U.det = 1)
    (h : ∀ a i j b, ∃ p : B[X], (p : B⟦X⟧) = U a i * W j b) :
    ∃ P : Matrix n n B[X], ∀ i j, (P i j : B⟦X⟧) = U i j := by
  let F := FractionRing B
  let ψ : B⟦X⟧ →+* F⟦X⟧ := PowerSeries.map (algebraMap B F)
  have hinj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
  have : CharZero F := charZero_of_injective_algebraMap hinj
  have h1 := exists_polynomial_of_field (U := ψ.mapMatrix U) (W := ψ.mapMatrix W)
    (by rw [← map_mul, hUW, map_one]) (by rw [← RingHom.map_det, hdet, map_one]) fun a i j b ↦ by
      obtain ⟨p, hp⟩ := h a i j b
      refine ⟨p.map (algebraMap B F), ?_⟩
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
        ← map_mul, ← hp]
      exact Polynomial.polynomial_map_coe
  choose p hp using h1
  refine ⟨fun a i ↦ (U a i).trunc ((p a i).natDegree + 1), fun a i ↦ PowerSeries.ext fun m ↦ ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hm
  · rfl
  · have h2 := congrArg (PowerSeries.coeff m) (hp a i)
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h2
    exact hinj ((map_zero _).trans (h2.trans
      (PowerSeries.coeff_map (algebraMap B F) m (U a i))))

end StatementNotions

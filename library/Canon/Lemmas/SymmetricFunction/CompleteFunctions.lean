/-
Newton's identity, scaling and the principal specialisation of the complete functions.
-/
import Canon.Lemmas.SymmetricFunction.JacobiTrudiBialternant
import Canon.SymmetricFunction.Schur
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.CharZero.Defs

/-!
# The complete functions of finitely many elements

* `JacobiTrudi.succ_mul_completeHom`: Newton's identity, and
  `JacobiTrudi.eq_completeHom_of_newton`: in characteristic zero it characterises the complete
  functions by the power sums.
* `JacobiTrudi.map_adams_eq_completeHom`: Adams' operations in finitely many elements.
* `JacobiTrudi.completeHom_zpow_mul_prod`: the principal specialisation at
  `u ^ (1 - N), u ^ (3 - N), …, u ^ (N - 1)`, without denominators.
* `JacobiTrudi.map_schur`: the value of a Schur function under the substitution of a sequence for
  the complete functions, as a determinant with any number of rows at least that of the diagram;
  `JacobiTrudi.map_schur_completeHom_eq_zero`: it vanishes beyond the number of variables.
-/

namespace JacobiTrudi

open Finset

variable {C : Type*} [CommRing C] {N : ℕ}

/-- The complete functions are homogeneous. -/
theorem completeHom_mul_left (c : C) (x : Fin N → C) (k : ℕ) :
    completeHom (fun a => c * x a) k = c ^ k * completeHom x k := by
  rw [completeHom, completeHom, ← PowerSeries.coeff_rescale, map_prod (PowerSeries.rescale c)]
  congr 2
  funext a
  ext d
  simp [geomSeries, mul_pow]

/-- One more variable. -/
theorem completeHom_succ_eq_add (x : Fin (N + 1) → C) (k : ℕ) :
    completeHom x (k + 1) =
      completeHom (fun a => x a.castSucc) (k + 1) + x (Fin.last N) * completeHom x k := by
  have h : (∏ a, geomSeries (x a)) * (1 - PowerSeries.C (x (Fin.last N)) * PowerSeries.X) =
      ∏ a : Fin N, geomSeries (x a.castSucc) := by
    rw [Fin.prod_univ_castSucc, mul_assoc, geomSeries_mul, mul_one]
  have h1 := congrArg (PowerSeries.coeff (k + 1)) h
  rw [mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X] at h1
  rw [completeHom, completeHom, completeHom, ← h1, sub_add_cancel]

/-- The derivative of a geometric series. -/
theorem derivative_geomSeries (z : C) :
    PowerSeries.derivative C (geomSeries z) =
      geomSeries z * (PowerSeries.C z * geomSeries z) := by
  ext d
  have h : geomSeries z * geomSeries z = PowerSeries.mk fun e => ((e + 1 : ℕ) : C) * z ^ e := by
    ext e
    simp only [geomSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [sum_congr rfl fun p hp => by rw [← pow_add, mem_antidiagonal.1 hp], sum_const,
      Nat.card_antidiagonal, nsmul_eq_mul]
  rw [mul_left_comm, h, PowerSeries.coeff_derivative]
  simp only [geomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  push_cast
  ring

/-- The logarithmic derivative of the series of the complete functions. -/
theorem derivative_prod_geomSeries (x : Fin N → C) (S : Finset (Fin N)) :
    PowerSeries.derivative C (∏ a ∈ S, geomSeries (x a)) =
      (∏ a ∈ S, geomSeries (x a)) * ∑ a ∈ S, PowerSeries.C (x a) * geomSeries (x a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, ih, derivative_geomSeries,
      smul_eq_mul, smul_eq_mul]
    ring

/-- **Newton's identity.** -/
theorem succ_mul_completeHom (x : Fin N → C) (k : ℕ) :
    ((k + 1 : ℕ) : C) * completeHom x (k + 1) =
      ∑ i ∈ range (k + 1), (∑ a, x a ^ (i + 1)) * completeHom x (k - i) := by
  have h := congrArg (PowerSeries.coeff k) (derivative_prod_geomSeries x univ)
  rw [PowerSeries.coeff_derivative, mul_comm (∏ a, geomSeries (x a)),
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [mul_comm, completeHom]
  push_cast
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  simp [completeHom, geomSeries, map_sum, pow_succ']

/-- **The power sums determine the complete functions.** -/
theorem eq_completeHom_of_newton [IsDomain C] [CharZero C] (x : Fin N → C) {g : ℕ → C}
    (h0 : g 0 = 1) (h : ∀ k, ((k + 1 : ℕ) : C) * g (k + 1) =
      ∑ i ∈ range (k + 1), (∑ a, x a ^ (i + 1)) * g (k - i)) :
    g = completeHom x := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [h0, completeHom_zero]
    | succ k =>
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero) ?_
      rw [h, succ_mul_completeHom]
      exact sum_congr rfl fun i _ => by rw [ih (k - i) (by omega)]

/-- **The principal specialisation.**  At `u ^ (1 - N), u ^ (3 - N), …, u ^ (N - 1)` the complete
function of degree `k` times `∏ [j + 1]` is `∏ [N + j]`, for `j < k` and `[a] = u^a - u^(-a)`. -/
theorem completeHom_zpow_mul_prod (u : Cˣ) (N k : ℕ) :
    completeHom (fun a : Fin N => ((u ^ (2 * (a : ℤ) + 1 - N) : Cˣ) : C)) k *
        ∏ j ∈ range k, (((u ^ ((j : ℤ) + 1) : Cˣ) : C) - ((u ^ (-((j : ℤ) + 1)) : Cˣ) : C)) =
      ∏ j ∈ range k, (((u ^ ((N : ℤ) + j) : Cˣ) : C) - ((u ^ (-((N : ℤ) + j)) : Cˣ) : C)) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [completeHom, univ_eq_empty, prod_empty, PowerSeries.coeff_one, if_neg k.succ_ne_zero,
        zero_mul, prod_range_succ']
      simp
  | succ N ih =>
    have hx : ∀ a : Fin N, ((u ^ (2 * ((a.castSucc : Fin (N + 1)) : ℤ) + 1 - (N + 1 : ℕ)) : Cˣ) : C) =
        ((u ^ (-1 : ℤ) : Cˣ) : C) * ((u ^ (2 * (a : ℤ) + 1 - N) : Cˣ) : C) := fun a => by
      rw [← Units.val_mul, ← zpow_add, Fin.val_castSucc]
      congr 2
      push_cast
      ring
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [completeHom_succ_eq_add, funext hx, completeHom_mul_left, add_mul]
      have h1 := ih (k + 1)
      rw [prod_range_succ' (fun j => ((u ^ ((N : ℤ) + j) : Cˣ) : C) -
        ((u ^ (-((N : ℤ) + j)) : Cˣ) : C))] at h1
      have hP : ∀ j : ℕ, ((N : ℤ) + (j + 1 : ℕ)) = ((N + 1 : ℕ) : ℤ) + j := fun j => by
        push_cast
        ring
      simp only [hP, Nat.cast_zero, add_zero] at h1
      rw [mul_assoc, h1, prod_range_succ, prod_range_succ, mul_assoc,
        ← mul_assoc (completeHom _ k), ihk, ← mul_assoc, mul_comm (((u ^ _ : Cˣ) : C)),
        Fin.val_last, ← Units.val_pow_eq_pow_val, ← zpow_natCast (u ^ (-1 : ℤ)), ← zpow_mul]
      rw [show (-1 * ((k + 1 : ℕ) : ℤ)) = -((k : ℤ) + 1) by omega,
        show (2 * (N : ℤ) + 1 - ((N + 1 : ℕ) : ℤ)) = N by omega,
        show (((N + 1 : ℕ) : ℤ) + k) = N + ((k : ℤ) + 1) by omega,
        show -((N : ℤ) + ((k : ℤ) + 1)) = -(N : ℤ) + -((k : ℤ) + 1) by omega,
        zpow_add u (N : ℤ) ((k : ℤ) + 1), zpow_add u (-(N : ℤ)) (-((k : ℤ) + 1)),
        Units.val_mul, Units.val_mul]
      ring

/-- Newton's identity determines the power sums. -/
theorem eq_sum_pow_of_newton (x : Fin N → C) {p : ℕ → C}
    (h : ∀ k, ((k + 1 : ℕ) : C) * completeHom x (k + 1) =
      ∑ i ∈ range (k + 1), p (i + 1) * completeHom x (k - i)) (k : ℕ) :
    p (k + 1) = ∑ a, x a ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := (h k).symm.trans (succ_mul_completeHom x k)
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)], Nat.sub_self, completeHom_zero,
      mul_one, mul_one] at h1
    exact add_left_cancel h1

/-- **Adams' operations.**  An endomorphism of the symmetric functions that sends the `k`-th
power sum to the `m k`-th becomes, in finitely many elements, the substitution of their `m`-th
powers. -/
theorem map_adams_eq_completeHom [IsDomain C] [CharZero C] {R : Type*} [CommRing R] {m : ℕ}
    (hm : 0 < m) (P : ℕ → MvPolynomial ℕ R)
    (hP : ∀ k : ℕ, ((k + 1 : ℕ) : MvPolynomial ℕ R) * SymmetricFunction.complete R (k + 1 : ℕ) =
      ∑ i ∈ range (k + 1), P (i + 1) * SymmetricFunction.complete R (k - i : ℕ))
    (ψ : MvPolynomial ℕ R →+* MvPolynomial ℕ R) (hψ : ∀ k, ψ (P (k + 1)) = P (m * (k + 1)))
    (φ : MvPolynomial ℕ R →+* C) (x : Fin N → C)
    (hφ : ∀ j, φ (MvPolynomial.X j) = completeHom x (j + 1)) (k : ℕ) :
    φ (ψ (SymmetricFunction.complete R k)) = completeHom (fun a => x a ^ m) k := by
  have hc : ∀ j : ℕ, φ (SymmetricFunction.complete R j) = completeHom x j := fun j => by
    cases j with
    | zero => simp [SymmetricFunction.complete]
    | succ j =>
      rw [SymmetricFunction.complete, if_neg (by omega), if_neg (by omega), hφ]
      simp
  have hp : ∀ j, φ (P (j + 1)) = ∑ a, x a ^ (j + 1) := by
    refine eq_sum_pow_of_newton (p := fun j => φ (P j)) x fun j => ?_
    have h := congrArg φ (hP j)
    simp only [map_mul, map_natCast, map_sum, hc] at h
    exact h
  refine congrFun (eq_completeHom_of_newton (g := fun k => φ (ψ (SymmetricFunction.complete R k)))
    (fun a => x a ^ m) ?_ fun j => ?_) k
  · simp [SymmetricFunction.complete]
  · have h := congrArg (φ.comp ψ) (hP j)
    simp only [map_mul, map_natCast, map_sum, RingHom.comp_apply, hψ] at h
    refine h.trans (sum_congr rfl fun i _ => ?_)
    obtain ⟨e, he⟩ : ∃ e, m * (i + 1) = e + 1 :=
      ⟨m * (i + 1) - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    rw [he, hp, ← he]
    simp only [← pow_mul]

/-- A zero last entry can be left out, for any number of entries. -/
theorem jtDet_eq_of_le (h : ℕ → C) (h0 : h 0 = 1) {L : ℕ} (hL : L ≤ N) (a : Fin N → ℕ)
    (ha : ∀ i : Fin N, L ≤ (i : ℕ) → a i = 0) :
    jtDet h a = jtDet h fun i : Fin L => a (Fin.castLE hL i) := by
  induction N with
  | zero =>
    obtain rfl : L = 0 := by omega
    rw [jtDet_fin_zero, jtDet_fin_zero]
  | succ N ih =>
    rcases Nat.lt_or_ge L (N + 1) with hlt | hge
    · rw [← jtDet_castSucc h h0 a (ha _ (by simp; omega)),
        ih (by omega) _ fun i hi => ha _ (by simpa using hi)]
      congr 1
    · obtain rfl : L = N + 1 := by omega
      rfl

/-- The number of rows of a diagram bounds the nonzero rows. -/
theorem rowLen_eq_zero_of_colLen_le (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  have h1 : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  exact absurd (YoungDiagram.mem_iff_lt_colLen.1 h1) (by omega)

/-- **The value of a Schur function** under the substitution of `h` for the complete
functions. -/
theorem map_schur {R : Type*} [CommRing R] (φ : MvPolynomial ℕ R →+* C) {h : ℕ → C}
    (h0 : h 0 = 1) (hφ : ∀ m, φ (MvPolynomial.X m) = h (m + 1)) (μ : YoungDiagram)
    (hN : μ.colLen 0 ≤ N) :
    φ (SymmetricFunction.schur R μ) = jtDet h fun i : Fin N => μ.rowLen i := by
  rw [jtDet_eq_of_le h h0 hN _ fun i hi => rowLen_eq_zero_of_colLen_le μ hi,
    SymmetricFunction.schur, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.val_castLE,
    SymmetricFunction.complete, extend]
  generalize ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)) = p
  rcases lt_trichotomy p 0 with hp | hp | hp
  · rw [if_pos hp, if_neg (not_le.2 hp), map_zero]
  · subst hp
    simp [h0]
  · rw [if_neg (not_lt.2 hp.le), if_neg hp.ne', if_pos hp.le, hφ]
    congr 1
    omega

/-- A Schur function of a diagram with more rows than variables vanishes. -/
theorem map_schur_completeHom_eq_zero {R : Type*} [CommRing R] (φ : MvPolynomial ℕ R →+* C)
    (x : Fin N → C) (hφ : ∀ m, φ (MvPolynomial.X m) = completeHom x (m + 1)) (μ : YoungDiagram)
    (hN : N < μ.colLen 0) : φ (SymmetricFunction.schur R μ) = 0 := by
  rw [map_schur φ (completeHom_zero x) hφ μ le_rfl]
  refine jtDet_completeHom_eq_zero x _ (fun i => ?_) hN
  exact YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)

end JacobiTrudi

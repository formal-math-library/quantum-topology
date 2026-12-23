/-
The currents of the quantum loop algebra on a finite-dimensional module are rational.
-/
import Canon.Lemmas.QuantumGroup.GTL.Sequence
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.QuantumGroup.QuantumAffineModule
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Rationality of the currents on finite-dimensional modules

On a module on which `c^{1/2}` is the identity the commutator with `h_{i,±1}` shifts the modes of
`x^±_i` by `±1`, and `φ^±_{i,±n}`, `n ≥ 1`, is a commutator of `x^+_{i,±n}` with `x^-_{i,0}`.  So in
finite dimension all these sequences satisfy linear recurrences.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isGeneratingPoly_x`: one recurrence in both directions
* `QuantumGroup.QuantumAffine.exists_isGeneratingPoly_phi`
-/

noncomputable section

open Polynomial LinearRecurrence

namespace QuantumGroup.QuantumAffine

/-- A polynomial evaluated on the images of an orbit of a linear map. -/
theorem evalSeq_pow_apply {E M : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
    (T : Module.End ℂ E) (L : E →ₗ[ℂ] M) (x : E) (f : ℂ[X]) :
    GTL.evalSeq (fun n => L ((T ^ n) x)) f = L (aeval T f x) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, GTL.evalSeq_X_pow,
      map_pow, aeval_X, LinearMap.smul_apply, map_smul]

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- `[h_{i,t}, x^s_{i,n}]` for a unit `t` on a module on which `c^{1/2}` is the identity. -/
theorem lsmul_h_units_commutator_x (hc : ∀ v : V, cHalf C q 1 • v = v) (s t : ℤˣ) (i : I) (n : ℤ) :
    Algebra.lsmul ℂ ℂ V (h C q i ⟨t, t.ne_zero⟩) * Algebra.lsmul ℂ ℂ V (x C q s i n) -
        Algebra.lsmul ℂ ℂ V (x C q s i n) * Algebra.lsmul ℂ ℂ V (h C q i ⟨t, t.ne_zero⟩) =
      (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) + ((qPow C q i)⁻¹ : ℂˣ))) •
        Algebra.lsmul ℂ ℂ V (x C q s i (t + n)) := by
  have hrel := mk_eq_of_rel (C := C) (q := q)
    (u := freeH i ⟨t, t.ne_zero⟩ * freeX s i n - freeX s i n * freeH i ⟨t, t.ne_zero⟩) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, i, ⟨t, t.ne_zero⟩, n, rfl, rfl⟩)
  have hrel' := congrArg (Algebra.lsmul ℂ ℂ V) hrel
  simp only [map_sub, map_mul, map_smul] at hrel'
  rw [show Algebra.lsmul ℂ ℂ V (mk C q (freeCPow (-((s : ℤ) * |(t : ℤ)|)))) = 1 from
    LinearMap.ext fun v => cHalfPow_smul hc _ v, one_mul] at hrel'
  refine hrel'.trans (congrArg (· • _) ?_)
  rcases Int.units_eq_one_or t with rfl | rfl
  · simp [C.cartan_diag, qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  · simp [C.cartan_diag, qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
    ring

/-- `[x^+_{i,r}, x^-_{i,0}]` on a module on which `c^{1/2}` is the identity. -/
theorem lsmul_x_commutator_zero (hc : ∀ v : V, cHalf C q 1 • v = v) (i : I) (r : ℤ) :
    Algebra.lsmul ℂ ℂ V (x C q 1 i r) * Algebra.lsmul ℂ ℂ V (x C q (-1) i 0) -
        Algebra.lsmul ℂ ℂ V (x C q (-1) i 0) * Algebra.lsmul ℂ ℂ V (x C q 1 i r) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (Algebra.lsmul ℂ ℂ V (phi C q 1 i r) - Algebra.lsmul ℂ ℂ V (phi C q (-1) i r)) := by
  have hrel := congrArg (Algebra.lsmul ℂ ℂ V) (mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) i 0 - freeX (-1) i 0 * freeX 1 i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, r, 0, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul] at hrel
  rw [show Algebra.lsmul ℂ ℂ V (mk C q (freeCPow (r - 0))) = 1 from
      LinearMap.ext fun v => cHalfPow_smul hc _ v,
    show Algebra.lsmul ℂ ℂ V (mk C q (freeCPow (0 - r))) = 1 from
      LinearMap.ext fun v => cHalfPow_smul hc _ v, one_mul, one_mul, add_zero] at hrel
  exact hrel

/-- `q_i + q_i⁻¹` and `q_i - q_i⁻¹` are not zero when `q_i⁴ ≠ 1`. -/
theorem qPow_add_inv_ne_zero_and_sub_inv_ne_zero {i : I} (hv : (qPow C q i : ℂ) ^ 4 ≠ 1) :
    (qPow C q i : ℂ) + ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 ∧ (qPow C q i : ℂ) -
        ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
  rw [Units.val_inv_eq_inv_val]
  set z := (qPow C q i : ℂ)
  have hz : z ≠ 0 := (qPow C q i).ne_zero
  refine ⟨fun h => hv ?_, fun h => hv ?_⟩ <;>
    [ (have h2 : z ^ 2 = -1 := by field_simp at h; linear_combination h);
      (have h2 : z ^ 2 = 1 := by field_simp at h; linear_combination h) ] <;>
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, h2] <;> norm_num

/-- Off the unit circle no `q_i` is a fourth root of one. -/
theorem qPow_pow_four_ne_one (hq : ‖(q : ℂ)‖ ≠ 1) (i : I) : (qPow C q i : ℂ) ^ 4 ≠ 1 := fun h => by
  rw [qPow, Units.val_pow_eq_pow_val, ← pow_mul] at h
  have h' := congrArg norm h
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (Nat.mul_pos (C.d_pos i) (by norm_num)).ne'] at h'
  exact hq h'

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The polynomial evaluation on a shifted sequence. -/
theorem evalSeq_X_pow_mul {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℕ → M) (k : ℕ)
    (f : ℂ[X]) : GTL.evalSeq a (X ^ k * f) = GTL.evalSeq (fun n => a (k + n)) f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, GTL.evalSeq_X_pow, GTL.evalSeq_X_pow]

/-- **The modes of a current satisfy one linear recurrence in both directions**, without the root
`0`. -/
theorem exists_isGeneratingPoly_x (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I}
    (hv : (qPow C q i : ℂ) ^ 4 ≠ 1) (s t : ℤˣ) :
    ∃ g : ℂ[X], g.coeff 0 ≠ 0 ∧ ∀ r : ℤ,
      IsGeneratingPoly g fun n : ℕ => Algebra.lsmul ℂ ℂ V (x C q s i (r + (t : ℤ) * n)) := by
  set H := Algebra.lsmul ℂ ℂ V (h C q i ⟨t, t.ne_zero⟩)
  set c : ℂ := ((s : ℤ) : ℂ) * ((qPow C q i : ℂ) + ((qPow C q i)⁻¹ : ℂˣ))
  have hc0 : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
    (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hv).1
  set T : Module.End ℂ (Module.End ℂ V) := c⁻¹ • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)
  have hT : ∀ r : ℤ, ∀ n : ℕ, (T ^ n) (Algebra.lsmul ℂ ℂ V (x C q s i r)) =
      Algebra.lsmul ℂ ℂ V (x C q s i (r + (t : ℤ) * n)) := fun r n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [T, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      rw [lsmul_h_units_commutator_x hc, inv_smul_smul₀ hc0]
      push_cast
      rw [show (t : ℤ) + (r + t * n) = r + t * (n + 1) by ring]
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd T.charpoly
    T.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hg hnd
  refine ⟨g, fun h0 => hnd (X_dvd_iff.2 h0), fun r => GTL.isGeneratingPoly_iff.2 fun f => ?_⟩
  set k := T.charpoly.rootMultiplicity 0
  have h := evalSeq_pow_apply T LinearMap.id (Algebra.lsmul ℂ ℂ V (x C q s i (r - (t : ℤ) * k)))
    (f * T.charpoly)
  rw [map_mul (aeval T), LinearMap.aeval_self_charpoly, mul_zero, LinearMap.zero_apply, map_zero,
    hg, mul_left_comm f, evalSeq_X_pow_mul] at h
  refine Eq.trans (congrArg (fun a => GTL.evalSeq a (f * g)) (funext fun n => ?_)) h
  rw [LinearMap.id_apply, hT]
  push_cast
  ring_nf

/-- **The coefficients of `φ^±_i` from the first one on are linearly recurrent.** -/
theorem exists_isGeneratingPoly_phi (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I}
    (hv : (qPow C q i : ℂ) ^ 4 ≠ 1) (s : ℤˣ) :
    ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g
      fun n : ℕ => Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * (n + 1 : ℕ))) := by
  set X := Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)
  set d : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_x hc hv 1 s
  set L := (((s : ℤ) : ℂ) * d) • (LinearMap.mulRight ℂ X - LinearMap.mulLeft ℂ X) with hL
  replace hgen : IsGeneratingPoly g fun n : ℕ =>
      L (Algebra.lsmul ℂ ℂ V (x C q 1 i ((s : ℤ) + (s : ℤ) * n))) :=
    GTL.isGeneratingPoly_iff.2 fun p => by
      rw [← GTL.map_evalSeq L, GTL.isGeneratingPoly_iff.1 (hgen s) p, map_zero]
  refine ⟨g, fun h0 => hg (by simp [h0]), ?_⟩
  refine Eq.mp (congrArg (IsGeneratingPoly g) (funext fun n => ?_)) hgen
  simp only [hL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, X]
  rw [lsmul_x_commutator_zero hc, smul_smul, mul_assoc,
    mul_inv_cancel₀ (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hv).2, mul_one,
    show (s : ℤ) + (s : ℤ) * n = (s : ℤ) * (n + 1 : ℕ) by push_cast; ring]
  have hz : ∀ {s' : ℤˣ} {m : ℤ}, (s' : ℤ) * m < 0 → phi C q s' i m = 0 := fun hm => by
    simp [phi, freePhi, not_le.2 hm]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [hz (s' := -1) (m := ((1 : ℤˣ) : ℤ) * (n + 1 : ℕ)) (by simp; omega)]
    simp
  · rw [hz (s' := 1) (m := ((-1 : ℤˣ) : ℤ) * (n + 1 : ℕ)) (by simp; omega)]
    simp

end QuantumGroup.QuantumAffine

end

import Canon.Lemmas.QuantumAffine.Borel.Symmetries
import Canon.Lemmas.QuantumAffine.LoopExistence.FiniteRestriction
import Canon.Lemmas.QuantumAffine.LoopExistence.RootTriples
import Canon.Lemmas.QuantumAffine.CategoryO.Triangular

/-!
# Nonvanishing in the quantum loop algebra

Highest vectors of type one modules with large weights show, after a translation, that no power
of a current of degree one vanishes in the quantum loop algebra.

## Main statements

* `QuantumGroup.QuantumAffine.toLoop_x_neg_pow_ne_zero`, `toLoop_x_pos_pow_ne_zero`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- An algebra map at central charge one factors through the quantum loop algebra. -/
theorem map_eq_zero_of_toLoop {A : Type*} [Ring A] [Algebra ℂ A]
    {π : QuantumAffine C q →ₐ[ℂ] A} (hπ : π (cHalf C q 1) = 1) {u : QuantumAffine C q}
    (hu : toLoop C q u = 0) : π u = 0 := by
  have h : RingQuot.liftAlgHom ℂ ⟨π, fun a b hab => by
      obtain ⟨rfl, rfl⟩ : a = cHalf C q 1 ∧ b = 1 := hab
      rw [hπ, map_one]⟩ (toLoop C q u) = π u := RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _
  rw [← h, hu]
  exact map_zero _

/-- The lowering element of degree zero does not kill a highest vector before the end of its
string. -/
theorem x_neg_pow_smul_ne_zero {M : TypeOneModule C q} {v : M} (hv : v ≠ 0)
    (he : ∀ i r, x C q 1 i r • v = 0) {N : I → ℤ}
    (hk : ∀ i, k C q 1 i • v = ((qPow C q i ^ N i : ℂˣ) : ℂ) • v) (j : I)
    (hq : ¬ IsOfFinOrder (qPow C q j)) :
    ∀ n : ℕ, (n : ℤ) ≤ N j → x C q (-1) j 0 ^ n • v ≠ 0 := by
  set f := x C q (-1) j 0
  set w := qPow C q j
  have hkf : ∀ n : ℕ, k C q 1 j • f ^ n • v = ((w ^ (N j - 2 * n) : ℂˣ) : ℂ) • f ^ n • v := by
    intro n
    induction n with
    | zero => simpa using hk j
    | succ n ih =>
      rw [pow_succ', mul_smul, ← mul_smul, k_mul_x, smul_assoc, mul_smul, ih, smul_comm f,
        smul_smul, ← Units.val_mul, ← zpow_add]
      congr 3
      push_cast [C.cartan_diag]
      ring
  have hki : ∀ n : ℕ, k C q (-1) j • f ^ n • v =
      ((w ^ (-(N j - 2 * n)) : ℂˣ) : ℂ) • f ^ n • v := by
    intro n
    have h := congrArg (k C q (-1) j • ·) (hkf n)
    simp only [smul_comm (k C q (-1) j) ((w ^ (N j - 2 * n) : ℂˣ) : ℂ), ← mul_smul (k C q (-1) j),
      show k C q (-1) j * k C q 1 j = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) j,
      one_smul] at h
    conv_rhs => rw [h]
    rw [smul_smul ((w ^ (-(N j - 2 * n)) : ℂˣ) : ℂ), ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul, mul_smul]
  have hef : ∀ n : ℕ, x C q 1 j 0 • f ^ (n + 1) • v =
      raiseCoeff w (N j) (n + 1) • f ^ n • v := by
    have hc : ∀ n : ℕ, x C q 1 j 0 • f • f ^ n • v =
        f • x C q 1 j 0 • f ^ n • v + qInt w (N j - 2 * n) • f ^ n • v := fun n => by
      have hw : (w : ℂ) - ((w⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
        rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder hq
      rw [← sub_eq_iff_eq_add', ← mul_smul, ← mul_smul (f : QuantumAffine C q), ← sub_smul,
        x_zero_commutator, smul_assoc, sub_smul, hkf, hki, ← sub_smul, smul_smul]
      congr 1
      rw [← sub_inv_mul_qInt, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    intro n
    induction n with
    | zero =>
      rw [pow_one, pow_zero, one_smul]
      have h := hc 0
      rw [pow_zero, one_smul, he, smul_zero, zero_add] at h
      rw [h]
      simp [raiseCoeff]
    | succ n ih =>
      rw [pow_succ', mul_smul, hc, ih, smul_comm f, ← mul_smul, ← pow_succ', ← add_smul,
        raiseCoeff, raiseCoeff, Finset.sum_range_succ _ (n + 1)]
  intro n
  induction n with
  | zero => exact fun _ => by simpa using hv
  | succ n ih =>
    intro hn h
    have := hef n
    rw [h, smul_zero, eq_comm, smul_eq_zero] at this
    exact ih (by omega) (this.resolve_left (raiseCoeff_ne_zero hq (by omega)))

variable [Fintype I]

/-- **No power of `x⁻_{j,r}` vanishes in the quantum loop algebra.** -/
theorem toLoop_x_neg_pow_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (j : I) (r : ℤ)
    (n : ℕ) : toLoop C q (x C q (-1) j r) ^ n ≠ 0 := by
  have hqn : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := fun m hm h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, h⟩)
  obtain ⟨M, v, hv, he, hk⟩ := exists_typeOne_highest (q := q) hC hqn
    (x := fun _ => (n : ℤ)) fun _ => Int.natCast_nonneg n
  intro h
  rw [← map_pow] at h
  have hπ : (Algebra.lsmul ℂ ℂ M : QuantumAffine C q →ₐ[ℂ] End ℂ M) (cHalf C q 1) = 1 :=
    LinearMap.ext M.typeOne.1
  have h0 := map_eq_zero_of_toLoop (π := shiftHom hπ fun _ => r)
    (shiftHom_cHalf hπ _ 1) h
  rw [map_pow, shiftHom_x, Units.val_neg, Units.val_one, neg_one_mul, add_neg_cancel,
    ← map_pow] at h0
  exact x_neg_pow_smul_ne_zero hv he hk j (fun h' => hq (h'.of_pow (C.d_pos j).ne')) n le_rfl
    (LinearMap.congr_fun h0 v)

/-- **No power of `x⁺_{j,r}` vanishes in the quantum loop algebra.** -/
theorem toLoop_x_pos_pow_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (j : I) (r : ℤ)
    (n : ℕ) : toLoop C q (x C q 1 j r) ^ n ≠ 0 := by
  intro h
  rw [← map_pow] at h
  have h0 := map_eq_zero_of_toLoop (π := swapHom (CategoryO.toLoop_cHalf_one C q))
    (swapHom_cHalf _ 1) h
  rw [map_pow, swapHom_x] at h0
  exact toLoop_x_neg_pow_ne_zero hC hq j (-r) n h0

end QuantumGroup.QuantumAffine

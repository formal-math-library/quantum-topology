import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# Detecting zero by one raising element, and the two by two Cartan determinant

In a finite-dimensional algebra with the relations of the Chevalley generators a vector that
commutes with a raising element and has negative pairing with its coroot is zero.  For two nodes
of a datum of finite type and a parameter that is not a root of unity the determinant of the
quantum Cartan matrix in the powers `t ≠ 0` of the parameter is not zero, so that two shifts can
be told apart.

## Main statements

* `QuantumAffine.ChevalleyTriples.eq_zero_of_commute_raise`.
* `QuantumGroup.QuantumAffine.qInt_det_ne_zero`.
-/

open Module QuantumGroup

namespace QuantumAffine.ChevalleyTriples

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {v : I → ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {k : I → Aˣ} {e f : I → A}

/-- A vector of negative pairing at `i` that commutes with the raising element at `i` is zero. -/
theorem eq_zero_of_commute_raise (H : ChevalleyTriples C v k e f) (hC : C.IsFiniteType)
    (hv : ∀ i, ¬ IsOfFinOrder (v i)) {i : I} {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ)
    (hneg : C.toWeight μ i < 0) (he : Commute (e i) y) : y = 0 := by
  by_contra hy0
  have hE : adRaise (e i) (k i) y = 0 := by rw [adRaise_apply, he.eq, sub_self, zero_mul]
  obtain ⟨n, hn, -, -⟩ := (H.string_adjoint hC hv i).ev_nonneg_of_raise_eq_zero (hv i) hy hy0 hE
  rw [corootHom_apply] at hn
  omega

end QuantumAffine.ChevalleyTriples

namespace QuantumGroup

open _root_.QuantumAffine

variable {v : ℂˣ}

/-- A power of an element of infinite order is not one. -/
private theorem pow_ne_one_of_not_isOfFinOrder (hv : ¬ IsOfFinOrder v) {n : ℕ} (hn : n ≠ 0) :
    (v : ℂ) ^ n ≠ 1 := fun h =>
  hv (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn,
    Units.ext (by rwa [Units.val_pow_eq_pow_val, Units.val_one])⟩)

/-- The determinant at a bond of multiplicity `r ∈ {1, 2, 3}`. -/
private theorem bond_det_ne_zero (hv : ¬ IsOfFinOrder v) {r : ℕ} (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    ((v : ℂ) ^ (4 * r) - 1) * ((v : ℂ) ^ 4 - 1) - ((v : ℂ) ^ (2 * r) - 1) ^ 2 * (v : ℂ) ^ 2 ≠
      0 := by
  have hp := fun n hn => pow_ne_one_of_not_isOfFinOrder hv (n := n) hn
  intro h
  rcases hr with rfl | rfl | rfl
  · rcases mul_eq_zero.1 (show ((v : ℂ) ^ 2 - 1) * (((v : ℂ) ^ 2 - 1) *
        ((v : ℂ) ^ 4 + (v : ℂ) ^ 2 + 1)) = 0 by linear_combination h) with h | h
    · exact hp 2 two_ne_zero (sub_eq_zero.1 h)
    rcases mul_eq_zero.1 h with h | h
    · exact hp 2 two_ne_zero (sub_eq_zero.1 h)
    · exact hp 6 (by omega) (by linear_combination ((v : ℂ) ^ 2 - 1) * h)
  · rcases mul_eq_zero.1 (show ((v : ℂ) ^ 4 - 1) * (((v : ℂ) ^ 4 - 1) *
        ((v : ℂ) ^ 4 - (v : ℂ) ^ 2 + 1)) = 0 by linear_combination h) with h | h
    · exact hp 4 (by omega) (sub_eq_zero.1 h)
    rcases mul_eq_zero.1 h with h | h
    · exact hp 4 (by omega) (sub_eq_zero.1 h)
    · exact hp 12 (by omega) (by linear_combination ((v : ℂ) ^ 6 - 1) * ((v : ℂ) ^ 2 + 1) * h)
  · rcases mul_eq_zero.1 (show ((v : ℂ) ^ 6 - 1) * (((v : ℂ) ^ 2 - 1) *
        ((v : ℂ) ^ 8 - (v : ℂ) ^ 4 + 1)) = 0 by linear_combination h) with h | h
    · exact hp 6 (by omega) (sub_eq_zero.1 h)
    rcases mul_eq_zero.1 h with h | h
    · exact hp 2 two_ne_zero (sub_eq_zero.1 h)
    · exact hp 24 (by omega) (by linear_combination ((v : ℂ) ^ 12 - 1) * ((v : ℂ) ^ 4 + 1) * h)

namespace QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- The determinant `[2t] [2t] - [t a_ij] [t a_ji]` of two nodes is not zero. -/
theorem qInt_det_ne_zero (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {i j : I}
    (hij : i ≠ j) {t : ℤ} (ht : t ≠ 0) :
    qInt (qPow C q i) (t * 2) * qInt (qPow C q j) (t * 2) -
      qInt (qPow C q i) (t * C.cartan i j) * qInt (qPow C q j) (t * C.cartan j i) ≠ 0 := by
  wlog hbond : C.cartan i j = 0 ∨ C.cartan i j = -1 generalizing i j
  · have hlt := hC.cartan_mul_cartan_lt_four hij
    have h1 := C.cartan_nonpos i j hij
    have h2 := C.cartan_nonpos j i hij.symm
    have hji : C.cartan j i = -1 := by
      push Not at hbond
      by_contra hne
      have : C.cartan j i ≤ -2 := by
        rcases eq_or_ne (C.cartan j i) 0 with h0 | h0
        · exact absurd ((C.cartan_eq_zero_iff i j).2 h0) hbond.1
        · omega
      have : C.cartan i j ≤ -2 := by omega
      nlinarith
    have := this hij.symm (.inr hji)
    rwa [mul_comm (qInt (qPow C q i) _), mul_comm (qInt (qPow C q i) _)]
  rcases hbond with h0 | h1
  · rw [h0, mul_zero, qInt_zero, zero_mul, sub_zero]
    exact mul_ne_zero (_root_.QuantumAffine.qInt_ne_zero (hq i) (mul_ne_zero ht two_ne_zero))
      (_root_.QuantumAffine.qInt_ne_zero (hq j) (mul_ne_zero ht two_ne_zero))
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℕ, C.cartan j i = -(r : ℤ) ∧ (r = 1 ∨ r = 2 ∨ r = 3) := by
    have hlt := hC.cartan_mul_cartan_lt_four hij
    have h2 := C.cartan_nonpos j i hij.symm
    have h3 : C.cartan j i ≠ 0 := fun h => by
      rw [(C.cartan_eq_zero_iff i j).2 h] at h1; norm_num at h1
    rw [h1] at hlt
    exact ⟨(-C.cartan j i).toNat, by omega, by omega⟩
  set u : ℂˣ := qPow C q j ^ t with hu
  have hu0 : ¬ IsOfFinOrder u := fun h => by
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
    rw [hu, ← zpow_mul] at hn'
    exact hq j (isOfFinOrder_iff_zpow_eq_one.2 ⟨t * n, mul_ne_zero ht hn, hn'⟩)
  have hi : qPow C q i ^ t = u ^ r := by
    have h := qPow_zpow_cartan (C := C) (q := q) i j
    rw [h1, hr, zpow_neg, zpow_neg, inv_inj, zpow_one, zpow_natCast] at h
    rw [hu, h, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  intro h
  apply bond_det_ne_zero hu0 hr'
  have e : ∀ (w : ℂˣ) (a : ℤ), ((w : ℂ) - (w⁻¹ : ℂˣ)) * qInt w (t * a) =
      ((((w ^ t) ^ a : ℂˣ)) : ℂ) - ((((w ^ t) ^ a)⁻¹ : ℂˣ) : ℂ) := fun w a => by
    rw [sub_inv_mul_qInt, zpow_neg, zpow_mul]
  have ei := e (qPow C q i)
  have ej := e (qPow C q j)
  have key : (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * qInt (qPow C q i) (t * 2)) *
        (((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) * qInt (qPow C q j) (t * 2)) -
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * qInt (qPow C q i) (t * C.cartan i j)) *
        (((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) * qInt (qPow C q j) (t * C.cartan j i)) =
      0 := by
    linear_combination
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))) * h
  rw [ei, ej, ei, ej, hi, h1, hr, ← hu] at key
  simp only [zpow_neg, zpow_natCast, zpow_one, Units.val_inv_eq_inv_val, zpow_two,
    Units.val_mul, Units.val_pow_eq_pow_val, inv_inv, mul_inv] at key
  have h0 : (u : ℂ) ≠ 0 := u.ne_zero
  field_simp at key
  linear_combination key

end QuantumAffine

end QuantumGroup

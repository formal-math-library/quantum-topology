/-
The pivotal element of the unrolled quantum group of `sl(2)` at a root of unity.
-/
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.QuantumGroup.Unrolled
import Canon.Lemmas.QuantumGroup.SemiRestricted.Degree

/-!
# The element `K ^ (1 - r)` of `U_q^H sl(2)` is pivotal

The square of the antipode of the unrolled quantum group of `sl(2)` is conjugation by `K`. At
`q = exp (π i / r)` the element `K ^ r` is central, so the square of the antipode is conjugation by
`K ^ (1 - r)` as well.

## Main results

* `QuantumGroup.UnrolledSl2.isPivotalElem_K`: `K` is pivotal.
* `QuantumGroup.UnrolledSl2.K_pow_comm`: `K ^ r` is central.
* `QuantumGroup.UnrolledSl2.isPivotalElem_Kinv_pow`: `K ^ (1 - r)` is pivotal.
-/

open HopfAlgebra

namespace QuantumGroup

namespace UnrolledSl2

/-- An element of the unrolled quantum group that commutes with `E`, `F`, `K` and `H` is central. -/
theorem comm_of_generators {k : Type*} [Field k] {q : kˣ} {c : UnrolledSl2 k q}
    (hE : c * E = E * c) (hF : c * F = F * c) (hK : c * K = K * c) (hH : c * H = H * c)
    (x : UnrolledSl2 k q) : c * x = x * c := by
  have hK' : c * Kinv = Kinv * c := by
    calc c * Kinv = Kinv * (K * c) * Kinv := by rw [← mul_assoc, Kinv_mul_K, one_mul]
      _ = Kinv * c := by rw [← hK, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 s => rw [AlgHom.commutes]; exact (Algebra.commutes s c).symm
  | grade1 i =>
    fin_cases i
    exacts [hE, hF, hK, hK', hH]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- The square of the antipode is conjugation by `K`. -/
theorem antipode_antipode_eq {k : Type*} [Field k] {q : kˣ} (x : UnrolledSl2 k q) :
    antipode k (antipode k x) = K * x * Kinv := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 s =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, antipode_one,
      antipode_one, mul_smul_comm, mul_one, smul_mul_assoc, K_mul_Kinv]
  | grade1 i =>
    fin_cases i
    · change antipode k (antipode k E) = K * E * Kinv
      rw [antipode_E, map_neg, antipode_mul_antidistrib, antipode_E, antipode_Kinv, mul_neg,
        neg_neg, mul_assoc]
    · change antipode k (antipode k F) = K * F * Kinv
      rw [antipode_F, map_neg, antipode_mul_antidistrib, antipode_F, antipode_K, neg_mul, neg_neg]
    · change antipode k (antipode k K) = K * K * Kinv
      rw [antipode_K, antipode_Kinv, mul_assoc, K_mul_Kinv, mul_one]
    · change antipode k (antipode k Kinv) = K * Kinv * Kinv
      rw [antipode_Kinv, antipode_K, K_mul_Kinv, one_mul]
    · change antipode k (antipode k H) = K * H * Kinv
      rw [antipode_H, map_neg, antipode_H, neg_neg, ← H_mul_K, mul_assoc, K_mul_Kinv, mul_one]
  | mul a b ha hb =>
    rw [map_mul, antipode_mul_antidistrib, antipode_mul_antidistrib, ha, hb]
    simp only [mul_assoc, Kinv_mul_K_mul]
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, add_mul]

/-- The element `K` of the unrolled quantum group is pivotal. -/
theorem isPivotalElem_K {k : Type*} [Field k] {q : kˣ} :
    Hopf.IsPivotalElem k (K : UnrolledSl2 k q) :=
  ⟨isGroupLikeElem_K, fun x => by rw [antipode_antipode_eq, antipode_K]⟩

variable {r : ℕ}

/-- At `q = exp (π i / r)` the element `K ^ r` of the unrolled quantum group is central. -/
theorem K_pow_comm (hr : r ≠ 0) (x : UnrolledSl2 ℂ (rootQ r)) : K ^ r * x = x * K ^ r := by
  have h : ∀ {y : UnrolledSl2 ℂ (rootQ r)} {c : ℂ}, K * y = c • (y * K) → c ^ r = 1 →
      K ^ r * y = y * K ^ r := by
    intro y c hy hc
    have h2 : ∀ n : ℕ, K ^ n * y = c ^ n • (y * K ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hy, smul_mul_assoc, smul_smul,
          mul_assoc, ← pow_succ' K, ← pow_succ c]
    rw [h2, hc, one_smul]
  obtain ⟨hq, hq'⟩ := SemiRestricted.rootQ_sq_pow_eq_one hr
  exact comm_of_generators (h K_mul_E hq) (h K_mul_F hq') (by rw [← pow_succ, ← pow_succ'])
    (h (c := 1) (by rw [one_smul, H_mul_K]) (one_pow r)) x

/-- At `q = exp (π i / r)` the element `K ^ (1 - r) = (K⁻¹) ^ (r - 1)` of the unrolled quantum group
is pivotal: it is the product of `K` and the central element `K ^ (-r)`. -/
theorem isPivotalElem_Kinv_pow (hr : r ≠ 0) :
    Hopf.IsPivotalElem ℂ (Kinv ^ (r - 1) : UnrolledSl2 ℂ (rootQ r)) := by
  have hinv : (Kinv ^ r * K ^ r : UnrolledSl2 ℂ (rootQ r)) = 1 ∧
      (K ^ r * Kinv ^ r : UnrolledSl2 ℂ (rootQ r)) = 1 := by
    have h : Commute (Kinv : UnrolledSl2 ℂ (rootQ r)) K := Kinv_mul_K.trans K_mul_Kinv.symm
    rw [← h.mul_pow, ← h.symm.mul_pow, Kinv_mul_K, K_mul_Kinv, one_pow]
    exact ⟨rfl, rfl⟩
  have hc : ∀ x : UnrolledSl2 ℂ (rootQ r), Kinv ^ r * x = x * Kinv ^ r := fun x =>
    calc Kinv ^ r * x = Kinv ^ r * (x * K ^ r) * Kinv ^ r := by
          rw [mul_assoc, mul_assoc, hinv.2, mul_one]
      _ = x * Kinv ^ r := by rw [← K_pow_comm hr, ← mul_assoc, hinv.1, one_mul]
  have h := isPivotalElem_K.mul_of_central (isGroupLikeElem_Kinv.pow (n := r)) hc
  have hK : ∀ m : ℕ, m ≠ 0 → (K * Kinv ^ m : UnrolledSl2 ℂ (rootQ r)) = Kinv ^ (m - 1) := by
    rintro (_ | m) hm
    · exact absurd rfl hm
    · rw [pow_succ', K_mul_Kinv_mul, Nat.add_sub_cancel]
  rwa [hK r hr] at h

end UnrolledSl2

end QuantumGroup

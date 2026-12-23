/-
The sign element as a weighted sum of the lifts of the permutations.
-/
import Canon.Lemmas.Hecke.StabilizerSum
import Canon.Lemmas.KazhdanWenzl.DetLineRoot
import Canon.Lemmas.VerlindeSL.SkeinRelations
import Canon.QuantumGroup.QNumber

/-!
# The sign element as a sum over the permutations

Let `q` be a unit of a field with `q ^ 2` of order larger than `m + 1`.  In the Hecke algebra on
`m + 1` strands with the relation `(T - q ^ 2) (T + 1) = 0` the sign element is
`q ^ (m + 1).choose 2 / [m + 1]!` times the sum of the `(-q ^ (-2)) ^ invCount π • T_π`.

* `QuantumGroup.qInt_succ_eq`: a quantum integer as a geometric sum.
* `QuantumGroup.FRT.qFactorial_eq`: the quantum factorial as the generating function of the
  inversions.
* `QuantumGroup.FRT.signElt_eq_smul_permSum`: the sign element.
-/

open Finset Garside.Perm

namespace QuantumGroup

variable {k : Type*} [Field k]

/-- The quantum integer `[j + 1]` is `q ^ j` times the sum of the `q ^ (-2 i)`, `i ≤ j`. -/
theorem qInt_succ_eq (q : kˣ) (j : ℕ) :
    qInt q ((j : ℤ) + 1) = (q : k) ^ j * ∑ i ∈ range (j + 1), ((↑(q ^ 2)⁻¹ : k)) ^ i := by
  have hs : ((j : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have hn : ((j : ℤ) + 1).natAbs = j + 1 := by omega
  rw [qInt, hs, hn, Int.cast_one, one_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  refine congrArg Units.val ?_
  rw [show (((j + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ)) = (j : ℤ) + -(2 * (i : ℤ)) by push_cast; ring,
    zpow_add, zpow_natCast, zpow_neg, show (2 * (i : ℤ)) = ((2 * i : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, pow_mul, inv_pow]

namespace FRT

variable {k : Type*} [Field k] (q : kˣ) {m : ℕ}

/-- The quantum factorial is `q ^ n.choose 2` times the generating function of the inversions
at `q ^ (-2)`. -/
theorem qFactorial_eq (n : ℕ) : QuantumGroup.qFactorial q n =
    (q : k) ^ n.choose 2 * ∑ π : Equiv.Perm (Fin n), ((↑(q ^ 2)⁻¹ : k)) ^ invCount π := by
  rw [sum_pow_invCount, QuantumGroup.qFactorial]
  simp only [QuantumGroup.qInt_succ_eq, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right]

/-- The generating function of the inversions at `q ^ (-2)` does not vanish below the order of
`q ^ 2`. -/
theorem sum_pow_invCount_ne_zero {n : ℕ} (h : n < orderOf (q ^ 2)) :
    ∑ π : Equiv.Perm (Fin n), ((↑(q ^ 2)⁻¹ : k)) ^ invCount π ≠ 0 := by
  rw [sum_pow_invCount]
  refine Finset.prod_ne_zero_iff.2 fun j hj hsum => ?_
  have h1 : (↑(q ^ 2)⁻¹ : k) ^ (j + 1) = 1 := by
    have := geom_sum_mul (↑(q ^ 2)⁻¹ : k) (j + 1)
    rw [hsum, zero_mul] at this
    exact sub_eq_zero.1 this.symm
  have h2 : ((q ^ 2)⁻¹) ^ (j + 1) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h1]; rfl)
  rw [inv_pow, inv_eq_one] at h2
  have := orderOf_le_of_pow_eq_one (Nat.succ_pos j) h2
  have := Finset.mem_range.1 hj
  omega

/-- The generator `T i` of the Hecke algebra on `m + 1` strands with parameter `q ^ 2`. -/
noncomputable abbrev genSq (i : Fin m) : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1) :=
  HeckeAlgebraB.T _ _ ⟨i, by omega⟩

/-- The generators satisfy the braid relations. -/
theorem braidRel_genSq : BraidRel (genSq q (m := m)) :=
  ⟨fun _ _ h => HeckeAlgebraB.T_comm _ _ (n := m + 1) _ _ h,
    fun _ _ h => HeckeAlgebraB.T_braid _ _ (n := m + 1) _ _ h.symm⟩

/-- An element that all generators multiply by `-1` is multiplied by a sign by the lift of a
permutation. -/
theorem permBraid_mul_eq_neg_one_pow {e : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1)}
    (h : ∀ j, HeckeAlgebraB.T _ _ j * e = -e) (π : Equiv.Perm (Fin (m + 1))) :
    permBraid (genSq q) π * e = (-1 : k) ^ invCount π • e := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm (braidRel_genSq q) hw, show invCount (wordPerm w) = w.length from hw]
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, h, List.length_cons]
    module

/-- **The sign element is the normalised alternating sum of the lifts of the permutations.** -/
theorem signElt_eq_smul_permSum (h : m + 1 < orderOf (q ^ 2)) (h1 : 1 + (q : k) ^ 2 ≠ 0) :
    signElt q (m + 1) = ((QuantumGroup.qFactorial q (m + 1))⁻¹ * (q : k) ^ (m + 1).choose 2) •
      ∑ π : Equiv.Perm (Fin (m + 1)),
        (-(↑(q ^ 2)⁻¹ : k)) ^ invCount π • permBraid (genSq q) π := by
  classical
  let c : k := (QuantumGroup.qFactorial q (m + 1))⁻¹ * (q : k) ^ (m + 1).choose 2
  let P : k := ∑ π : Equiv.Perm (Fin (m + 1)), ((↑(q ^ 2)⁻¹ : k)) ^ invCount π
  let S : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1) :=
    ∑ π : Equiv.Perm (Fin (m + 1)), (-(↑(q ^ 2)⁻¹ : k)) ^ invCount π • permBraid (genSq q) π
  have hcP : c * P = 1 := by
    have hP : P ≠ 0 := sum_pow_invCount_ne_zero q h
    change (QuantumGroup.qFactorial q (m + 1))⁻¹ * (q : k) ^ (m + 1).choose 2 * P = 1
    rw [qFactorial_eq q (m + 1), mul_assoc, inv_mul_cancel₀]
    exact mul_ne_zero (pow_ne_zero _ q.ne_zero) hP
  have habs : ∀ e : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1),
      (∀ j, HeckeAlgebraB.T _ _ j * e = -e) → (c • S) * e = e := by
    intro e he
    have h1 : S * e = P • e := by
      rw [Finset.sum_mul, Finset.sum_smul]
      refine sum_congr rfl fun π _ => ?_
      rw [smul_mul_assoc, permBraid_mul_eq_neg_one_pow q he, smul_smul, ← mul_pow, neg_mul_neg,
        mul_one]
    rw [smul_mul_assoc, h1, smul_smul, hcP, one_smul]
  have hq : ∀ i, genSq q i * genSq q i = ((q : k) ^ 2 - 1) • genSq q (m := m) i +
      ((q : k) ^ 2) • (1 : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1)) := fun i =>
    (HeckeAlgebraB.T_mul_self _ _ (n := m + 1) _).trans (by rw [Algebra.algebraMap_eq_smul_one])
  have hu : (↑(q ^ 2)⁻¹ : k) * (q : k) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
  have hc : (-(↑(q ^ 2)⁻¹ : k)) * (-(↑(q ^ 2)⁻¹ : k)) * (q : k) ^ 2 =
      1 + (-(↑(q ^ 2)⁻¹ : k)) * ((q : k) ^ 2 - 1) := by
    linear_combination ((↑(q ^ 2)⁻¹ : k) + 1) * hu
  have hS : stabSum (genSq q) (-(↑(q ^ 2)⁻¹ : k)) (fun _ : Fin (m + 1) => ()) = S := by
    rw [stabSum, show colourStab (fun _ : Fin (m + 1) => ()) = Finset.univ from
      Finset.filter_true_of_mem fun _ _ _ => rfl]
  have hev : -(↑(q ^ 2)⁻¹ : k) * (q : k) ^ 2 = -1 := by rw [neg_mul, hu]
  have hT : ∀ j : Fin (m + 1 - 1),
      HeckeAlgebraB.T _ _ j * (c • S) = -(c • S) ∧ (c • S) * HeckeAlgebraB.T _ _ j = -(c • S) := by
    intro j
    have hj : (j : ℕ) < m := by omega
    have h1 := gen_mul_stabSum (braidRel_genSq q) hq hc (f := fun _ : Fin (m + 1) => ())
      (i := ⟨j, hj⟩) rfl
    have h2 := stabSum_mul_gen (braidRel_genSq q) hq hc (f := fun _ : Fin (m + 1) => ())
      (i := ⟨j, hj⟩) rfl
    rw [hS, hev, neg_one_smul] at h1 h2
    constructor
    · rw [mul_smul_comm, ← smul_neg]
      exact congrArg (c • ·) h1
    · rw [smul_mul_assoc, ← smul_neg]
      exact congrArg (c • ·) h2
  have hne : signElt q (m + 1) ≠ (0 : HeckeAlgebraB k _ _ (m + 1)) := fun h0 => by
    have hN := signFn_signVec_ne_zero_of_lt_orderOf q h
    have hw := wordRep_signElt q (m + 1) (signVec q (m + 1))
    rw [h0, map_zero, LinearMap.zero_apply, div_self hN, one_smul] at hw
    exact hN (by rw [← hw, map_zero])
  refine (eq_signElt h1 ?_ (fun h0 => hne ?_) (fun j => (hT j).1) fun j => (hT j).2).symm
  · exact habs _ fun j => (hT j).1
  · have he := habs (signElt q (m + 1)) (OqSL.T_mul_signElt q (m + 1))
    rw [h0, zero_mul] at he
    exact he.symm

end FRT

end QuantumGroup

/-
The iterated q-commutators of the generators of the positive part of a quantum group.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.RankTwo
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# Iterated q-commutators in the positive part of a quantum group

`Canon.QuantumGroup.iterComm D q i j n` applies the q-commutator with the generator `θ i`, whose
scalar depends on the degree, `n` times to the generator `θ j`.  It is the iterated q-commutator
`Published3.QuantumGroup.iteratedQCommutator` of the two generators for the braiding with the
entries `q_i ^ 2` and `q_i ^ (a i j)`, where `q_i = q ^ (d i)`.
-/

open Canon.QuantumGroup Canon.RootDatum.TriangularModel Finsupp

namespace Published3.Links

/-- **Iterated q-commutators.**  For all `i`, `j` and `n` the `n`-th iterated q-commutator of the
generators `θ i` and `θ j` of the positive part of a quantum group is the element `(ad_c x)^n (y)`
for `x = θ i`, `y = θ j` and the braiding with `c (x ⊗ x) = q_i ^ 2 • (x ⊗ x)` and
`c (x ⊗ y) = q_i ^ (a i j) • (y ⊗ x)`. -/
theorem iterComm_eq_iteratedQCommutator {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k]
    (q : kˣ) (i j : I) (n : ℕ) :
    iterComm D q i j n = Published3.QuantumGroup.iteratedQCommutator
      (((q ^ D.d i) ^ 2 : kˣ) : k) (((q ^ D.d i) ^ D.a i j : kˣ) : k) (theta D q i) (theta D q j)
      n := by
  suffices h : iterComm D q i j n = Published3.QuantumGroup.iteratedQCommutator
      (((q ^ D.d i) ^ 2 : kˣ) : k) (((q ^ D.d i) ^ D.a i j : kˣ) : k) (theta D q i) (theta D q j)
      n ∧ iterComm D q i j n ∈ Pos.degreePart D q (single i (n : ℤ) + single j 1) from h.1
  induction n with
  | zero => exact ⟨iterComm_zero i j, by simpa using Pos.theta_mem_degreePart j⟩
  | succ n ih =>
    obtain ⟨e, hm⟩ := ih
    have hf : D.form (single i 1) (single i (n : ℤ) + single j 1) =
        (D.d i : ℤ) * (D.a i j + 2 * n) := by
      rw [map_add, D.form_single, D.form_single, Canon.CartanDatum.dot_self,
        Canon.CartanDatum.dot]
      ring
    have hs : iterComm D q i j (n + 1) = theta D q i * iterComm D q i j n -
        ((q ^ D.form (single i 1) (single i (n : ℤ) + single j 1) : kˣ) : k) •
          (iterComm D q i j n * theta D q i) := by
      rw [iterComm, pow_succ', Module.End.mul_apply, ← iterComm, Pos.qComm_apply,
        Pos.twist_of_mem hm, smul_mul_assoc]
    constructor
    · have hq : ((q ^ ((D.d i : ℤ) * (D.a i j + 2 * n)) : kˣ) : k) =
          (((q ^ D.d i) ^ D.a i j : kˣ) : k) * (((q ^ D.d i) ^ 2 : kˣ) : k) ^ n := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_mul, zpow_natCast, zpow_add, zpow_mul]
        norm_cast
      rw [hs, hf, hq, e]
      exact (_root_.QuantumGroup.qString_succ _ _ _ _ n).symm
    · have hd : single i ((n + 1 : ℕ) : ℤ) + single j 1 =
          single i 1 + (single i (n : ℤ) + single j 1) := by
        rw [← add_assoc, ← single_add, Nat.cast_succ, add_comm (n : ℤ)]
      rw [hs, hd]
      refine sub_mem (Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) hm)
        (Submodule.smul_mem _ _ ?_)
      rw [add_comm]
      exact Pos.mul_mem_degreePart hm (Pos.theta_mem_degreePart i)

end Published3.Links

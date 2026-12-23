/-
The iterated twisted commutators of two lowering generators of a quantum group.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.Coideal
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# Iterated twisted commutators of lowering generators

The study of Lusztig's symmetries uses elements `Canon.QuantumGroup.iteratedF D q i l s` of a
quantum group, in which `F_i` is multiplied `s` times from the right to `F_l` and a multiple of the
product from the left is taken away.  They are the iterated q-commutators
`Published3.QuantumGroup.iteratedQCommutator` of `F_i` and `F_l` in the opposite algebra.  In the
algebra itself they are non-zero multiples of the iterated q-commutators for the inverse braiding.

## Main results

* `Published3.Links.SerreCommutators.op_iteratedF`: the equality in the opposite algebra.
* `Published3.Links.SerreCommutators.iteratedF_eq_smul`: the multiple in the algebra itself.
-/

open Finsupp MulOpposite
open Canon.RootDatum.TriangularModel Canon.QuantumGroup

namespace Published3.Links.SerreCommutators

section Algebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The iterated q-commutators of the opposite algebra are multiples of those of the algebra for
the inverse braiding. -/
theorem iteratedQCommutator_op (p r : kˣ) (x y : A) (n : ℕ) :
    QuantumGroup.iteratedQCommutator (p : k) (r : k) (op x) (op y) n =
      op ((((-r) ^ n * p ^ n.choose 2 : kˣ) : k) •
        QuantumGroup.iteratedQCommutator ((p⁻¹ : kˣ) : k) ((r⁻¹ : kˣ) : k) x y n) := by
  induction n with
  | zero => simp [QuantumGroup.iteratedQCommutator]
  | succ n ih =>
    simp only [QuantumGroup.iteratedQCommutator, _root_.QuantumGroup.qString_succ] at ih ⊢
    rw [ih, ← op_mul, ← op_mul, ← op_smul, ← op_sub]
    congr 1
    have hu := Units.mul_inv (r * p ^ n)
    rw [mul_inv, ← inv_pow, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val] at hu
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add, pow_succ]
    generalize _root_.QuantumGroup.qString ((r⁻¹ : kˣ) : k) ((p⁻¹ : kˣ) : k) x y n = v
    simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, smul_mul_assoc,
      mul_smul_comm]
    linear_combination (norm := module) (-((-r : k) ^ n * p ^ n.choose 2) * hu) • (v * x)

end Algebra

variable {I : Type*} {D : Canon.CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- The degree of an iterated twisted commutator of two generators of the positive half. -/
theorem qComm_pow_theta_mem (i l : I) (s : ℕ) :
    (Pos.qComm D q i ^ s) (theta D q l) ∈
      Pos.degreePart D q (single i (s : ℤ) + single l 1) := by
  induction s with
  | zero => simpa using Pos.theta_mem_degreePart l
  | succ s hm =>
    rw [pow_succ', Module.End.mul_apply, Pos.qComm_apply, Pos.twist_of_mem hm, smul_mul_assoc]
    have h1 := Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) hm
    have h2 := Pos.mul_mem_degreePart hm (Pos.theta_mem_degreePart (q := q) i)
    have e1 : single i ((s + 1 : ℕ) : ℤ) + single l (1 : ℤ) =
        single i 1 + (single i (s : ℤ) + single l 1) := by
      rw [← add_assoc, ← single_add, Nat.cast_add, Nat.cast_one, add_comm (s : ℤ)]
    exact sub_mem (e1 ▸ h1) (Submodule.smul_mem _ _ ((e1.trans (add_comm _ _)) ▸ h2))

/-- **Iterated twisted commutators of lowering generators.**  In the opposite algebra of the quantum
group the elements `f_s` made from `F_i` and `F_l` are the iterated q-commutators for the braiding
`q ^ (α_i, α_i)`, `q ^ (α_i, α_l)`. -/
theorem op_iteratedF (i l : I) (s : ℕ) :
    op (iteratedF D q i l s) =
      QuantumGroup.iteratedQCommutator ((q ^ D.form (single i 1) (single i 1) : kˣ) : k)
        ((q ^ D.form (single i 1) (single l 1) : kˣ) : k) (op (F i)) (op (F l)) s := by
  induction s with
  | zero => simp [iteratedF, QuantumGroup.iteratedQCommutator]
  | succ s ih =>
    rw [QuantumGroup.iteratedQCommutator, _root_.QuantumGroup.qString_succ]
    rw [QuantumGroup.iteratedQCommutator] at ih
    have hf : (q ^ D.form (single i 1) (single i (s : ℤ) + single l 1) : kˣ) =
        q ^ D.form (single i 1) (single l 1) * (q ^ D.form (single i 1) (single i 1)) ^ s := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add, map_add, ← mul_one (s : ℤ), ← smul_eq_mul,
        ← smul_single, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
      ring_nf
    rw [← ih, iteratedF, pow_succ', Module.End.mul_apply, Pos.qComm_apply,
      Pos.twist_of_mem (qComm_pow_theta_mem i l s), hf]
    simp [iteratedF]

/-- In the quantum group itself the elements `f_s` made from `F_i` and `F_l` are non-zero multiples
of the iterated q-commutators for the inverse braiding. -/
theorem iteratedF_eq_smul (i l : I) (s : ℕ) :
    iteratedF D q i l s =
      (((-q ^ D.form (single i 1) (single l 1)) ^ s *
        (q ^ D.form (single i 1) (single i 1)) ^ s.choose 2 : kˣ) : k) •
        QuantumGroup.iteratedQCommutator ((q ^ (-D.form (single i 1) (single i 1)) : kˣ) : k)
          ((q ^ (-D.form (single i 1) (single l 1)) : kˣ) : k) (F i) (F l) s := by
  have h := op_iteratedF (D := D) (q := q) i l s
  rw [iteratedQCommutator_op] at h
  simpa only [zpow_neg] using op_injective h

end Published3.Links.SerreCommutators

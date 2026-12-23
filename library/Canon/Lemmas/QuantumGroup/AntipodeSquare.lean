/-
The square of the antipode of the quantum group.
-/
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The square of the antipode of `U_q(𝔤)`

For the Hopf algebra `U_q(𝔤)`, with `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `S E_i = -E_i K_i⁻¹`, in
the vocabulary of Mathlib's `HopfAlgebra`:

* `Uq.hopfAntipode_E`, `Uq.hopfAntipode_F`, `Uq.hopfAntipode_K`, `Uq.hopfAntipode_mul`: the
  antipode on the generators and on products;
* `Uq.isGroupLikeElem_K`: the generators `K_μ` are group-like;
* `Uq.conj_K_E`, `Uq.conj_K_F`: conjugation by `K_μ` on `E_i` and `F_i`;
* `Uq.antipode_antipode_E`, `Uq.antipode_antipode_F`, `Uq.antipode_antipode_K`: the square of the
  antipode multiplies `E_i` by `q_i²` and `F_i` by `q_i⁻²`, and fixes `K_μ`;
* `Uq.antipode_antipode_eq_conj`: `S (S x) = K_μ x K_μ⁻¹` for every `μ` whose pairing with each
  simple root `α_i` is `(α_i, α_i) = 2 d_i`, such as `μ = 2ρ`, the sum of the positive roots;
* in rank one, on the root lattice: `Uq.E_ne_zero_rootLattice`,
  `Uq.antipode_antipode_E_ne_rootLattice`, `Uq.antipode_antipode_E_ne_conj_K_neg_root`: when
  `q_i⁴ ≠ 1` the square of the antipode is neither the identity nor the conjugation by `K_i⁻¹`.
-/

namespace QuantumGroup

namespace Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `S E_i = -E_i K_i⁻¹` for the antipode of the Hopf algebra `U_q(𝔤)`. -/
theorem hopfAntipode_E (i : I) :
    HopfAlgebra.antipode k (E k q R i) = -(E k q R i * K k q R (-R.root i)) := by
  rw [antipode_apply, antipode_E, MulOpposite.unop_op]

/-- `S F_i = -K_i F_i` for the antipode of the Hopf algebra `U_q(𝔤)`. -/
theorem hopfAntipode_F (i : I) :
    HopfAlgebra.antipode k (F k q R i) = -(K k q R (R.root i) * F k q R i) := by
  rw [antipode_apply, antipode_F, MulOpposite.unop_op]

/-- `S K_μ = K_(-μ)` for the antipode of the Hopf algebra `U_q(𝔤)`. -/
theorem hopfAntipode_K (μ : Λ) : HopfAlgebra.antipode k (K k q R μ) = K k q R (-μ) := by
  rw [antipode_apply, antipode_K, MulOpposite.unop_op]

/-- The antipode of the Hopf algebra `U_q(𝔤)` reverses products. -/
theorem hopfAntipode_mul (x y : Uq k q R) :
    HopfAlgebra.antipode k (x * y) = HopfAlgebra.antipode k y * HopfAlgebra.antipode k x := by
  rw [antipode_apply, antipode_apply, antipode_apply, map_mul, MulOpposite.unop_mul]

/-- The generators `K_μ` of `U_q(𝔤)` are group-like. -/
theorem isGroupLikeElem_K (μ : Λ) : IsGroupLikeElem k (K k q R μ) where
  counit_eq_one := by rw [counit_apply, counit_K]
  comul_eq_tmul_self := by rw [comul_apply, comul_K]

/-- Conjugation by `K_μ` multiplies `E_i` by `q ^ (pairing i μ)`. -/
theorem conj_K_E (μ : Λ) (i : I) :
    K k q R μ * E k q R i * K k q R (-μ) = ((q ^ R.pairing i μ : kˣ) : k) • E k q R i := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one]

/-- Conjugation by `K_μ` multiplies `F_i` by `q ^ (-pairing i μ)`. -/
theorem conj_K_F (μ : Λ) (i : I) :
    K k q R μ * F k q R i * K k q R (-μ) = ((q ^ (-R.pairing i μ) : kˣ) : k) • F k q R i := by
  rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one]

/-- The square of the antipode multiplies `E_i` by `q_i² = q ^ (2 d_i)`. -/
theorem antipode_antipode_E (i : I) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (E k q R i)) =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • E k q R i := by
  rw [hopfAntipode_E, map_neg, hopfAntipode_mul, hopfAntipode_E, hopfAntipode_K, neg_neg,
    mul_neg, neg_neg, ← mul_assoc, conj_K_E, pairing_root_self]

/-- The square of the antipode multiplies `F_i` by `q_i⁻² = q ^ (-2 d_i)`. -/
theorem antipode_antipode_F (i : I) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (F k q R i)) =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) • F k q R i := by
  rw [hopfAntipode_F, map_neg, hopfAntipode_mul, hopfAntipode_F, hopfAntipode_K,
    neg_mul, neg_neg, conj_K_F, pairing_root_self]

/-- The square of the antipode fixes `K_μ`. -/
theorem antipode_antipode_K (μ : Λ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (K k q R μ)) = K k q R μ := by
  rw [hopfAntipode_K, hopfAntipode_K, neg_neg]

/-- The square of the antipode of `U_q(𝔤)` is the conjugation by `K_μ`, for every `μ` whose
pairing with each simple root `α_i` is `(α_i, α_i) = 2 d_i`; the sum `2ρ` of the positive roots
is such a `μ`. -/
theorem antipode_antipode_eq_conj (μ : Λ) (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
    (x : Uq k q R) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = K k q R μ * x * K k q R (-μ) := by
  induction x using induction_on with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, HopfAlgebra.antipode_one,
      HopfAlgebra.antipode_one, mul_smul_comm, mul_one, smul_mul_assoc, K_mul_K_neg]
  | E i => rw [antipode_antipode_E, conj_K_E, hμ]
  | F i => rw [antipode_antipode_F, conj_K_F, hμ]
  | K ν => rw [antipode_antipode_K, K_comm, mul_assoc, K_mul_K_neg, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul]
  | mul x y hx hy =>
    rw [hopfAntipode_mul, hopfAntipode_mul, hx, hy]
    calc K k q R μ * x * K k q R (-μ) * (K k q R μ * y * K k q R (-μ))
        = K k q R μ * x * (K k q R (-μ) * K k q R μ) * y * K k q R (-μ) := by
          simp only [mul_assoc]
      _ = K k q R μ * (x * y) * K k q R (-μ) := by
          rw [K_neg_mul_K, mul_one, mul_assoc (K k q R μ)]

end General

section RankOne

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}

/-- A unit `v` of a field with `v ^ 4 ≠ 1` has `v - v⁻¹ ≠ 0`. -/
theorem val_sub_val_inv_ne_zero_of_pow_four_ne_one {v : kˣ} (hv : v ^ 4 ≠ 1) :
    (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := by
  intro h0
  have h1 : v = v⁻¹ := Units.ext (sub_eq_zero.mp h0)
  have h2 : v ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h1]; exact mul_inv_cancel v
  exact hv (by rw [show 4 = 2 * 2 from rfl, pow_mul, h2, one_pow])

/-- `(q ^ d) ^ 4 = (q ^ (2 d)) ^ 2`, with integer exponents on the right. -/
theorem pow_four_eq_zpow (d : ℕ) : (q ^ d) ^ 4 = (q ^ (2 * (d : ℤ))) ^ (2 : ℤ) := by
  rw [← zpow_natCast q d, ← zpow_natCast _ 4, ← zpow_mul, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- In rank one, the generator `E` of `U_q(𝔤)` on the root lattice is not zero when `q_i² ≠ 1`:
it acts by a nonzero matrix on the Weyl module of dimension two. -/
theorem E_ne_zero_rootLattice
    (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0) (i : I) :
    E k q (RootDatum.rootLattice C) i ≠ 0 := by
  intro h0
  have h1 := congrArg (Sl2Weyl.rootLatticeRep q 1 hv) h0
  rw [Sl2Weyl.rootLatticeRep_E, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 1
  rw [Sl2Weyl.E_apply] at h2
  simp at h2

/-- In rank one, on the root lattice and for `q_i⁴ ≠ 1`, the square of the antipode of `U_q(𝔤)`
is not the identity: it does not fix `E`. -/
theorem antipode_antipode_E_ne_rootLattice (hq : (q ^ C.d default) ^ 4 ≠ 1) (i : I) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (E k q (RootDatum.rootLattice C) i)) ≠
      E k q (RootDatum.rootLattice C) i := by
  intro h
  rw [antipode_antipode_E, Subsingleton.elim i default] at h
  have h1 : q ^ (2 * (C.d default : ℤ)) = 1 := Units.ext <|
    smul_left_injective k (E_ne_zero_rootLattice q (val_sub_val_inv_ne_zero_of_pow_four_ne_one hq)
      default) (h.trans (one_smul k _).symm)
  exact hq (by rw [pow_four_eq_zpow, h1, one_zpow])

/-- In rank one, on the root lattice and for `q_i⁴ ≠ 1`, the square of the antipode of `U_q(𝔤)`
is not the conjugation by `K_i⁻¹`: the two differ on `E`. -/
theorem antipode_antipode_E_ne_conj_K_neg_root (hq : (q ^ C.d default) ^ 4 ≠ 1) (i : I) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (E k q (RootDatum.rootLattice C) i)) ≠
      K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) *
        E k q (RootDatum.rootLattice C) i *
        K k q (RootDatum.rootLattice C) (- -(RootDatum.rootLattice C).root i) := by
  intro h
  rw [antipode_antipode_E, conj_K_E, map_neg, pairing_root_self, Subsingleton.elim i default] at h
  have h1 : q ^ (2 * (C.d default : ℤ)) = q ^ (-(2 * (C.d default : ℤ))) := Units.ext <|
    smul_left_injective k (E_ne_zero_rootLattice q (val_sub_val_inv_ne_zero_of_pow_four_ne_one hq)
      default) h
  refine hq ?_
  rw [pow_four_eq_zpow, zpow_two]
  nth_rewrite 2 [h1]
  rw [zpow_neg, mul_inv_cancel]

end RankOne

end Uq

end QuantumGroup

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.SemidirectProduct

namespace KleinBottleLex

open Multiplicative

/-- In the Klein bottle group `ℤ ⋊ ℤ`, with `a` the generator of the first factor and `t` that of
the second, `a` lies in the lexicographic cone (second coordinate first) while `t * a * t⁻¹`,
which is `a⁻¹`, does not: the cone is not invariant under conjugation. -/
theorem not_conj_mem_lexSdp :
    SemidirectProduct.inl (ofAdd 1) ∈ {x : SemidirectProduct (Multiplicative ℤ)
        (Multiplicative ℤ) (zpowersHom (MulAut (Multiplicative ℤ))
          (MulEquiv.inv (Multiplicative ℤ))) |
        0 < x.right.toAdd ∨ (x.right = 1 ∧ 0 < x.left.toAdd)} ∧
      SemidirectProduct.inr (ofAdd 1) * SemidirectProduct.inl (ofAdd 1) *
          (SemidirectProduct.inr (ofAdd 1))⁻¹ ∉ {x : SemidirectProduct (Multiplicative ℤ)
        (Multiplicative ℤ) (zpowersHom (MulAut (Multiplicative ℤ))
          (MulEquiv.inv (Multiplicative ℤ))) |
        0 < x.right.toAdd ∨ (x.right = 1 ∧ 0 < x.left.toAdd)} := by
  simp only [Set.mem_ofPred_eq, SemidirectProduct.right_inl, toAdd_one, lt_self_iff_false,
    SemidirectProduct.left_inl, toAdd_ofAdd, zero_lt_one, and_self, or_true,
    SemidirectProduct.mul_right, SemidirectProduct.right_inr, mul_one, SemidirectProduct.inv_right,
    mul_inv_cancel, SemidirectProduct.mul_left, SemidirectProduct.left_inr, zpowersHom_apply,
    zpow_ofNat, pow_one, MulEquiv.inv_apply, one_mul, SemidirectProduct.inv_left, toAdd_inv,
    Int.reduceNeg, zpow_neg, inv_one, MulAut.inv_apply, MulEquiv.inv_symm, Int.neg_pos,
    Int.reduceLT, and_false, or_self, not_false_eq_true]

end KleinBottleLex

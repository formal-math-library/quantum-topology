import Canon.Lemmas.RingTheory.RightFractions
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Inverses of right fractions

Let `B ≤ A` be subalgebras of a division ring `D` as in `Canon.Lemmas.RingTheory.RightFractions`:
non-zero elements of `B` have non-zero common right multiples in `B`, and `A` is spanned by
elements normalising `B`. If moreover finitely many elements of `A` generate `A` as a right
module over `B`, then the inverse of a non-zero right fraction `a * b⁻¹` (`a ∈ A`, `b ∈ B`) is
again such a fraction, so that these fractions form a division subring of `D`.

The proof is a dimension count: the fractions of `B` by itself form a division subring `K` of
`D`, the right fractions of `A` by `B` form a right vector space of finite dimension over `K`,
and left multiplication by `a ≠ 0` is an injective, hence surjective, endomorphism of it.

## Main definitions and results

* `RightFractions.selfFractions B hOre`: the fractions of `B` by itself, as a subfield of the
  opposite division ring (so that `D` is a module over it by multiplication on the right).
* `RightFractions.IsRightFraction.inv`: the inverse of a right fraction is a right fraction.
-/

namespace RightFractions

variable {R D : Type*} [CommRing R] [DivisionRing D] [Algebra R D] {A B : Subalgebra R D}

/-- The right fractions `b * c⁻¹` of a subalgebra `B` of a division ring by itself, when non-zero
elements of `B` have non-zero common right multiples: a division subring, written here as a
subfield of the opposite division ring so that it acts on `D` by multiplication on the right. -/
def selfFractions (B : Subalgebra R D)
    (hOre : ∀ b ∈ B, ∀ b' ∈ B, b ≠ 0 → b' ≠ 0 →
      ∃ c ∈ B, ∃ c' ∈ B, c ≠ 0 ∧ c' ≠ 0 ∧ b * c = b' * c') : Subfield Dᵐᵒᵖ where
  carrier := {x | IsRightFraction B B x.unop}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a', ha', b', hb', hb'0, hxe⟩ := hx
    change IsRightFraction B B (y.unop * x.unop)
    rw [hxe, ← mul_assoc]
    exact (IsRightFraction.mul_mem_den le_rfl hOre hy ha').mul_inv hb' hb'0
  one_mem' := isRightFraction_of_mem B.one_mem
  add_mem' := fun hx hy => IsRightFraction.add le_rfl hOre hx hy
  zero_mem' := isRightFraction_of_mem B.zero_mem
  neg_mem' := by
    rintro x ⟨a, ha, b, hb, hb0, hx⟩
    exact ⟨-a, B.neg_mem ha, b, hb, hb0, by rw [MulOpposite.unop_neg, hx, neg_mul]⟩
  inv_mem' := by
    rintro x ⟨a, ha, b, hb, hb0, hx⟩
    change IsRightFraction B B (x⁻¹).unop
    rw [MulOpposite.unop_inv, hx]
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, inv_zero]
      exact isRightFraction_of_mem B.zero_mem
    · exact ⟨b, hb, a, ha, ha0, by rw [mul_inv_rev, inv_inv]⟩

section Inverse

variable (hBA : B ≤ A)
  (hOre : ∀ b ∈ B, ∀ b' ∈ B, b ≠ 0 → b' ≠ 0 →
    ∃ c ∈ B, ∃ c' ∈ B, c ≠ 0 ∧ c' ≠ 0 ∧ b * c = b' * c')
  {M : Set D} (hMA : M ⊆ A) (hspan : (A : Set D) ⊆ Submodule.span R M)
  (hconj : ∀ m ∈ M, ∀ b ∈ B, b ≠ 0 → ∃ b' ∈ B, b' ≠ 0 ∧ b * m = m * b')
  {M₀ : Set D} (hM₀A : M₀ ⊆ A) (hM₀ : ∀ m ∈ M, ∃ m₀ ∈ M₀, ∃ b ∈ B, m = m₀ * b)

include hBA hOre hM₀A in
/-- Every element of the right span of a subset of `A` over the fractions of `B` is a right
fraction of `A` by `B`. -/
theorem isRightFraction_of_mem_span {y : D}
    (hy : y ∈ Submodule.span (selfFractions B hOre) M₀) : IsRightFraction A B y := by
  refine Submodule.span_induction (p := fun y _ => IsRightFraction A B y) ?_ ?_ ?_ ?_ hy
  · intro m hm
    exact isRightFraction_of_mem (hM₀A hm)
  · exact isRightFraction_of_mem A.zero_mem
  · intro u v _ _ hu hv
    exact hu.add hBA hOre hv
  · intro k u _ hu
    obtain ⟨a, ha, b, hb, hb0, hk⟩ := k.2
    change IsRightFraction A B (u * (k : Dᵐᵒᵖ).unop)
    rw [hk, ← mul_assoc]
    exact (hu.mul_mem_den hBA hOre ha).mul_inv hb hb0

include hspan hM₀ in
/-- Every right fraction of `A` by `B` lies in the right span, over the fractions of `B`, of a
set `M₀` such that the spanning elements of `A` are right multiples of elements of `M₀` by
elements of `B`. -/
theorem mem_span_of_isRightFraction {y : D} (hy : IsRightFraction A B y) :
    y ∈ Submodule.span (selfFractions B hOre) M₀ := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hy
  have haV : a ∈ Submodule.span (selfFractions B hOre) M₀ := by
    refine Submodule.span_induction
      (p := fun y _ => y ∈ Submodule.span (selfFractions B hOre) M₀) ?_ ?_ ?_ ?_ (hspan ha)
    · intro m hm
      obtain ⟨m₀, hm₀, b', hb', rfl⟩ := hM₀ m hm
      exact Submodule.smul_mem _
        (⟨MulOpposite.op b', isRightFraction_of_mem hb'⟩ : selfFractions B hOre)
        (Submodule.subset_span hm₀)
    · exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      have h := Submodule.smul_mem _ (⟨MulOpposite.op (algebraMap R D r),
        isRightFraction_of_mem (B.algebraMap_mem r)⟩ : selfFractions B hOre) hu
      rw [Algebra.smul_def, Algebra.commutes]
      exact h
  exact Submodule.smul_mem _ (⟨MulOpposite.op b⁻¹, ⟨1, B.one_mem, b, hb, hb0, by
    rw [MulOpposite.unop_op, one_mul]⟩⟩ : selfFractions B hOre) haV

include hBA hOre hMA hspan hconj hM₀A hM₀ in
/-- The inverse of a right fraction `a * b⁻¹`, with `a` in `A` and `b` in `B`, is again such a
fraction, when `A` is generated as a right module over `B` by finitely many of its elements. -/
theorem IsRightFraction.inv (hfin : M₀.Finite) {x : D} (hx : IsRightFraction A B x) :
    IsRightFraction A B x⁻¹ := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, inv_zero]
    exact isRightFraction_of_mem A.zero_mem
  have key : IsRightFraction A B a⁻¹ := by
    let f : Submodule.span (selfFractions B hOre) M₀ →ₗ[selfFractions B hOre]
        Submodule.span (selfFractions B hOre) M₀ :=
      { toFun := fun y => ⟨a * y.1, mem_span_of_isRightFraction hOre hspan hM₀
          ((isRightFraction_of_mem ha).mul hBA hOre hMA hspan hconj
            (isRightFraction_of_mem_span hBA hOre hM₀A y.2))⟩
        map_add' := fun y z => Subtype.ext (mul_add a y.1 z.1)
        map_smul' := fun k y => Subtype.ext (mul_assoc a y.1 (k : Dᵐᵒᵖ).unop).symm }
    have hinj : Function.Injective f := by
      intro y z hyz
      have h : a * y.1 = a * z.1 := congrArg Subtype.val hyz
      exact Subtype.ext (mul_left_cancel₀ ha0 h)
    have : FiniteDimensional (selfFractions B hOre)
        (Submodule.span (selfFractions B hOre) M₀) :=
      FiniteDimensional.span_of_finite _ hfin
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj
      ⟨1, mem_span_of_isRightFraction hOre hspan hM₀ (isRightFraction_of_mem A.one_mem)⟩
    have hy1 : a * y.1 = 1 := congrArg Subtype.val hy
    have hy2 : y.1 = a⁻¹ := eq_inv_of_mul_eq_one_right hy1
    rw [← hy2]
    exact isRightFraction_of_mem_span hBA hOre hM₀A y.2
  rw [mul_inv_rev, inv_inv]
  exact (isRightFraction_of_mem (hBA hb)).mul hBA hOre hMA hspan hconj key

end Inverse

end RightFractions

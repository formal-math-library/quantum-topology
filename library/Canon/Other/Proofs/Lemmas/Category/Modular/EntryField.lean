import Canon.Other.Proofs.Lemmas.Category.Modular.GaussOrder
import Canon.Other.Proofs.Lemmas.Category.Modular.QdimCyclotomic

/-!
# The field of the modular matrices

In a modular category whose twists have `N`-th power `1`, the dimensions, the entries of the two
modular matrices and the Gauss sums lie in every subfield containing the `N`-th roots of unity.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]
  (hS : IsUnit (sMatrix k C)) (K : Subfield k) {N : ℕ} (hN : 0 < N)
  (hθ : ∀ s : SimpleClass C, twistScalar k s.rep ^ N = 1) (hK : ∀ μ : k, μ ^ N = 1 → μ ∈ K)

include hS hN hθ hK in
/-- The entries of the S-matrix lie in the field of `N`-th roots of unity. -/
theorem sMatrix_mem_of_pow_eq_one (X Y : SimpleClass C) : sMatrix k C X Y ∈ K := by
  have hθ' := fun s : SimpleClass C => hK _ (hθ s)
  refine (?_ : hopfLinkScalar k X.rep Y.rep ∈ K)
  have h := twist_mul_twist_mul_hopfLinkScalar (k := k) X.rep Y.rep
  rw [(eq_div_iff (mul_ne_zero (twistScalar_ne_zero X.rep) (twistScalar_ne_zero Y.rep))).2
    ((mul_comm _ _).trans h)]
  exact div_mem (sum_mem fun W _ => mul_mem (natCast_mem K _)
    (mul_mem (hθ' W) (qdim_mem_of_twistScalar_pow_eq_one hS K hN hθ hK W.rep)))
    (mul_mem (hθ' X) (hθ' Y))

include hS hN hθ hK in
/-- The entries of the S-matrix with one index dualised lie in the field of `N`-th roots of
unity. -/
theorem sMatrixDual_mem_of_pow_eq_one (X Y : SimpleClass C) : sMatrixDual k C X Y ∈ K := by
  rw [sMatrixDual_eq_submatrix]
  exact sMatrix_mem_of_pow_eq_one hS K hN hθ hK _ Y

include hS hN hθ hK in
/-- The Gauss sum lies in the field of `N`-th roots of unity. -/
theorem gaussSum_mem_of_pow_eq_one : gaussSum k C ∈ K :=
  sum_mem fun s _ => mul_mem (hK _ (hθ s))
    (pow_mem (qdim_mem_of_twistScalar_pow_eq_one hS K hN hθ hK s.rep) 2)

include hS hN hθ hK in
/-- The Gauss sum of the inverse twists lies in the field of `N`-th roots of unity. -/
theorem gaussSumInv_mem_of_pow_eq_one : gaussSumInv k C ∈ K :=
  sum_mem fun s _ => mul_mem (inv_mem (hK _ (hθ s)))
    (pow_mem (qdim_mem_of_twistScalar_pow_eq_one hS K hN hθ hK s.rep) 2)

end Canon

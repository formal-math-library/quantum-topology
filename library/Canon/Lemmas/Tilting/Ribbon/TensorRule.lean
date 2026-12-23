/-
The tensor product rule on global families.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Crystal.Loop.TensorFamily

/-!
# The tensor product rule on global families

For global families `g` of `V(n)` and `g'` of `V(m)` (`Tilting.IsGlobalFamily`), Kashiwara's
operator `f̃_i` of `V(n) ⊗ V(m)` sends each tensor `g b ⊗ g' b'` to a tensor `g b₁ ⊗ g' b₁'` of
two members or to zero, modulo `q (L(n) ⊗ L(m))`:
`Tilting.tensorKashiwaraF_tmul_globalFamily`.  This is the clause on Kashiwara's operators of a
global datum on the tensor product.
-/

namespace Tilting

open QuantumGroup IntegrableModule.RootForm

open scoped TensorProduct Pointwise

variable {I : Type*} {C : CartanDatum I} {n m : I → ℕ}

/-- The tensor product rule on global families: `f̃_i (g b ⊗ g' b')` is congruent modulo
`q (L(n) ⊗ L(m))` to some `g b₁ ⊗ g' b₁'` or to `0`. -/
theorem tensorKashiwaraF_tmul_globalFamily {β β' : Type} [Fintype β] [Fintype β']
    {g : β → IntegrableModule.RootForm C n} {g' : β' → IntegrableModule.RootForm C m}
    (hg : IsGlobalFamily C n g) (hg' : IsGlobalFamily C m g') (i : I) (p : β × β') :
    (∃ p' : β × β', tensorKashiwaraF C n m i (g p.1 ⊗ₜ g' p.2) - g p'.1 ⊗ₜ g' p'.2 ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) ∨
      tensorKashiwaraF C n m i (g p.1 ⊗ₜ g' p.2) ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  tensorKashiwaraF_tmul_family_sub_mem_or hg.linearIndependent hg.span_eq_crystalLattice
    hg.exists_mem_weightSpace hg.exists_monomial hg'.linearIndependent
    hg'.span_eq_crystalLattice hg'.exists_mem_weightSpace hg'.exists_monomial i p

end Tilting

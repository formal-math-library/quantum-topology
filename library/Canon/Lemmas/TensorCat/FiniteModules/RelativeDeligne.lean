/-
The tensor product of modules over two algebras is a relative Deligne tensor product over
vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced
import Canon.Lemmas.TensorCat.FiniteModules.Universal
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.RelativeDeligne

/-!
# The relative Deligne tensor product over vector spaces

For finite-dimensional algebras `A` and `B` over a field `k`, the tensor product of modules,
with its balancing over finite-dimensional vector spaces (`tensorBalanced k A B`), exhibits
`FGModuleCat (A ⊗[k] B)` as the relative Deligne tensor product of `FGModuleCat A` and
`FGModuleCat B` over `FGModuleCat k`: `isRelativeDeligneProduct_tensorBalanced`.

The functor is already universal among right exact bilinear functors
(`Canon.Lemmas.TensorCat.FiniteModules.Universal`), and over vector spaces a balancing adds
nothing to such a functor (`balancing_comm_of_natTrans`). So the relative product over
vector spaces is the Deligne tensor product.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe w

namespace TensorCat.FiniteModules

section RelativeDeligne

variable (k : Type w) [Field k] (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] vectRightAction vectLeftAction

/-- For finite-dimensional algebras `A` and `B` over a field `k`, the tensor product functor
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗ B)`, balanced over finite-dimensional
vector spaces, exhibits the finitely generated modules over `A ⊗ B` as the relative Deligne
tensor product over vector spaces of those over `A` and those over `B`. -/
theorem isRelativeDeligneProduct_tensorBalanced :
    IsRelativeDeligneProduct k (tensorBalanced k A B) := by
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  refine ⟨⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' h
    obtain ⟨hadd, -, hcolim⟩ := G.property
    apply ObjectProperty.hom_ext
    exact natTrans_ext_of_whiskerLeft (tensorRingIso k A B)
      (congrArg (fun t => t.natTrans) h)
  · intro G G' η
    obtain ⟨θ, hθ⟩ := exists_natTrans_of_whiskerLeft k (tensorRingIso k A B)
      (AlgHom.id k (A ⊗[k] B)) Function.surjective_id
      (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
      (tensorFunctor_obj_map_mulRight_comp_iso k A B) G.property G'.property.1 η.natTrans
    exact ⟨ObjectProperty.homMk θ, BalancedFunctor.Hom.ext hθ⟩
  · intro F
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_functor_of_bilinear k (tensorRingIso k A B) AlgEquiv.refl
      (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
      (tensorFunctor_obj_map_mulRight_comp_iso k A B) F.isRightExactBilinear
    exact ⟨⟨G, hG⟩, ⟨BalancedFunctor.isoMk e fun m c n =>
      balancing_comm_of_natTrans (isRightExactBilinear_vectRightAction k A)
        (((tensorBalanced k A B).postcompFunctor L).obj ⟨G, hG⟩) F e.hom m c n⟩⟩

end RelativeDeligne

end TensorCat.FiniteModules

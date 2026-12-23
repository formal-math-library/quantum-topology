/-
The finitely generated modules over a finite-dimensional algebra as a bimodule category over
finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectActionBasic
import Canon.TensorCat.Bimodule

/-!
# The bimodule category of modules over an algebra, over vector spaces

Let `A` be a finite-dimensional algebra over a field `k`. The monoidal category
`FGModuleCat k` of finite-dimensional vector spaces acts on `FGModuleCat A` from the right
and from the left by `(M, V) ↦ M ⊗[k] V` (`vectRightAction`, `vectLeftAction`, in
`Canon.Lemmas.TensorCat.FiniteModules.VectActionBasic`).

* `vectBimoduleCategory k A`: the two actions commute, by the isomorphism
  `(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V`, and make `FGModuleCat A` a bimodule category.

The structure is a definition, to be used as a local instance.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe w

namespace TensorCat.FiniteModules

section Bimodule

open ModuleCat

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance] vectRightAction vectLeftAction

/-- With the two actions of finite-dimensional vector spaces, the finitely generated modules
over a finite-dimensional algebra form a bimodule category: the middle associator
`(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V` exchanges the two vector spaces. -/
@[reducible]
noncomputable def vectBimoduleCategory :
    BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A) where
  middleAssocIso V M W := actSwapIso k M V W
  middleAssocIso_hom_naturality _ _ _ := actObj_hom_ext₂ k fun _ _ _ => rfl
  pentagon_left _ _ _ _ := actObj_hom_ext₂_tensor k fun _ _ _ _ => rfl
  pentagon_right _ _ _ _ := actObj_hom_ext_tensor₂ k fun _ _ _ _ => rfl
  triangle_left _ _ := actObj_hom_ext₂ k fun x c w => TensorProduct.smul_tmul' c x w
  triangle_right _ _ := actObj_hom_ext₂ k fun x v c => (TensorProduct.smul_tmul' c x v).symm

end Bimodule

end TensorCat.FiniteModules

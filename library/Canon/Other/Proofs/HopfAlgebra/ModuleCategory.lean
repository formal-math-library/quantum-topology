import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Rigid
import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal

/-!
# Finite-dimensional modules over a Hopf algebra

`FinDimModule k H` is the category of modules over a bialgebra `H` which are finite dimensional over
the field `k`, monoidal through the comultiplication and the counit. For a Hopf algebra every object
has a right dual, on which `H` acts through the antipode, and a pivotal element gives a pivotal
structure.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

noncomputable section

universe u v

namespace FinDimModule

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

open HopfAlgebra

open FGModuleCatPivotal in
/-- The isomorphism with the double dual given by a pivotal element `g`: `x ↦ (φ ↦ φ (g • x))`. -/
def pivotalMap {g : H} (hg : IsPivotalElement k g) (X : FinDimModule k H) : X ≅ (Xᘁ)ᘁ :=
  isoMk
    ((LinearEquiv.ofBijective (X.action g)
        ((Module.End.isUnit_iff _).1 (hg.isGroupLikeElem.isUnit.map X.action))).toFGModuleCatIso ≪≫
      biduality k X.toFGModuleCat)
    fun h => LinearMap.ext fun x => LinearMap.ext fun φ => by
      show DFunLike.coe (F := Module.Dual k X) φ (X.action g (X.action h x)) =
        DFunLike.coe (F := Module.Dual k X) φ (X.action (antipode k (antipode k h)) (X.action g x))
      rw [← Module.End.mul_apply, ← map_mul, hg.mul_eq, map_mul, Module.End.mul_apply]

open FGModuleCatPivotal in
/-- The pivotal structure of finite-dimensional modules given by a pivotal element `g`: act by
`g` and identify the space with its double dual.


-/
@[implicit_reducible]
def pivotalCategory {g : H} (hg : IsPivotalElement k g) :
    PivotalCategory (FinDimModule k H) where
  pivotalIso := pivotalMap hg
  pivotalIso_naturality {X Y} f := hom_ext <| by
    show f.hom ≫ FGModuleCat.ofHom (Y.action g) ≫ (biduality k Y.toFGModuleCat).hom =
      (FGModuleCat.ofHom (X.action g) ≫ (biduality k X.toFGModuleCat).hom) ≫ (f.homᘁ)ᘁ
    rw [Category.assoc, ← biduality_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    exact FGModuleCat.hom_ext (f.comm g).symm
  pivotalIso_tensor X Y := hom_ext <| by
    show (FGModuleCat.ofHom (tensorAction X Y g) ≫
        (biduality k (X.toFGModuleCat ⊗ Y.toFGModuleCat)).hom) ≫
          (doubleDualTensorIso X.toFGModuleCat Y.toFGModuleCat).hom =
      (FGModuleCat.ofHom (X.action g) ≫ (biduality k X.toFGModuleCat).hom) ⊗ₘ
        (FGModuleCat.ofHom (Y.action g) ≫ (biduality k Y.toFGModuleCat).hom)
    rw [Category.assoc, biduality_tensor, ← tensorHom_comp_tensorHom]
    congr 1
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    show tensorAction X Y g (x ⊗ₜ y) = X.action g x ⊗ₜ Y.action g y
    simp [tensorAction, hg.isGroupLikeElem.comul_eq_tmul_self, Module.endTensorEndAlgHom_apply]

end FinDimModule

end

end Canon

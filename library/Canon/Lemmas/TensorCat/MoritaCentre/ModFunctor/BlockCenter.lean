/-
The restriction of precomposition to a block at central objects.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Endo
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Restriction

/-!
# Central objects on a block

* `TensorCat.MoritaCentre.restrictCenterIso`: on a block of functors over the centre, the value
  at a central object `Y` of the restricted functor to the dual category is the action of `P Y`.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DrinfeldCenter
open ModuleEnd (fixedBy restrictFixed)
open ModFunctor (precomp dualFunctor toCenter)

namespace MoritaCentre

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- On a block, the value at a central object `Y` of the restricted functor to the dual category
is the action of the central object `P Y`. -/
def restrictCenterIso {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Braided]
    [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k P ⥤ ModFunctor k P)]
    [∀ X : C, PreservesFiniteColimits (actionLeft (ModFunctor k P) X)]
    (z : 𝟙_ (ModuleEnd k C (ModFunctor k P)) ⟶ 𝟙_ _)
    [IsLocallyFinite k (fixedBy z).FullSubcategory] [IsSemisimple (fixedBy z).FullSubcategory]
    [∀ X : C, PreservesFiniteColimits (actionLeft (fixedBy z).FullSubcategory X)]
    (hF : ∀ d G, fixedBy z G → fixedBy z (((dualFunctor k P).obj d).unmop.toFunctor.obj G))
    (Y : DrinfeldCenter D) :
    centerObj k (fixedBy z).FullSubcategory (toCenter (P.obj Y)) ≅
      ((restrictFixed z (dualFunctor k P) hF).obj ((forget D).obj Y)).unmop :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun n => (fixedBy z).isoMk
      (ModFunctor.precompCenterApp Y n.obj)) fun {_ _} f => (fixedBy z).hom_ext
        ((ModuleEnd.natTrans (ModFunctor.dualFunctorCenterIso Y).hom).naturality f.hom))
    fun c n => (fixedBy z).hom_ext
      (ModuleEnd.δₗ_natTrans (ModFunctor.dualFunctorCenterIso Y).hom c n.obj)

end MoritaCentre

end TensorCat

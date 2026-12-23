import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.StatementNotions.WebsterWilliamson.FrobeniusSheaf

/-!
# The maps of the letters and the recollement

The complex of a list of closed subsets with signs is built from the derived maps of the sections
supported in a subset and of the restriction to it.  These are the two maps of the recollement.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace WebsterWilliamson

section DerivedMap

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives A] {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]

theorem derivedMap_comp (σ : F ⟶ G) (τ : G ⟶ H) :
    derivedMap (σ ≫ τ) = derivedMap σ ≫ derivedMap τ := by
  have h : homotopyMap (σ ≫ τ) = homotopyMap σ ≫ homotopyMap τ :=
    NatTrans.ext (funext fun K => ObjectProperty.hom_ext _ (congr_app
      (NatTrans.mapHomotopyCategory_comp _ σ τ) K.obj))
  refine Eq.trans ?_ (Functor.rightDerivedNatTrans_comp ..).symm
  rw [← Functor.whiskerRight_comp, ← h]
  rfl

theorem derivedMap_id : derivedMap (𝟙 F) = 𝟙 _ := by
  have h : homotopyMap (𝟙 F) = 𝟙 _ :=
    NatTrans.ext (funext fun K => ObjectProperty.hom_ext _ (congr_app
      (NatTrans.mapHomotopyCategory_id _ F) K.obj))
  refine Eq.trans ?_ (Functor.rightDerivedNatTrans_id _ F.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso A))
  rw [← Functor.whiskerRight_id', ← h]
  rfl

/-- Isomorphic functors have isomorphic derived functors. -/
def derivedMapIso (e : F ≅ G) : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := derivedMap e.hom
  inv := derivedMap e.inv
  hom_inv_id := by rw [← derivedMap_comp, e.hom_inv_id, derivedMap_id]
  inv_hom_id := by rw [← derivedMap_comp, e.inv_hom_id, derivedMap_id]

end DerivedMap

end WebsterWilliamson

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{0}} (Z : Closeds X)

theorem closedSectionsι_comp_restriction :
    closedSectionsι ℂ Z ≫ restriction (Z : Set X)ᶜ = 0 :=
  NatTrans.ext (funext fun _ => kernel.condition _)

/-- The kernel of the restriction to the complement maps to the sections supported in the closed
subset. -/
def kernelApp (F : X.Sheaf (ModuleCat.{0} ℂ)) :
    (kernel (restriction (Z : Set X)ᶜ)).obj F ⟶ (closedSections ℂ Z).obj F :=
  kernel.lift _ ((kernel.ι (restriction (Z : Set X)ᶜ)).app F)
    (congr_app (kernel.condition (restriction (Z : Set X)ᶜ)) F)

theorem kernelApp_ι (F : X.Sheaf (ModuleCat.{0} ℂ)) :
    kernelApp Z F ≫ (closedSectionsι ℂ Z).app F = (kernel.ι (restriction (Z : Set X)ᶜ)).app F :=
  kernel.lift_ι _ _ _

/-- The map from the kernel of the restriction to the complement of a closed subset to the functor
of sections supported in the subset. -/
def closedSectionsOfKernel : kernel (restriction (Z : Set X)ᶜ) ⟶ closedSections ℂ Z where
  app := kernelApp Z
  naturality F G f := by
    rw [← cancel_mono ((closedSectionsι ℂ Z).app G), Category.assoc, Category.assoc, kernelApp_ι,
      NatTrans.naturality, NatTrans.naturality, ← Category.assoc, kernelApp_ι]

theorem closedSectionsOfKernel_ι :
    closedSectionsOfKernel Z ≫ closedSectionsι ℂ Z = kernel.ι (restriction (Z : Set X)ᶜ) :=
  NatTrans.ext (funext fun F => kernelApp_ι Z F)

instance : Mono (closedSectionsι ℂ Z) := NatTrans.mono_of_mono_app _

/-- The kernel of the restriction to the complement of a closed subset is the functor of sections
supported in the subset. -/
def kernelRestrictionIso : kernel (restriction (Z : Set X)ᶜ) ≅ closedSections ℂ Z where
  hom := closedSectionsOfKernel Z
  inv := kernel.lift _ (closedSectionsι ℂ Z) (closedSectionsι_comp_restriction Z)
  hom_inv_id := by
    rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, closedSectionsOfKernel_ι,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (closedSectionsι ℂ Z), Category.assoc, closedSectionsOfKernel_ι,
      kernel.lift_ι, Category.id_comp]

/-- The derived map of the sections supported in a closed subset is the map of the recollement. -/
theorem derivedMap_kernelι :
    derivedMap (kernel.ι (restriction (Z : Set X)ᶜ)) ≫ (rightDerivedIdIso _).hom =
      (derivedMapIso (kernelRestrictionIso Z)).hom ≫ supportPlusMap ℂ Z := by
  rw [← derivedMap_closedSectionsι, ← Category.assoc, ← closedSectionsOfKernel_ι, derivedMap_comp]
  rfl

end StatementNotions.WebsterWilliamson

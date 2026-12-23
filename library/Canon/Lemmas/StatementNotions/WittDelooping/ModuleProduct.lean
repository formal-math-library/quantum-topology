import Canon.Lemmas.HigherFusion.FusionTwo.SuperspaceHomotopy
import Canon.Lemmas.StatementNotions.Supercohomology.Translations
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleFunctors

/-!
# The strict product agrees with the weak one

## Main results

* `StatementNotions.WeakProduct.homotopic_toModuleTwo`: the strict product of two objects of a
  category with a weak product is commutative up to homotopies of superspaces.
-/

universe u

open CategoryTheory HigherCat HigherFusion

open scoped CategoryTheory.Prod

namespace StatementNotions.WeakProduct

variable {C : Type u} [SmallCategory C] {θ : IdInvolution C} (P : WeakProduct θ)

/-- The product with one object after the product with another is the product with their product. -/
def toModuleProduct : P.toModule.prod P.toModule ⋙ P.mulFunctor ⟶ P.product ⋙ P.toModule where
  app X :=
    { nat := { app := fun T => P.assoc T X.1 X.2
               naturality := fun S T f => by
                refine (P.assoc_naturality f (𝟙 X.1) (𝟙 X.2)).trans ?_
                exact congrArg (fun g => P.assoc S X.1 X.2 ≫ P.product.map (f ×ₘ g))
                  (P.product.map_id X) }
      app_pass := fun S T => (P.pentagon S T X.1 X.2).trans (Category.assoc _ _ _).symm }
  naturality X Y f := by
    ext T
    refine Eq.trans (congrArg (· ≫ P.assoc T Y.1 Y.2) ?_) (P.assoc_naturality (𝟙 T) f.1 f.2)
    refine (P.product_map_comp _ _ _ _).symm.trans (congrArg P.product.map ?_)
    exact Prod.ext (Category.id_comp _) (Category.comp_id f.2)

/-- The product of two objects, in the category with a strict product. -/
def toModuleTwo : C × C ⥤ P.ModuleFunctor :=
  P.toModule.prod P.toModule ⋙ P.mulFunctor

theorem toModuleTwo_map_app (X : C × C) :
    P.toModuleTwo.map ((θ.prod θ).app X) = P.involution.app (P.toModuleTwo.obj X) :=
  (congrArg P.mulFunctor.map
    (Prod.ext (P.toModule_map_app X.1) (P.toModule_map_app X.2))).trans
      (P.mulFunctor_map_involution _ _)

/-- **The strict product of two objects is commutative** up to a homotopy of superspaces. -/
theorem homotopic_toModuleTwo {W : Superspace.{u}} [SSet.KanComplex W.X]
    (w : P.involution.superspace ⟶ W) :
    Superspace.Homotopic (IdInvolution.superspaceMap P.toModuleTwo P.toModuleTwo_map_app ≫ w)
      (IdInvolution.superspaceMap (CategoryTheory.Prod.swap C C ⋙ P.toModuleTwo)
        (fun X => P.toModuleTwo_map_app X.swap) ≫ w) := by
  let e : P.product ⟶ CategoryTheory.Prod.swap C C ⋙ P.product :=
    { app := fun X => P.exchange X.1 X.2
      naturality := fun _ _ f => P.exchange_naturality f.1 f.2 }
  have h (X : C × C) : (P.product ⋙ P.toModule).map ((θ.prod θ).app X) =
      P.involution.app ((P.product ⋙ P.toModule).obj X) :=
    (congrArg P.toModule.map (P.product_map_app X.1 X.2)).trans (P.toModule_map_app _)
  have h₁ := IdInvolution.homotopic_superspaceMap P.toModuleProduct P.toModuleTwo_map_app h w
  have h₂ := IdInvolution.homotopic_superspaceMap (Functor.whiskerRight e P.toModule) h
    (fun X => h X.swap) w
  have h₃ := IdInvolution.homotopic_superspaceMap (θ := θ.prod θ) (η := P.involution)
    (Functor.whiskerLeft (CategoryTheory.Prod.swap C C) P.toModuleProduct)
    (fun X => P.toModuleTwo_map_app X.swap) (fun X => h X.swap) w
  exact h₁.trans (h₂.trans h₃.symm)

end StatementNotions.WeakProduct

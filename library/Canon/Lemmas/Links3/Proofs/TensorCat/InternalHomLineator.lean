import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.Lemmas.TensorCat.Dual.HomPairingDualOp
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The lineator of the internal Hom functor

Internal Homs out of an object `q` of a module category, chosen one by one, agree with the values
of the right adjoint `Hom(q, -)` of the action on `q`. The comparison carries the isomorphisms
`X ⊗ Hom(q, m) ≅ Hom(q, X ⊙ₗ m)` of `TensorCat.Ostrik.ihomLeftLineatorIso` to the lineators of
the module functor `Hom(q, -)`.

## Main results

* `Published3.Links.InternalHomLineator.comparison`: the comparison, which respects evaluations.
* `Published3.Links.InternalHomLineator.ihomLeftLineatorIso_hom`: it carries lineators to
  lineators.
-/

universe v u

namespace Published3.Links.InternalHomLineator

open CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear TensorCat.Ostrik

variable {A M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} M]
  [MonoidalLeftAction A M] [HasInternalHom A M] {q : M}
  (ih : ∀ m : M, TensorCat.InternalHom A q m)

/-- A chosen internal Hom from `q` to `m` is the value at `m` of the right adjoint of the action
on `q`. -/
noncomputable def comparison (m : M) : (ih m).obj ≅ (internalHomFunctor A q).obj m :=
  ((ihomAdjunction ih).rightAdjointUniq (internalHomAdjunction A q)).app m

/-- The comparison of internal Homs respects the evaluation. -/
theorem comparison_ev (m : M) :
    (comparison ih m).hom ⊵ₗ q ≫ internalHomEv A q m = (ih m).ev :=
  (ihomAdjunction ih).rightAdjointUniq_hom_app_counit (internalHomAdjunction A q) m

/-- **The lineator of the internal Hom functor**: the comparison of internal Homs carries the
isomorphisms `X ⊗ Hom(q, m) ≅ Hom(q, X ⊙ₗ m)` of the one to those of the other. -/
theorem ihomLeftLineatorIso_hom [RightRigidCategory A] (X : A) (m : M) :
    (ihomLeftLineatorIso ih X m).hom ≫ (comparison ih (X ⊙ₗ m)).hom =
      X ◁ (comparison ih m).hom ≫ (internalHomFunctorLeftLinear A q).μₗ X m := by
  have hμ : μₗ (internalHomFunctor A q) X m ⊵ₗ q ≫ internalHomEv A q (X ⊙ₗ m) =
      (αₗ X ((internalHomFunctor A q).obj m) q).hom ≫ X ⊴ₗ internalHomEv A q m :=
    ((internalHomAdjunction A q).homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  refine ((internalHomAdjunction A q).homEquiv _ (X ⊙ₗ m)).symm.injective
    (((internalHomAdjunction A q).homEquiv_counit _ _ _).trans
      (Eq.trans ?_ ((internalHomAdjunction A q).homEquiv_counit _ _ _).symm))
  change (tau ih X m ≫ (comparison ih (X ⊙ₗ m)).hom) ⊵ₗ q ≫ internalHomEv A q (X ⊙ₗ m) =
    (X ◁ (comparison ih m).hom ≫ μₗ (internalHomFunctor A q) X m) ⊵ₗ q ≫
      internalHomEv A q (X ⊙ₗ m)
  rw [comp_actionHomLeft, Category.assoc, comparison_ev, tau_ev]
  refine Eq.trans ?_ (((congrArg (· ≫ _) (comp_actionHomLeft _ _ _)).trans
    (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) hμ)).symm
  rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp, comparison_ev]

end Published3.Links.InternalHomLineator

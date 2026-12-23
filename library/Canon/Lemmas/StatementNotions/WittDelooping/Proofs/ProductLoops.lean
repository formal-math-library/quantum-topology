import Canon.Lemmas.HigherCat.NerveIsofibration
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleProduct
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleTranslations
import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.MonoidLoops

/-!
# A category with a weak product as loops

The nerve of a category with a weak product is weakly equivalent to a simplicial monoid, so to the
loops of the bar construction of this monoid.  The product of objects goes to the composition of
loops.  As the product is commutative up to homotopy, all loops at the constant maps commute.

## Main definitions

* `HigherFusion.IdInvolution.prodFst`, `HigherFusion.IdInvolution.prodSnd`: the two factors.
* `StatementNotions.WeakProduct.toLoops`: the category as loops.

## Main results

* `StatementNotions.WeakProduct.isEquivariantWeakEquivalence_toLoops`: the loops are the category.
* `StatementNotions.WeakProduct.loopClass_mul`: products of objects are products of classes.
* `StatementNotions.WeakProduct.aut_constMap_comm`: the loops commute.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion FurtherProofs
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion.IdInvolution

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (θ : IdInvolution C)
  (η : IdInvolution D)

/-- The first factor of a product. -/
def prodFst : (θ.prod η).superspace ⟶ θ.superspace :=
  superspaceMap (CategoryTheory.Prod.fst C D) fun _ => rfl

/-- The second factor of a product. -/
def prodSnd : (θ.prod η).superspace ⟶ η.superspace :=
  superspaceMap (CategoryTheory.Prod.snd C D) fun _ => rfl

end HigherFusion.IdInvolution

namespace StatementNotions.WeakProduct

variable {C : Type 1} [SmallCategory C] {θ : IdInvolution C} (P : WeakProduct θ)

/-- The product of two objects. -/
def productMap : (θ.prod θ).superspace ⟶ θ.superspace :=
  IdInvolution.superspaceMap P.product fun X => P.product_map_app X.1 X.2

variable {W : Superspace.{1}} [SSet.KanComplex W.X] (γ : barSpace P.monoid ⟶ W)

/-- The category as loops of the bar construction. -/
def toLoops : θ.superspace ⟶ loopSuperspace (barPoint P.monoid ≫ γ) :=
  P.toMonoid ≫ elementLoops γ

/-- The class of a map to the category. -/
def loopClass {V : Superspace.{1}} (f : V ⟶ θ.superspace) :
    Aut (constMap (barPoint P.monoid ≫ γ) V) :=
  autEquiv _ V (SSet.π₀.mk (Superspace.toMapSpace (f ≫ P.toLoops γ)))

/-- **Products of objects are products of classes.** -/
theorem loopClass_mul {V : Superspace.{1}} (p : V ⟶ (θ.prod θ).superspace) :
    P.loopClass γ (p ≫ θ.prodFst θ) * P.loopClass γ (p ≫ θ.prodSnd θ) =
      P.loopClass γ (p ≫ P.productMap) := by
  refine (autEquiv_mulMap γ (p ≫ θ.prodFst θ ≫ P.toMonoid)
    (p ≫ θ.prodSnd θ ≫ P.toMonoid)).symm.trans (congrArg (autEquiv _ V) ?_)
  have h := IdInvolution.homotopic_superspaceMap P.toModuleProduct P.toModuleTwo_map_app
    (fun X => (congrArg P.toModule.map (P.product_map_app X.1 X.2)).trans (P.toModule_map_app _))
    (P.monoidIso.hom ≫ elementLoops γ)
  exact congrArg (SSet.mapπ₀ (Superspace.mapSpacePre p _)) h

theorem loopClass_comm {V : Superspace.{1}} (p : V ⟶ (θ.prod θ).superspace) :
    Commute (P.loopClass γ (p ≫ θ.prodFst θ)) (P.loopClass γ (p ≫ θ.prodSnd θ)) := by
  have h₁ := autEquiv_mulMap γ (p ≫ θ.prodFst θ ≫ P.toMonoid) (p ≫ θ.prodSnd θ ≫ P.toMonoid)
  have h₂ := autEquiv_mulMap γ (p ≫ θ.prodSnd θ ≫ P.toMonoid) (p ≫ θ.prodFst θ ≫ P.toMonoid)
  refine h₁.symm.trans (.trans ?_ h₂)
  refine congrArg (autEquiv _ V) ?_
  exact congrArg (SSet.mapπ₀ (Superspace.mapSpacePre p _))
    (P.homotopic_toModuleTwo (P.monoidIso.hom ≫ elementLoops γ))

variable {γ} (hγ : IsEquivariantWeakEquivalence γ)

include hγ

/-- **The loops are the category.** -/
theorem isEquivariantWeakEquivalence_toLoops : IsEquivariantWeakEquivalence (P.toLoops γ) :=
  IsWeakEquivalence.comp P.isEquivariantWeakEquivalence_toMonoid
    (isEquivariantWeakEquivalence_elementLoops γ P.isWeakEquivalence_monoid_mulRight hγ)

/-- **The loops at the constant maps commute.** -/
theorem aut_constMap_comm {X : Superspace.{1}}
    (a b : Aut (constMap (barPoint P.monoid ≫ γ) X)) : Commute a b := by
  refine commute_aut_constMap (T := (θ.prod θ).superspace) (f := θ.prodFst θ ≫ P.toLoops γ)
    (g := θ.prodSnd θ ≫ P.toLoops γ) _ ?_ (P.loopClass_comm γ (𝟙 _)) a b
  have h := P.isEquivariantWeakEquivalence_toLoops hγ
  exact (isWeakEquivalence_of_isIso (nerveProdIso C C).hom).comp
    ((h.tensor_right _).comp (h.tensor_left _))

end StatementNotions.WeakProduct

import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.StatementNotions.WittDelooping.Bar
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleEquivalence
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleMonoid

/-!
# The simplicial monoid of a weak product is grouplike

## Main definitions

* `StatementNotions.WeakProduct.toMonoid`: the category of a weak product, as a superspace, maps to
  the superspace of its simplicial monoid.

## Main results

* `StatementNotions.WeakProduct.isEquivariantWeakEquivalence_toMonoid`: this is a weak equivalence.
* `StatementNotions.WeakProduct.isWeakEquivalence_monoid_mulRight`: right translations by vertices are
  weak equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion FurtherProofs

namespace StatementNotions.WeakProduct

variable {C : Type u} [SmallCategory C] {θ : IdInvolution C} (P : WeakProduct θ)

/-- The nerve of the functors that products pass through, as the superspace of the monoid. -/
noncomputable def monoidIso :
    P.involution.superspace ≅ (ActionSimplex.toMod _).obj (P.monoid ⋙ forget MonCat) :=
  (ActionSimplex.toPresheafToModIso _).symm.app P.involution.superspace

/-- The products with an object, as a map of superspaces to the simplicial monoid. -/
noncomputable def toMonoid :
    θ.superspace ⟶ (ActionSimplex.toMod _).obj (P.monoid ⋙ forget MonCat) :=
  IdInvolution.superspaceMap P.toModule P.toModule_map_app ≫ P.monoidIso.hom

theorem isEquivariantWeakEquivalence_toMonoid : IsEquivariantWeakEquivalence P.toMonoid :=
  P.isWeakEquivalence_toModule.comp
    (isWeakEquivalence_of_isIso ((Mod.forget _).map P.monoidIso.hom))

/-- Right translations by vertices are weak equivalences. -/
theorem isWeakEquivalence_monoid_mulRight
    (a : ((ActionSimplex.inclusion BZTwo.{u}.X).op ⋙ P.monoid).obj (op ⦋0⦌)) :
    IsWeakEquivalence (mulRight ((ActionSimplex.inclusion BZTwo.{u}.X).op ⋙ P.monoid) a) := by
  let G : P.ModuleFunctor := nerveEquiv (C := P.ModuleFunctor) a
  have hi : IsWeakEquivalence P.monoidIso.hom.hom :=
    isWeakEquivalence_of_isIso ((Mod.forget _).map P.monoidIso.hom)
  refine hi.of_comp_left ?_
  have h : P.monoidIso.hom.hom ≫ mulRight ((ActionSimplex.inclusion BZTwo.{u}.X).op ⋙ P.monoid) a =
      nerveMap (CategoryTheory.Prod.sectL _ G ⋙ P.mulFunctor) ≫ P.monoidIso.hom.hom := by
    ext n F
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    refine congrArg (fun g => P.mulFunctor.map ((F.map f, g) : (F.obj i, G) ⟶ (F.obj j, G))) ?_
    exact (congrArg (_ ≫ ·) (P.involution.pow_one G)).trans ((Category.comp_id _).trans
      ((congrArg a.map (Subsingleton.elim _ _)).trans (a.map_id _)))
  exact h ▸ (P.isWeakEquivalence_mulRight G).comp hi

end StatementNotions.WeakProduct

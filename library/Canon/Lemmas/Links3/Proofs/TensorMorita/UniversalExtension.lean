/-
The extension of balanced functors to a relative Deligne tensor product.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.UniversalExtension

/-!
# Extension of balanced functors

A balanced functor extends to a right exact linear functor on the relative Deligne tensor product.
The proofs choose such an extension and an isomorphism of its restriction with the given functor.
These are the ones of the universal property: every other choice is isomorphic to them, by exactly
one isomorphism that is compatible with the restrictions.

## Main results

* `Published3.Links.existsUnique_iso_lift`
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type (max u v)} [Category.{v} P] [Abelian P] [Linear k P]
  {L : Type (max u v)} [Category.{v} L] [Abelian L] [Linear k L]

/-- The extension `lift F` of a balanced functor `F` to the relative Deligne tensor product, with
its isomorphism `liftIso F`, is unique up to exactly one isomorphism. -/
theorem existsUnique_iso_lift {B : Canon.BalancedFunctor k C M N P}
    (hB : IsRelativeDeligneTensorProduct k (BalancedFunctor.ofOther B))
    (F : Canon.BalancedFunctor k C M N L) (G : (rightExactLinear k P L).FullSubcategory)
    (θ : (BalancedFunctor.ofOther B).postcomp G.obj G.property ≅ BalancedFunctor.ofOther F) :
    ∃! α : G.obj ≅ (((isRelativeTensor_iff B).2 hB).lift F).obj, ∀ m n,
      α.hom.app ((B.toFunctor.obj m).obj n) ≫
        ((((isRelativeTensor_iff B).2 hB).liftIso F).hom.toNatTrans.app m).app n =
      (θ.hom.natTrans.app m).app n := by
  have h := (isRelativeTensor_iff B).2 hB
  have := h.postcomp_isEquivalence L
  let G' := (BalancedFunctor.rightExactLinearEquivalence k P L).functor.obj G
  let θ' : (B.postcomp L).obj G' ≅ F :=
    (BalancedFunctor.otherEquivalence k C M N L).functor.mapIso θ
  let α : G' ≅ h.lift F := (B.postcomp L).preimageIso (θ' ≪≫ (h.liftIso F).symm)
  have hα : (B.postcomp L).map α.hom ≫ (h.liftIso F).hom = θ'.hom := by
    rw [Functor.preimageIso_hom, Functor.map_preimage]
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (h.liftIso F).inv_hom_id).trans (Category.comp_id _))
  have hα' (m n) := congrArg
    (fun t => (Canon.BalancedTransformation.toNatTrans t).app m |>.app n) hα
  refine ⟨(Canon.rightExactLinearFunctors k).ι.mapIso α, hα', fun β hβ => ?_⟩
  refine Iso.ext (h.natTrans_ext G'.property (h.lift F).property fun m n => ?_)
  have hl := congrArg (fun t => (Canon.BalancedTransformation.toNatTrans t).app m |>.app n)
    (h.liftIso F).hom_inv_id
  exact (SplitMono.mk _ hl).mono.right_cancellation _ _ ((hβ m n).trans (hα' m n).symm)

end Published3.Links

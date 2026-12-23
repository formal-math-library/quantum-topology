/-
The morphism of centered bimodule categories that sends an object to its right action agrees with
the one of the proofs.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.Lemmas.Links5.Proofs.ModuleFunctorUnit
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.Lemmas.Category.Monad.MonadicPresentable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Unit
import Canon.Published5.CenteredEndomorphisms

/-!
# Centered bimodule categories of module functors

Let `M` and `N` be centered bimodule categories of the presentable setting, over a cp-rigid central
algebra and with enough compact projectives in `M`.  The centered bimodule category of module
functors `Published5.CenteredBimodule.moduleFunctors` is equivalent to the one of the proofs,
`Canon.CenteredBimodule.moduleFunctors`, which exists as soon as the module functors form a locally
presentable category.  For `N = M` the equivalence carries the morphism
`Published5.CenteredBimodule.toEndomorphisms`, which sends an object to its right action on `M`, to
`Canon.CenteredBimodule.toEndomorphisms`.

## Main definitions

* `Links5.moduleFunctorsToOther`: the equivalence, as a functor of centered bimodule categories.
* `Links5.toEndomorphismsIso`: the two morphisms agree.
-/

open CategoryTheory Limits MonoidalCategory PrTensor BraidedDualizability
open Canon.Bridge.PrTensorCells
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Links5

universe u

section Proofs

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C D : Canon.CentralAlgebra A B} {M N P : Canon.CenteredBimodule C D}

/-- The composite of two functors of centered bimodule categories of the proofs. -/
def compHom (F : Canon.CenteredBimodule.Hom M N) (G : Canon.CenteredBimodule.Hom N P) :
    Canon.CenteredBimodule.Hom M P where
  functor := F.functor.comp G.functor
  preservesColimits :=
    have := F.preservesColimits
    have := G.preservesColimits
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (F.functor.toFunctor ⋙ G.functor.toFunctor))
  centered_left := F.centered_left.comp G.centered_left
  centered_right := F.centered_right.comp G.centered_right

/-- The functor of categories under a functor of centered bimodule categories of the proofs. -/
abbrev homFunctor (F : Canon.CenteredBimodule.Hom M N) : M.carrier ⥤ N.carrier :=
  F.functor.toFunctor

/-- A natural isomorphism that commutes with the isomorphisms for both actions is an isomorphism of
functors of bimodule categories. -/
def homIso {F G : Canon.CenteredBimodule.Hom M N} (e : homFunctor F ≅ homFunctor G)
    (h : TensorCat.IsBimoduleTransformation C.carrier D.carrier e.hom) : F.functor ≅ G.functor :=
  Canon.BimoduleFunctor.isoMk e (fun c m => (μₗ_comm_iff e.hom c m).2 (h.1 c m))
    (fun m d => (μᵣ_comm_iff e.hom m d).2 (h.2 m d))

end Proofs

attribute [local instance] Canon.shrinkHomsLeftAction Canon.shrinkHomsRightAction algLeftMonoidal
  algRightMonoidal leftLinearToShrink rightLinearToShrink

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  (hC : IsCpRigid k C.carrier) (M : CenteredBimod C D)
  (hM : HasEnoughCompactProjectives k M.carrier) (N : CenteredBimod C E)

instance : LocallySmall.{u} (Canon.CocontinuousModuleFunctor k (alg C).carrier (centered M).carrier
    (centered N).carrier) :=
  inferInstanceAs (LocallySmall.{u}
    (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier))

include hC hM in
/-- The module functors of the proofs form a locally presentable category. -/
theorem isLocallyPresentable_shrink : IsLocallyPresentable.{u} (ShrinkHoms
    (Canon.CocontinuousModuleFunctor k (alg C).carrier (centered M).carrier
      (centered N).carrier)) :=
  have := Published5.CocontinuousModuleFunctor.isLocallyPresentable (N := N.toBimodCatB) hC hM
  Canon.isLocallyPresentable_of_equivalence (toShrink M.toBimodCatB N.toBimodCatB).asEquivalence

variable {M N} in
/-- The equivalence of the two categories of module functors commutes with isomorphisms
`F_D (p) ⊙ₗ F ≅ F ⊙ᵣ F_E (p)` that have the same components. -/
theorem centering_comm_toShrink (p : A.carrier × B.bop.carrier)
    (F : Published5.CocontinuousModuleFunctor M.toBimodCatB N.toBimodCatB)
    (i : (D.functor.obj p).1 ⊙ₗ (toShrink M.toBimodCatB N.toBimodCatB).obj F ≅
      (toShrink M.toBimodCatB N.toBimodCatB).obj F ⊙ᵣ (E.functor.obj p).1)
    (hi : ∀ m, shrinkApp i.hom m =
      (Published5.exchangeApp (M.centering p) (N.centering p) F.functor m).hom) :
    Functor.LaxLeftLinear.μₗ (toShrink M.toBimodCatB N.toBimodCatB) (D.functor.obj p).1 F ≫
        (toShrink M.toBimodCatB N.toBimodCatB).map
          (Published5.CenteredBimodule.centering M N p F).hom =
      i.hom ≫ Functor.LaxRightLinear.μᵣ (toShrink M.toBimodCatB N.toBimodCatB) F
        (E.functor.obj p).1 :=
  Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp _ _ m).trans (Eq.trans
      ((congrArg (· ≫ _) (shrinkApp_actionLeftIso_inv _ F m)).trans ((Category.id_comp _).trans
        (((shrinkApp_toShrink_map _ m).trans
          (Published5.CenteredBimodule.natTrans_centering_hom_app M N p F m)).trans
          ((congrArg (_ ≫ ·) (shrinkApp_actionRightIso_inv F _ m)).trans
            ((Category.comp_id _).trans (hi m))).symm)))
      (shrinkApp_comp _ _ m).symm)

/-- **The two centered bimodule categories of module functors are equivalent**, by a functor that
keeps the underlying functors and natural transformations. -/
def moduleFunctorsToOther :
    letI := isLocallyPresentable_shrink hC M hM N
    Canon.CenteredBimodule.Hom (centered (Published5.CenteredBimodule.moduleFunctors hC M hM N))
      ((centered M).moduleFunctors (centered N)) :=
  letI := isLocallyPresentable_shrink hC M hM N
  { functor := bimoduleToShrink M.toBimodCatB N.toBimodCatB
    preservesColimits :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (toShrink M.toBimodCatB N.toBimodCatB))
    centered_left := fun a F => centering_comm_toShrink (a, 𝟙_ B.bop.carrier) F _ fun m =>
      Canon.CocontinuousModuleFunctor.app_shrinkCentring_hom (centered M).centeredLeft
        (centered N).centeredLeft a _ m
    centered_right := fun b F => centering_comm_toShrink (𝟙_ A.carrier, b) F _ fun m =>
      Canon.CocontinuousModuleFunctor.app_shrinkCentring_hom (centered M).centeredRight
        (centered N).centeredRight b _ m }

/-- The functor between the two centered bimodule categories of module functors is an equivalence
of categories. -/
theorem isEquivalence_moduleFunctorsToOther :
    (homFunctor (moduleFunctorsToOther hC M hM N)).IsEquivalence :=
  inferInstanceAs (toShrink M.toBimodCatB N.toBimodCatB).IsEquivalence

/-- **The two morphisms that send an object to its right action agree**: followed by the equivalence
of the categories of module endofunctors, the first one is the second.  The isomorphism is
`Links5.unitIso`, whose components are identities. -/
def toEndomorphismsIso :
    letI := isLocallyPresentable_shrink hC M hM M
    (compHom (centeredHom (Published5.CenteredBimodule.toEndomorphisms hC M hM))
      (moduleFunctorsToOther hC M hM M)).functor ≅ (centered M).toEndomorphisms.functor :=
  letI := isLocallyPresentable_shrink hC M hM M
  homIso (F := compHom (centeredHom (Published5.CenteredBimodule.toEndomorphisms hC M hM))
      (moduleFunctorsToOther hC M hM M)) (G := (centered M).toEndomorphisms)
    (unitIso M.toBimodCatB) (isBimoduleTransformation_unitIso M.toBimodCatB)

end Links5

/-
Bimodule categories with equivalent bimodules of endofunctors are equivalent.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.BimoduleModel
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreRealization
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreTransport
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Opposite
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Uniqueness
import Canon.Lemmas.TensorCat.KongZheng.EndClosed
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The bimodule of endofunctors determines the bimodule category

* `TensorCat.FinTensorCat.Product.exists_realizing_functor`: an identification of a monoidal
  category `X` with the bimodule endofunctors of `M`, compatible with the centres, gives a fully
  faithful realisation of the equivalence of centres on the copy of `M`.
* `TensorCat.FinBimodCat.isEquivalent_of_oppositeEndBimodule`: nonzero semisimple bimodule
  categories over indecomposable multifusion categories with equivalent bimodules of
  endofunctors are equivalent.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction

noncomputable section

universe w v u

namespace TensorCat

attribute [local instance] FinBimodCat.pairAction

namespace FinTensorCat.Product

open DrinfeldCenter (halfBraiding)

variable {k : Type w} [Field k] [IsAlgClosed k] {C D : FinTensorCat.{w, v, v} k}
  [IsSemisimple C.carrier] [IsSemisimple D.carrier]
  {A : FinTensorCat.{w, v, v + 1} k} (P : Product C.ulift D.ulift.mop A)
  {M : FinBimodCat k C D} [IsSemisimple M.carrier] [MonoidalLeftAction A.carrier M.ulift.carrier]
  [ActionLinear k A.carrier M.ulift.carrier]
  [∀ X : A.carrier, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.ulift.carrier X)]
  (l : LeftLinearOver P.functor (𝟭 M.ulift.carrier))

omit [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier] [IsSemisimple M.carrier]
  [∀ X : A.carrier, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.ulift.carrier X)] in
/-- The passage to bimodule endofunctors is additive. -/
instance additive_liftedEnd : (P.liftedEnd l).Additive :=
  ⟨BimoduleFunctor.hom_ext (by ext m; rfl)⟩

omit [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier] [IsSemisimple M.carrier]
  [∀ X : A.carrier, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.ulift.carrier X)] in
/-- The passage to bimodule endofunctors is linear. -/
instance linear_liftedEnd : (P.liftedEnd l).Linear k :=
  ⟨fun _ _ => BimoduleFunctor.hom_ext (by ext m; rfl)⟩

include l in
/-- **From an identification with the bimodule endofunctors to a realisation.** -/
theorem exists_realizing_functor
    {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
    [MonoidalPreadditive X] [MonoidalLinear k X]
    {φ : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter X} [φ.Monoidal]
    (hφ : IsDeligneProduct k φ)
    {Ψ : DrinfeldCenter X ⥤ DrinfeldCenter A.carrier} [Ψ.Braided] [Ψ.Additive]
    (e : φ ⋙ Ψ ≅ P.centreFunctor) [NatTrans.IsMonoidal e.hom]
    (Θ : X ⥤ M.oppositeEndCat) [Θ.Monoidal] [Θ.Additive] [Θ.IsEquivalence]
    (τ : φ ⋙ DrinfeldCenter.forget X ⋙ Θ ≅
      M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)
    [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ x (d : X), τ.hom.app x ▷ Θ.obj d ≫
        (halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj d)).hom =
      μ Θ ((DrinfeldCenter.forget X).obj (φ.obj x)) d ≫
        Θ.map (halfBraiding (φ.obj x) d).hom ≫
          δ Θ d ((DrinfeldCenter.forget X).obj (φ.obj x)) ≫ Θ.obj d ◁ τ.hom.app x) :
    ∃ (F : X ⥤ (ModuleEnd k A.carrier M.ulift.carrier)ᴹᵒᵖ) (_ : F.Monoidal),
      F.Additive ∧ F.IsEquivalence ∧ Nonempty (KongZheng.Realization k Ψ F) := by
  have := P.isEquivalence_liftedEnd l
  let eE := (P.liftedEnd l).asEquivalence
  let _ : eE.functor.Monoidal := P.liftedEndMonoidal l
  let _ := eE.inverseMonoidal
  have := isMonoidal_inverseMonoidal eE
  have : eE.functor.Additive := P.additive_liftedEnd l
  have : eE.inverse.Additive := eE.inverse_additive
  have : (oppositeUliftEnd M).Additive := (inferInstance : M.uliftEnd.Additive)
  let Θ' : X ⥤ EndMonoidal M.ulift := Θ ⋙ oppositeUliftEnd M
  let _ : Θ'.Monoidal := inferInstanceAs (Θ ⋙ oppositeUliftEnd M).Monoidal
  let F : X ⥤ (ModuleEnd k A.carrier M.ulift.carrier)ᴹᵒᵖ := Θ' ⋙ eE.inverse
  let hFm : F.Monoidal := inferInstanceAs (Θ' ⋙ eE.inverse).Monoidal
  have : Θ'.Additive := inferInstanceAs (Θ ⋙ oppositeUliftEnd M).Additive
  have : Θ'.IsEquivalence := inferInstanceAs (Θ ⋙ oppositeUliftEnd M).IsEquivalence
  have hFa : F.Additive := inferInstanceAs (Θ' ⋙ eE.inverse).Additive
  have hFe : F.IsEquivalence := inferInstanceAs (Θ' ⋙ eE.inverse).IsEquivalence
  let ι : F ⋙ P.liftedEnd l ≅ Θ ⋙ oppositeUliftEnd M :=
    Functor.associator Θ' eE.inverse eE.functor ≪≫ Functor.isoWhiskerLeft Θ' eE.counitIso ≪≫
      Functor.rightUnitor Θ'
  have : NatTrans.IsMonoidal ι.hom := (inferInstance :
    NatTrans.IsMonoidal ((Functor.associator Θ' eE.inverse eE.functor).hom ≫
      Functor.whiskerLeft Θ' eE.counit ≫ (Functor.rightUnitor Θ').hom))
  exact ⟨F, hFm, hFa, hFe, P.exists_realization l e F Θ ι hφ τ hτ⟩

end FinTensorCat.Product

namespace FinBimodCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}

/-- **The bimodule of endofunctors determines the bimodule category.** -/
theorem isEquivalent_of_oppositeEndBimodule [IsSemisimple C.carrier] [IsSemisimple D.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) {M N : FinBimodCat k C D}
    (hM : IsSemisimple M.carrier) (hm : ∃ m : M.carrier, ¬ IsZero m) (hN : IsSemisimple N.carrier)
    (h : M.oppositeEndBimodule.IsEquivalent N.oppositeEndBimodule) : M.IsEquivalent N := by
  have := C.isMultifusion_of_isSemisimple
  have := D.isMultifusion_of_isSemisimple
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have := D.ulift.isSemisimple_mop
  obtain ⟨A, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.ulift D.ulift.mop
  have : IsSemisimple A.carrier := P.isSemisimple
  have := A.isMultifusion_of_isSemisimple
  have hφ : IsDeligneProduct k M.oppositeEndCentreFunctor :=
    M.isDeligneProduct_oppositeEndCentreFunctor hC hD hm
  obtain ⟨Ψ, _, e, hΨe, hΨa, -, he, -⟩ := P.exists_centre_equivalence hC hD
    M.isProdBraided_oppositeEndCentreFunctor hφ
  let _ := P.envelopingModuleAction M.ulift
  let _ := P.envelopingModuleAction N.ulift
  have := P.actionLinear_envelopingAction M.ulift
  have := P.actionLinear_envelopingAction N.ulift
  have : IsSemisimple M.ulift.carrier := M.isSemisimple_ulift
  have : IsSemisimple N.ulift.carrier := N.isSemisimple_ulift
  have hcol : ∀ (Y : FinBimodCat k C D) [MonoidalLeftAction A.carrier Y.ulift.carrier]
      [ActionLinear k A.carrier Y.ulift.carrier] [IsSemisimple Y.ulift.carrier] (a : A.carrier),
      PreservesFiniteColimits (MonoidalLeftAction.actionLeft Y.ulift.carrier a) := fun Y _ _ _ a =>
    have : (MonoidalLeftAction.actionLeft Y.ulift.carrier a).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have := hcol M
  have := hcol N
  -- `M` realises the equivalence through the identity
  let τ : M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ⋙
      𝟭 M.oppositeEndCat.carrier ≅
        M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat :=
    Functor.isoWhiskerLeft _ (Functor.rightUnitor _)
  have : NatTrans.IsMonoidal τ.hom := (inferInstance :
    NatTrans.IsMonoidal (Functor.whiskerLeft M.oppositeEndCentreFunctor
      (Functor.rightUnitor (DrinfeldCenter.forget M.oppositeEndCat)).hom))
  obtain ⟨F, _, hFa, hFe, ⟨θ⟩⟩ := P.exists_realizing_functor (P.envelopingLinearOver M.ulift) hφ e
    (𝟭 M.oppositeEndCat.carrier) τ fun x d => by
      simp [τ, Functor.isoWhiskerLeft]
  -- `N` realises it through the equivalence
  obtain ⟨G, hGm, hGt, hGe, τ', hτ', hc⟩ := h
  let Θ : M.oppositeEndCat ⥤ N.oppositeEndCat := G
  let _ : Θ.Monoidal := hGm
  have : Θ.IsEquivalence := hGe
  have : Θ.Additive := hGt.1
  let τΘ : M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ⋙ Θ ≅
      N.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget N.oppositeEndCat := τ'
  have : NatTrans.IsMonoidal τΘ.hom := hτ'
  obtain ⟨F', _, hFa', hFe', ⟨θ'⟩⟩ :=
    P.exists_realizing_functor (P.envelopingLinearOver N.ulift) hφ e Θ τΘ hc
  exact isEquivalent_of_isModuleEquivalent P (P.envelopingLinearOver M.ulift)
    (P.envelopingLinearOver N.ulift) (KongZheng.Realization.isModuleEquivalent k θ θ')

end FinBimodCat

end TensorCat

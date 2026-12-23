import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Kunneth.SmoothCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.BoxHypotheses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.BoxDerivedMate

/-!
# The Künneth formula for external products with a fixed quasi-coherent module

For a smooth morphism `g` and a quasi-coherent module `C` the derived mate of the comparison of
`(g × 1)^* (- ⊠ C)` with `g^* (-) ⊠ C` is invertible at the shifts of quasi-coherent modules,
and so is that of the comparison along `1 × g`.

## Main results

* `LanglandsSatake.isIso_derivedMate_map_id`, `LanglandsSatake.isIso_derivedMate_id_map`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra sectionsScalars SheafOfModules.isGrothendieckAbelian
  smooth_prod preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A comparison of pairings is one of the exchanged pairings. -/
theorem IsPairingPullback.flipPairing {X Y P X' Y' P' : Over (Spec (CommRingCat.of k))}
    {p : P ⟶ X} {q : P ⟶ Y} {p' : P' ⟶ X'} {q' : P' ⟶ Y'}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E : SheafOfModules.{u} (differentialOperatorSheaf P)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {E' : SheafOfModules.{u} (differentialOperatorSheaf P')} {F : P' ⟶ P} {a : X' ⟶ X}
    {b : Y' ⟶ Y} {φ : DModulePairing p q M N E} {φ' : DModulePairing p' q' M' N' E'}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {θ : transferPullback F E ⟶ E'} (h : IsPairingPullback F φ φ' u v θ) :
    IsPairingPullback F (LanglandsSatake.flipPairing φ) (LanglandsSatake.flipPairing φ') v u θ :=
  fun W V U n m hW hW' => by
    rw [flipPairing_app, flipPairing_app, transferUnitOn_restrict]
    exact (h W U V m n _ (hW'.trans (inf_comm _ _).le)).trans (resHom_resHom E' _ _ _).symm

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  (g : X ⟶ Y) [Smooth g.left]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- **Künneth along `g × 1`.** -/
theorem isIso_derivedMate_map_id [Smooth (prod.map g (𝟙 Z)).left]
    (hC : isQuasicoherentDModule Z C)
    (θ : (externalProduct Y Z).flip.obj C ⋙
        (transferBimodule (prod.map g (𝟙 Z))).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct X Z).flip.obj C)
    (hθ : ∀ N, IsPairingPullback (a := g) (b := 𝟙 Z) (prod.map g (𝟙 Z))
      (externalPairing Y Z N C) (externalPairing X Z (transferPullback g N) C)
      (fun _ => transferUnitOn g N le_rfl) (fun _ => AddMonoidHom.id _) (θ.app N))
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K)
    (m : ℤ) :
    IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map g (𝟙 Z))).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj K)⟦m⟧)) :=
  have h := isIso_derivedMate_box (f := g) (p := (prod.fst : X ⨯ Z ⟶ X))
      (q := (prod.snd : X ⨯ Z ⟶ Z))
    (pY := (prod.fst : Y ⨯ Z ⟶ Y)) (qY := (prod.snd : Y ⨯ Z ⟶ Z)) (F := prod.map g (𝟙 Z))
    (C := C) (a := (externalProduct Y Z).flip.obj C) (b := (externalProduct X Z).flip.obj C)
    (isPullback_prod_left X Z) (isPullback_prod_left Y Z)
    (prod.map_fst g (𝟙 Z)) ((prod.map_snd g (𝟙 Z)).trans (Category.comp_id _))
    (fun N => externalPairing Y Z N C) (fun M => externalPairing X Z M C)
    externalProduct_flip_map_externalPairing θ hθ (exists_fibreChart_of_smooth g)
    (fun _ hM => isQuasicoherentDModule_externalProduct X Z hM hC)
    (fun _ hM _ _ hU hV => bijective_pairingTensor_externalPairing hM hC hU hV)
    (fun _ hN => isQuasicoherentDModule_externalProduct Y Z hN hC)
    (fun _ hN _ _ hU hV => bijective_pairingTensor_externalPairing hN hC hU hV) hK m
  isIso_app_congr h rfl rfl HEq.rfl rfl

/-- **Künneth along `1 × g`.** -/
theorem isIso_derivedMate_id_map [Smooth (prod.map (𝟙 Z) g).left]
    (hC : isQuasicoherentDModule Z C)
    (θ : (externalProduct Z Y).obj C ⋙
        (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct Z X).obj C)
    (hθ : ∀ N, IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g)
      (externalPairing Z Y C N) (externalPairing Z X C (transferPullback g N))
      (fun _ => AddMonoidHom.id _) (fun _ => transferUnitOn g N le_rfl) (θ.app N))
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K)
    (m : ℤ) :
    IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj K)⟦m⟧)) :=
  have h := isIso_derivedMate_box (f := g) (p := (prod.snd : Z ⨯ X ⟶ X))
      (q := (prod.fst : Z ⨯ X ⟶ Z))
    (pY := (prod.snd : Z ⨯ Y ⟶ Y)) (qY := (prod.fst : Z ⨯ Y ⟶ Z)) (F := prod.map (𝟙 Z) g)
    (C := C) (a := (externalProduct Z Y).obj C) (b := (externalProduct Z X).obj C)
    (isPullback_prod_left Z X).flip (isPullback_prod_left Z Y).flip
    (prod.map_snd (𝟙 Z) g) ((prod.map_fst (𝟙 Z) g).trans (Category.comp_id _))
    (fun N => LanglandsSatake.flipPairing (externalPairing Z Y C N))
    (fun M => LanglandsSatake.flipPairing (externalPairing Z X C M))
    externalProduct_obj_map_flip_externalPairing θ (fun N => (hθ N).flipPairing)
    (exists_fibreChart_of_smooth g)
    (fun _ hM => isQuasicoherentDModule_externalProduct Z X hC hM)
    (fun _ hM _ _ hU hV => bijective_pairingTensor_flip_externalPairing hM hC hU hV)
    (fun _ hN => isQuasicoherentDModule_externalProduct Z Y hC hN)
    (fun _ hN _ _ hU hV => bijective_pairingTensor_flip_externalPairing hN hC hU hV) hK m
  isIso_app_congr h rfl rfl HEq.rfl rfl

end SatakePackage.LanglandsSatake

end

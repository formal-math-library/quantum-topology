/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Associator
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionUnitSections
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ProductDetection

/-!
# Inverse images of external products

The comparison of the inverse image of `M ⊠ N` along `f × g` with `f^* M ⊠ g^* N` is natural and
respects the units `O ≅ O ⊠ O`.

## Main definitions

* `SatakeTheory.externalPullback`: the comparisons as a natural map.

## Main results

* `SatakeTheory.map_structureProductIso`: the comparison on the units.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake TopologicalSpace Opposite
open ExtExternal (pairing)

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod
  SheafOfModules.isGrothendieckAbelian

variable {k : Type u} [Field k] {X Y X' Y' : Over (Spec (CommRingCat.of k))}

section Carries

variable {f : X' ⟶ X} {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X')} {α : (modulePullback f).obj M ⟶ N}
  {V : X.left.Opens} {V' : X'.left.Opens} {s : DSections M V} {s' : DSections N V'}

/-- A section carried to a restriction is carried to the section. -/
theorem _root_.LanglandsSatake.Carries.of_restrict {W' : X'.left.Opens} {hW' : W' ≤ V'}
    (h : Carries f α s (restrictDSection N hW' s')) : Carries f α s s' :=
  ⟨h.1.trans hW', h.2.trans (restrictDSection_restrictDSection (M := N) hW' h.1 s')⟩

/-- The inverse image of a map carries the images of sections. -/
theorem carries_map (a : M ⟶ M') (m : DSections M V) : Carries f ((modulePullback f).map a) m
    (transferUnitOn f M' le_rfl (a.val.app (op V) m)) := by
  have := Carries.map_comp a (carries_id f M' (a.val.app (op V) m))
  rwa [Category.comp_id] at this

variable (f) in
/-- Evaluation carries `1` to `1`. -/
theorem carries_eval [CharZero k] [Smooth X.hom] :
    Carries f (transferPullbackEvalIso f).hom (oneSection X ⊤) (oneSection X' ⊤) :=
  ⟨le_top, ((transferPullbackEval_transferUnitOn f le_rfl (1 : Γ(X.left, ⊤))).trans
    (map_one (pullbackSections f le_rfl))).trans
      (map_one (X'.left.presheaf.map (homOfLE (le_top : f.left ⁻¹ᵁ ⊤ ≤ ⊤)).op).hom).symm⟩

end Carries

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The functions on a product are the external product of the functions, with `1 = 1 ⊠ 1`. -/
theorem structureProductIso_one :
    structureProductIso.hom.val.app (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ ⊤ ⊓
        (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ ⊤)) (oneSection (X ⨯ Y) _) =
      (externalPairing X Y (structureModule X) (structureModule Y)).app ⊤ ⊤ (oneSection X ⊤)
        (oneSection Y ⊤) := by
  let W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ ⊤ ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ ⊤
  have h₁ : (externalProductStructureIso X Y (structureModule X)).hom.val.app (op W)
      ((externalPairing X Y (structureModule X) (structureModule Y)).app ⊤ ⊤ (oneSection X ⊤)
        (oneSection Y ⊤)) =
      transferUnitOn (prod.fst : X ⨯ Y ⟶ X) (structureModule X) inf_le_left (oneSection X ⊤) := by
    refine (externalProductStructureIso_hom_externalPairing X Y (structureModule X) ⊤ ⊤
      (oneSection X ⊤) (1 : Γ(Y.left, ⊤))).trans ?_
    refine (congrArg (fun c => functionSMul _ c _)
      ((pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right).map_one)).trans ?_
    change operatorSMul _ (mulOn _ _ 1) _ = _
    rw [map_one]
    exact one_smul _ _
  refine (congrArg ((externalProductStructureIso X Y (structureModule X)).inv.val.app (op W))
    ((transferPullbackEvalIso_inv_one (prod.fst : X ⨯ Y ⟶ X) (W := W) (V := ⊤)
      inf_le_left).trans h₁.symm)).trans ?_
  exact congrArg (fun g : ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y) ⟶
    _ => g.val.app (op W) _) (externalProductStructureIso X Y (structureModule X)).hom_inv_id

/-- The section `1` goes to `1 ⊠ 1`. -/
theorem structureProductIso_top (h : ⊤ ≤ (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ ⊤ ⊓
      (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ ⊤) :
    structureProductIso.hom.val.app (op ⊤) (oneSection (X ⨯ Y) ⊤) = restrictDSection _ h
      ((externalPairing X Y (structureModule X) (structureModule Y)).app ⊤ ⊤ (oneSection X ⊤)
        (oneSection Y ⊤)) := by
  have h₁ : oneSection (X ⨯ Y) ⊤ = restrictDSection (structureModule (X ⨯ Y)) h
      (oneSection (X ⨯ Y) _) := (map_one ((X ⨯ Y).left.presheaf.map (homOfLE h).op).hom).symm
  rw [← structureProductIso_one, h₁]
  exact PresheafOfModules.naturality_apply structureProductIso.hom.val (homOfLE h).op _

variable [Smooth X'.hom] [Smooth Y'.hom] (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
  (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)

/-- The comparisons of the inverse images of external products respect the units. -/
theorem map_structureProductIso :
    (modulePullback F).map structureProductIso.hom ≫
        externalPullbackHom f g hf hg (structureModule X) (structureModule Y) ≫
          ((externalProduct X' Y').map (transferPullbackEvalIso f).hom).app _ ≫
            ((externalProduct X' Y').obj _).map (transferPullbackEvalIso g).hom =
      (transferPullbackEvalIso F).hom ≫ structureProductIso.hom := by
  refine Carries.hom_ext (isGeneratedBy_one (X ⨯ Y)) ?_
  rintro _ rfl
  refine ⟨_, (externalPairing X' Y' _ _).app ⊤ ⊤ (oneSection X' ⊤) (oneSection Y' ⊤),
    Carries.map_comp _ ?_, ?_⟩
  · have h₁ := carries_externalPullbackHom_map f g hf hg (carries_eval f) (carries_eval g)
    have h₂ := h₁.restrict (V₀ := ⊤) (le_inf le_top le_top)
    rw [← structureProductIso_top] at h₂
    exact h₂
  · have h₁ := (carries_eval F).postcomp (structureProductIso (X := X') (Y := Y')).hom
    rw [structureProductIso_top (le_inf le_top le_top)] at h₁
    exact h₁.of_restrict

/-- The comparison of the inverse image of an external product is natural. -/
theorem externalPullbackHom_naturality {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a : M ⟶ M') (b : N ⟶ N') :
    (modulePullback F).map (((externalProduct X Y).map a).app N ≫
        ((externalProduct X Y).obj M').map b) ≫ externalPullbackHom f g hf hg M' N' =
      externalPullbackHom f g hf hg M N ≫
        ((externalProduct X' Y').map ((modulePullback f).map a)).app _ ≫
          ((externalProduct X' Y').obj _).map ((modulePullback g).map b) :=
  externalPullback_hom_ext fun U V m n =>
    ⟨_, _, Carries.map_comp _ (externalProduct_map_externalPairing a b U V m n ▸
        carries_externalPullbackHom f g hf hg M' N' _ _),
      carries_externalPullbackHom_map f g hf hg (carries_map a m) (carries_map b n)⟩

/-- The comparisons of inverse images of external products as a natural map. -/
def externalPullback :
    externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (modulePullback F) ⟶
      modulePullback f ⋙ externalProduct X' Y' ⋙
        (Functor.whiskeringLeft _ _ _).obj (modulePullback g) where
  app M :=
    { app := fun N => externalPullbackHom f g hf hg M N
      naturality := fun N N' b => by
        have := externalPullbackHom_naturality f g hf hg (𝟙 M) b
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp,
          Category.id_comp] at this
        exact this }
  naturality M M' a := by
    ext N : 2
    have := externalPullbackHom_naturality f g hf hg a (𝟙 N)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at this
    exact this

end SatakeTheory

end

import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionUnitSections

/-!
# Inverse images along projections as external products

For a module `M ≅ O` on one factor, inverse image along the projection to the other factor is the
external product with `M`, naturally, carrying `n` to `e ⊠ n` for the image `e` of `1`.

## Main results

* `LanglandsSatake.exists_sndProductIso`, `LanglandsSatake.exists_fstProductIso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth X.hom] [Smooth Y.hom]

/-- `pairLeftUnit` followed by `O ≅ M`, for any functor and pairings equal to those of `⊗`. -/
theorem exists_leftProductIso (p : Z ⟶ X) (q : Z ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : structureModule X ≅ M)
    {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hF : F = Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z))
    (P : ∀ N, DModulePairing p q M N ((F.obj M).obj N))
    (hP : ∀ N, HEq (P N) (pairingOfMaps (transferUnit p M) (transferUnit q N))) :
    ∃ lam : modulePullback q ≅ F.obj M,
      ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (V : Y.left.Opens)
        (n : DSections N V), Carries q (lam.hom.app N) n
          ((P N).app ⊤ V (φ.hom.val.app (op ⊤) (oneSection X ⊤)) n) := by
  subst hF
  refine ⟨pairLeftUnit p q ≪≫
    (Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z)).mapIso φ,
    fun N V n => ?_⟩
  rw [eq_of_heq (hP N)]
  exact carries_pairLeftUnit p q φ.hom le_top n rfl

/-- `pairRightUnit` followed by `O ≅ N`, for any functor and pairings equal to those of `⊗`. -/
theorem exists_rightProductIso (p : Z ⟶ X) (q : Z ⟶ Y)
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (φ : structureModule Y ≅ N)
    {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hF : F = Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z))
    (P : ∀ M, DModulePairing p q M N ((F.obj M).obj N))
    (hP : ∀ M, HEq (P M) (pairingOfMaps (transferUnit p M) (transferUnit q N))) :
    ∃ kap : modulePullback p ≅ F.flip.obj N,
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens)
        (m : DSections M U), Carries p (kap.hom.app M) m
          ((P M).app U ⊤ m (φ.hom.val.app (op ⊤) (oneSection Y ⊤))) := by
  subst hF
  refine ⟨pairRightUnit p q ≪≫ (Functor.curry.obj
    ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z)).flip.mapIso φ, fun M U m => ?_⟩
  rw [eq_of_heq (hP M)]
  exact carries_pairRightUnit p q φ.hom le_top m rfl

variable (X Y)

/-- **`snd^* N ≅ M ⊠ N`** for `M ≅ O`, naturally, carrying `n` to `e ⊠ n`. -/
theorem exists_sndProductIso [Smooth (X ⨯ Y).hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : structureModule X ≅ M) :
    ∃ lam : modulePullback (prod.snd : X ⨯ Y ⟶ Y) ≅ (externalProduct X Y).obj M,
      ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (V : Y.left.Opens)
        (n : DSections N V), Carries (prod.snd : X ⨯ Y ⟶ Y) (lam.hom.app N) n
          ((externalPairing X Y M N).app ⊤ V (φ.hom.val.app (op ⊤) (oneSection X ⊤)) n) :=
  exists_leftProductIso prod.fst prod.snd φ (externalProduct_eq (X := X) (Y := Y))
    (externalPairing X Y M) fun N => externalPairing_heq M N

/-- **`fst^* M ≅ M ⊠ N`** for `N ≅ O`, naturally, carrying `m` to `m ⊠ e`. -/
theorem exists_fstProductIso [Smooth (X ⨯ Y).hom]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (φ : structureModule Y ≅ N) :
    ∃ kap : modulePullback (prod.fst : X ⨯ Y ⟶ X) ≅ (externalProduct X Y).flip.obj N,
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens)
        (m : DSections M U), Carries (prod.fst : X ⨯ Y ⟶ X) (kap.hom.app M) m
          ((externalPairing X Y M N).app U ⊤ m (φ.hom.val.app (op ⊤) (oneSection Y ⊤))) :=
  exists_rightProductIso prod.fst prod.snd φ (externalProduct_eq (X := X) (Y := Y))
    (fun M => externalPairing X Y M N) fun M => externalPairing_heq M N

end SatakePackage.LanglandsSatake

end

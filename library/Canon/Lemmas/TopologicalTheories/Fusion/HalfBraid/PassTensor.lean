/-
Passing an object through a composite as a module modification.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellMonoidal
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.CompositeSquare
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.MonoidalityCore
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Transformation

/-!
# Passing through a composite as a module modification

Passing `x` through a composite and passing it through the two factors in turn agree up to
unitors, as module transformations.

* `FarTopology.Fusion.passTensorIso`: the invertible module modification.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {t : e ⟶ e}
  {μ : t ≫ t ⟶ t} {η : 𝟙 e ⟶ t} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  (X Y : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)) (x : B)

/-- Passing `x` through a composite, between the two outer bracketings. -/
abbrev passTensorSource : Y.comp (X.comp (algActFunctor H x)) ⟶
    ((algActFunctor H x).comp Y).comp X :=
  (assocTransformationInv Y X (algActFunctor H x) :
      Y.comp (X.comp (algActFunctor H x)) ⟶ (Y.comp X).comp (algActFunctor H x)) ≫
    passTransformation H hsh (Y.comp X) x ≫ assocTransformationInv (algActFunctor H x) Y X

/-- Passing `x` through the two factors in turn. -/
abbrev passTensorTarget : Y.comp (X.comp (algActFunctor H x)) ⟶
    ((algActFunctor H x).comp Y).comp X :=
  preTransformation Y (passTransformation H hsh X x) ≫
    (assocTransformationInv Y (algActFunctor H x) X :
      Y.comp ((algActFunctor H x).comp X) ⟶ (Y.comp (algActFunctor H x)).comp X) ≫
    postTransformation (passTransformation H hsh Y x) X

/-- The unitors as a modification. -/
def passTensorModification :
    (passTensorSource H hsh X Y x).trans ≅ (passTensorTarget H hsh X Y x).trans :=
  Pseudofunctor.StrongTrans.isoMk
    (fun m => passTensorCellIso (X.χApp x (Y.obj m)) (X.map (Y.χApp x m))) fun {m m'} y => by
    have hn : ∀ {F₀ F₁ F₂ : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)}
        (θ : F₀ ⟶ F₁) (φ : F₁ ⟶ F₂), (θ ≫ φ).trans.naturality y =
          pasteNat (θ.trans.naturality y) (φ.trans.naturality y) :=
      fun θ φ => naturality_comp_eq_pasteNat θ.trans φ.trans y
    rw [hn, hn, hn, hn]
    exact core_cellMonoidal (X.χNat (𝟙 x) (Y.map y))
      (X.toPseudofunctor.mapSquare (Y.χNat (𝟙 x) y)) ((Y.comp X).χNat (𝟙 x) y) rfl

/-- **Passing through a composite is passing through its two factors.** -/
def passTensorIso : passTensorSource H hsh X Y x ≅ passTensorTarget H hsh X Y x :=
  ModuleTwoFunctor.isoMk (passTensorModification H hsh X Y x) fun c m => by
    have hcmp : ∀ {F₀ F₁ F₂ : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)}
        (θ : F₀ ⟶ F₁) (φ : F₁ ⟶ F₂), (θ ≫ φ).comparison c m =
          pasteNat (θ.comparison c m) (φ.comparison c m) ≪≫
            whiskerRightIso ((algModule MB μ η).mergeRight c (θ.trans.app m) (φ.trans.app m))
              (F₂.χApp c m) :=
      fun θ φ => Iso.ext (comp_comparison_hom θ φ c m)
    rw [hcmp, hcmp, hcmp, hcmp]
    simp only [← (algModule MB μ η).actBy_mapComp]
    let A := algModule MB μ η
    let α := algActFunctor (μ := μ) (η := η) H x
    have hid : ∀ n, (algModule MB μ η).actIdIso c n = ((algModule MB μ η).actBy c).mapId n :=
      fun n => Iso.ext (actBy_mapId A c n).symm
    simp only [assocTransformationInv, idComparison, preTransformation, postTransformation,
      Transformation.preWhisker, Transformation.postWhisker, hid,
      passTransformation_comparison]
    refine core_passTensorLaw (A.actBy c) (assocχIso Y X α c m).symm
      (passComparison (Y.comp X) β x c m) (assocχIso α Y X c m).symm
      (preComparison Y (passTransformation H hsh X x) c m) (assocχIso Y α X c m).symm
      (postComparison (passTransformation H hsh Y x) X c m) ?_
    have hs := passSquare_comp Y X β x c m
    unfold compMerge at hs
    have hm : ∀ (a : B) {n n' n'' : (endMonad MB.toTensorAssociator μ η).Alg} (y : n ⟶ n')
        (z : n' ⟶ n''), (algModule MB μ η).actComp (𝟙 a) (𝟙 a) y z ≪≫
          (algModule MB μ η).actHomIso (λ_ (𝟙 a)) (Iso.refl (y ≫ z)) =
            (((algModule MB μ η).actBy a).mapComp y z).symm :=
      fun a {_ _ _} y z => (A.actBy_mapComp a y z).symm
    rw [hm, hm] at hs
    exact core_passTensorCmp X.toPseudofunctor
      ((A.actBy x).mapComp (X.χApp c (Y.obj m)) (X.map (Y.χApp c m)))
      (X.χNat (𝟙 x) (Y.χApp c m)) (passSquare X β x c (Y.obj m)) (passSquare Y β x c m)
      (X.χNat (𝟙 c) (Y.χApp x m))
      ((A.actBy c).mapComp (X.χApp x (Y.obj m)) (X.map (Y.χApp x m)))
      (passSquare (Y.comp X) β x c m) (core_passComposite _ _ _ _ _ _ _ _ hs)

end FarTopology.Fusion

end

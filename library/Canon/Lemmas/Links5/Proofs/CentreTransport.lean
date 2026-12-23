/-
The functor between Drinfeld centres along an invertible bimodule category: the two versions.
-/
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.Published5.CentreComparison
import Canon.PrTensor.Presentation.Proofs.Duals.CentreFunctor

/-!
# The functor between centres along an invertible bimodule category

An invertible bimodule category induces a braided monoidal functor between the Drinfeld centres of
the two tensor categories. The published version `Published5.centreEquivalence` is for finite tensor
categories and the relative Deligne product, the functor of the proofs
`BraidedDualizability.BrTensModel.Duals.centreFunctor` for presentable tensor categories and the
balanced Deligne–Kelly product. Both are the only monoidal functor `F` with comparison isomorphisms
`z ⊙ₗ m ≅ m ⊙ᵣ F z` compatible with all the structure (`Published5.CentreComparison`):

* the published functor has a comparison (`Published5.nonempty_centreComparison`), and every
  monoidal functor with one is isomorphic to it
  (`Published5.CentreComparison.exists_centreEquivalence_iso`);
* for presentable tensor categories a braided monoidal functor has a comparison
  (`Links5.exists_braided_comparison`), and every monoidal functor with one is isomorphic to the
  functor of the proofs (`Links5.exists_centreFunctor_iso_of_comparison`).
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Links5

open Canon BraidedDualizability.Objects BraidedDualizability.BrTensModel.Duals

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

section Uniqueness

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  {Φ : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier} [Φ.Monoidal]
  (η : CenteredStructure k (𝟭 (DrinfeldCenter C.carrier)) Φ M.carrier)

/-- The translation of an object of the centre by its image under a functor for which the bimodule
is centred. -/
def centredTranslation (W : DrinfeldCenter C.carrier) : Translation M W where
  obj := (Φ.obj W).1
  iso := η.iso W
  naturality g := η.naturality_right W g
  iso_left_action c m := by
    have h := η.iso_left_action W c m
    simp only [Functor.id_obj] at h
    rw [h, centreCross_hom]
    simp

/-- The half-braiding of the image is the crossing of the translation. -/
theorem crosses_centredTranslation (W : DrinfeldCenter C.carrier) (y : D.carrier) :
    Crosses (centredTranslation η W) y ((Φ.obj W).2.β y).hom := fun m => by
  have h := η.iso_right_action W m y
  simp only [Functor.id_obj] at h
  rw [crossFamily_hom]
  change m ⊴ᵣ ((Φ.obj W).2.β y).hom = (αᵣ m (Φ.obj W).1 y).hom ≫ (η.iso W m).inv ⊵ᵣ y ≫
      (BimoduleCategory.middle k W.1 m y).hom ≫ (η.iso W (m ⊙ᵣ y)).hom ≫
        (αᵣ m y (Φ.obj W).1).inv
  rw [h]
  simp

/-- The image of a morphism carries the morphism. -/
theorem carries_map {W W' : DrinfeldCenter C.carrier} (f : W ⟶ W') :
    Carries (centredTranslation η W) (centredTranslation η W') f.f (Φ.map f).f :=
  fun m => (η.naturality_left f m).symm

/-- The comparison of tensor products carries the identity. -/
theorem carries_μ (W W' : DrinfeldCenter C.carrier) :
    Carries (tensorTranslation (centredTranslation η W) (centredTranslation η W'))
      (centredTranslation η (W ⊗ W')) (𝟙 (W.1 ⊗ W'.1)) (μ Φ W W').f := fun m => by
  have h := η.iso_tensor W W' m
  change ((αₗ W.1 W'.1 m).hom ≫ W.1 ⊴ₗ (η.iso W' m).hom ≫
      (BimoduleCategory.middle k W.1 m (Φ.obj W').1).inv ≫ (η.iso W m).hom ⊵ᵣ (Φ.obj W').1 ≫
        (αᵣ m (Φ.obj W).1 (Φ.obj W').1).inv) ≫ m ⊴ᵣ (μ Φ W W').f =
    𝟙 (W.1 ⊗ W'.1) ⊵ₗ m ≫ (η.iso (W ⊗ W') m).hom
  have e : (𝟙 (W.1 ⊗ W'.1) : W.1 ⊗ W'.1 ⟶ W.1 ⊗ W'.1) ⊵ₗ m = 𝟙 _ :=
    MonoidalLeftAction.id_actionHomLeft _ m
  refine Eq.trans ?_ ((congrArg (· ≫ _) e).trans (Category.id_comp _)).symm
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ ((congrArg (· ≫ _) e).trans (Category.id_comp _)).symm
  simp only [Category.assoc]
  rfl

include hT₁ hT₂ in
/-- The images of an object of the centre under the two functors are isomorphic. -/
theorem exists_centreComparison (W : DrinfeldCenter C.carrier) :
    ∃ g : (centreFunctor hT₁ hT₂).obj W ≅ Φ.obj W,
      Carries (translation hT₁ hT₂ W) (centredTranslation η W) (𝟙 W.1) g.hom.f := by
  obtain ⟨g, hg⟩ := exists_carriesIso hT₁ hT₂ (translation hT₁ hT₂ W) (centredTranslation η W)
    (Iso.refl W)
  exact ⟨@Center.isoMk D.carrier _ _ ((centreFunctor hT₁ hT₂).obj W) (Φ.obj W)
    ⟨g.hom, fun y => Carries.crosses (f := 𝟙 W) hT₂ hg (crosses_crossing hT₁ hT₂ W y)
      (crosses_centredTranslation η W y)⟩ (inferInstanceAs (IsIso g.hom)), hg⟩

include hT₁ hT₂ in
/-- **The braided functor between the centres is unique.**  Every monoidal functor between the
centres for which the bimodule is centred is isomorphic to the functor of the proofs, as a monoidal
functor and compatibly with the comparisons of the two actions. -/
theorem exists_centreFunctor_iso :
    letI := centreFunctorMonoidal hT₁ hT₂
    ∃ α : centreFunctor hT₁ hT₂ ≅ Φ, α.hom.IsMonoidal ∧ ∀ W,
      Carries (translation hT₁ hT₂ W) (centredTranslation η W) (𝟙 W.1) (α.hom.app W).f := by
  let := centreFunctorMonoidal hT₁ hT₂
  choose g hg using exists_centreComparison hT₁ hT₂ η
  let α : centreFunctor hT₁ hT₂ ≅ Φ := NatIso.ofComponents g fun {W W'} f =>
    DrinfeldCenter.hom_ext (((carries_centreMap hT₁ hT₂ f).comp (hg W')).eq_of_eq hT₂
      ((hg W).comp (carries_map η f)) (by simp))
  refine ⟨α, Published5.isMonoidal_of_tensor α fun W W' => DrinfeldCenter.hom_ext ?_, hg⟩
  have h₁ := (carries_tensorComparison hT₁ hT₂ W W').comp (hg (W ⊗ W'))
  have h₂ := (((hg W).whiskerRight (translation hT₁ hT₂ W')).comp
    ((hg W').whiskerLeft (centredTranslation η W))).comp (carries_μ η W W')
  exact (h₁.eq_of_eq hT₂ h₂ (by simp)).trans
    (congrArg (· ≫ (μ Φ W W').f) (MonoidalCategory.tensorHom_def (g W).hom.f (g W').hom.f).symm)

end Uniqueness

section Published

variable {k : Type u} [Field k] {C D : Canon.TensorCat.{u, u, u + 1} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)

/-- The middle associator of a bimodule category of the proofs. -/
local instance bimoduleMiddle (M : TensorCatBimodule C D) :
    _root_.TensorCat.BimoduleCategory C.carrier D.carrier M.carrier :=
  Canon.Bridge.PrTensorCells.middleBack k M.carrier

variable {Φ : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier} [Φ.Monoidal]

variable (Φ) in
/-- A functor between the centres of the proofs, read between Mathlib's centres. -/
def centerFunctor : Center C.carrier ⥤ Center D.carrier := Φ

noncomputable instance : (centerFunctor Φ).Monoidal := ‹Φ.Monoidal›

/-- The isomorphisms of a centred bimodule are a comparison. -/
noncomputable def comparisonOfCentred
    (η : CenteredStructure k (𝟭 (DrinfeldCenter C.carrier)) Φ M.carrier) :
    Published5.CentreComparison M.carrier (centerFunctor Φ) where
  iso := η.iso
  naturality {z z' m m'} f g := by
    have h₁ : f.f ⊵ₗ m' ≫ (η.iso z' m').hom = (η.iso z m').hom ≫ m' ⊴ᵣ (Φ.map f).f :=
      η.naturality_left f m'
    have h₂ : z.1 ⊴ₗ g ≫ (η.iso z m').hom = (η.iso z m).hom ≫ g ⊵ᵣ (Φ.obj z).1 :=
      η.naturality_right z g
    rw [MonoidalLeftAction.actionHom_def', MonoidalRightAction.actionHom_def, Category.assoc]
    exact (congrArg (z.1 ⊴ₗ g ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m' ⊴ᵣ (Φ.map f).f) h₂).trans (Category.assoc _ _ _)))
  left := η.iso_left_action
  right := η.iso_right_action
  tensor z z' m := (η.iso_tensor z z' m).trans
    ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ m)).trans (Category.id_comp _))

/-- A bimodule with a comparison is centred. -/
noncomputable def centredOfComparison
    (T : Published5.CentreComparison M.carrier (centerFunctor Φ)) :
    CenteredStructure k (𝟭 (DrinfeldCenter C.carrier)) Φ M.carrier where
  iso := T.iso
  naturality_left := T.naturality_left
  naturality_right z _ _ := T.naturality_right z
  iso_left_action := T.left
  iso_right_action := T.right
  iso_tensor z z' m := (T.tensor z z' m).trans
    ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ m)).trans (Category.id_comp _)).symm

include hT₁ hT₂ in
/-- An invertible bimodule has a comparison for a braided monoidal functor between the centres. -/
theorem exists_braided_comparison :
    ∃ (Φ : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier) (_ : Φ.Braided),
      Nonempty (Published5.CentreComparison M.carrier (centerFunctor Φ)) :=
  let ⟨Φ, h, ⟨η⟩⟩ := exists_centreFunctor hT₁ hT₂
  ⟨Φ, h, ⟨comparisonOfCentred η⟩⟩

include hT₁ hT₂ in
/-- **Every monoidal functor with a comparison is the functor of the proofs**, as a monoidal functor
and compatibly with the comparisons of the two actions. -/
theorem exists_centreFunctor_iso_of_comparison
    (T : Published5.CentreComparison M.carrier (centerFunctor Φ)) :
    letI := centreFunctorMonoidal hT₁ hT₂
    ∃ α : centreFunctor hT₁ hT₂ ≅ Φ, α.hom.IsMonoidal ∧ ∀ z m,
      ((translation hT₁ hT₂ z).iso m).hom ≫ m ⊴ᵣ (α.hom.app z).f = (T.iso z m).hom := by
  obtain ⟨α, hα, h⟩ := exists_centreFunctor_iso hT₁ hT₂ (centredOfComparison T)
  exact ⟨α, hα, fun z m => (h z m).trans
    ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ m)).trans (Category.id_comp _))⟩

end Published

end Links5

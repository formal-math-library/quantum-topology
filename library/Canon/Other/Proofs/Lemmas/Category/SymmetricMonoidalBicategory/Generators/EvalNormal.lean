import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Determined
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationCopy

/-!
# Transformations between evaluations in normal form

Every transformation between evaluations in two models is isomorphic to one whose components are
tensor products of those at the generating objects, with identity squares as `Π` and `M`.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

/-- A square with identity ends, changed along itself, is an identity square. -/
theorem BicatSquare.changeSides_self {B : Type u'} [Bicategory.{w, v} B] {a b : B}
    {f g f' : a ⟶ b} (s : BicatSquare (𝟙 a) (𝟙 b) f g) (p : f ≅ f') :
    BicatSquare.changeSides p ((λ_ g).symm ≪≫ s.symm ≪≫ ρ_ f ≪≫ p) s = BicatSquare.id f' := by
  ext
  have key : (ρ_ f).inv ≫ (λ_ (f ≫ 𝟙 b)).inv ≫ (α_ (𝟙 a) f (𝟙 b)).inv ≫ (ρ_ (𝟙 a ≫ f)).hom ≫
      (λ_ f).hom = 𝟙 f := by bicategory
  simp [reassoc_of% key]

/-- A cell out of a composite with an identity, changed along itself, is the unitor. -/
theorem whiskerLeft_id_symm_trans {B : Type u'} [Bicategory.{w, v} B] {a b : B} {f g : a ⟶ b}
    (u : 𝟙 a ≫ f ≅ g) : whiskerLeftIso (𝟙 a) ((λ_ f).symm ≪≫ u).symm ≪≫ u = λ_ g := by
  ext
  simp

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {I J : P.Model C}
  (θ : SymmetricMonoidalTransformation (evalHomomorphism I) (evalHomomorphism J))

/-- The components of a transformation between evaluations are tensor products of those at the
generating objects. -/
def normalCell : ∀ w : Word P.Obj,
    θ.app ⟨w⟩ ≅ wordTensor (fun x => θ.app (⟨.of x⟩ : P.Free)) w
  | .unit => (λ_ _).symm ≪≫ θ.unitCell
  | .of _ => Iso.refl _
  | .tensor a b => (λ_ _).symm ≪≫ (θ.tensorCell ⟨a⟩ ⟨b⟩).symm ≪≫ ρ_ _ ≪≫
      tensorIso (normalCell a) (normalCell b)

/-- With changed components the 2-cells `Π` are identity squares. -/
theorem copyTensorCell_normalCell (a b : P.Free) :
    θ.copyTensorCell (φ := fun a => wordTensor (fun x => θ.app (⟨.of x⟩ : P.Free)) a.word)
        (fun a => normalCell θ a.word) a b =
      BicatSquare.id (tensorHom (wordTensor (fun x => θ.app (⟨.of x⟩ : P.Free)) a.word)
        (wordTensor (fun x => θ.app (⟨.of x⟩ : P.Free)) b.word)) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact BicatSquare.changeSides_self (θ.tensorCell ⟨a⟩ ⟨b⟩)
    (tensorIso (normalCell θ a) (normalCell θ b))

/-- With changed components the 2-cell `M` is the unitor. -/
theorem copyUnitCell_normalCell :
    θ.copyUnitCell (φ := fun a => wordTensor (fun x => θ.app (⟨.of x⟩ : P.Free)) a.word)
        (fun a => normalCell θ a.word) = λ_ _ := by
  exact whiskerLeft_id_symm_trans θ.unitCell

/-- A transformation with the components, `Π` and `M` of `evalComponents` is the one built from its
squares at the generating 1-morphisms. -/
theorem nonempty_iso_transformation (φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x)
    (η : SymmetricMonoidalTransformation (evalHomomorphism I) (evalHomomorphism J))
    (e : componentsOf η = evalComponents φ) :
    ∃ (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f))
      (h : (evalComponents φ).IsNaturalAtGenerators σ),
      Nonempty (η ≅ (evalComponents φ).transformation σ h) := by
  revert e
  generalize evalComponents φ = D
  rintro rfl
  exact ⟨fun f => η.square (ofHom f), isNaturalAtGenerators_square η,
    ⟨SymmetricMonoidalModification.isoMk (fun _ => Iso.refl _)
      (fun f => by
        have e : ((componentsOf η).transformation _ (isNaturalAtGenerators_square η)).naturality f =
            η.naturality f := congrArg Iso.symm (sentenceSquare_square η f)
        rw [e]
        erw [Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id])
      (fun a b => by
        erw [Bicategory.whiskerLeft_id, SymmetricMonoidalHomomorphism.tensorHom₂_id,
          id_whiskerRight, Category.id_comp,
          Category.comp_id]
        rfl)
      (by erw [Bicategory.whiskerLeft_id, Category.id_comp]; rfl)⟩⟩

/-- Every transformation between evaluations is isomorphic to one in normal form. -/
theorem exists_evalComponents_iso :
    ∃ (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y),
        (evalComponents fun x => θ.app (⟨.of x⟩ : P.Free)).SquareAt (ofHom f))
      (h : (evalComponents fun x => θ.app (⟨.of x⟩ : P.Free)).IsNaturalAtGenerators σ),
      Nonempty (θ ≅ (evalComponents fun x => θ.app (⟨.of x⟩ : P.Free)).transformation σ h) := by
  let φ := fun x => θ.app (⟨.of x⟩ : P.Free)
  let η := θ.copy (φ := fun a => wordTensor φ a.word) fun a => normalCell θ a.word
  have e : componentsOf η = evalComponents φ := by
    have ht : η.tensorCell = fun (a : P.Free) (b : P.Free) =>
        BicatSquare.id (tensorHom (wordTensor φ a.word) (wordTensor φ b.word)) :=
      funext fun a => funext fun b => copyTensorCell_normalCell θ a b
    have hu : η.unitCell = λ_ _ := copyUnitCell_normalCell θ
    simp only [componentsOf, evalComponents]
    rw [ht, hu]
    rfl
  obtain ⟨σ, h, ⟨i⟩⟩ := nonempty_iso_transformation φ η e
  exact ⟨σ, h, ⟨θ.copyIso (φ := fun a => wordTensor φ a.word) (fun a => normalCell θ a.word) ≪≫ i⟩⟩

end SymmetricMonoidalPresentation.Free

end Canon

import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Coherence

/-!
# Transformations out of a presented symmetric monoidal bicategory

Let `H` and `K` be homomorphisms out of `P.Free`. Components at the generating objects extend to
components at all words with 2-cells `Π` and `M`, and invertible squares at the generating
1-morphisms to squares at all sentences. If these commute with the images of the generating
2-morphisms, they form a symmetric monoidal transformation.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C]

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad ArrowPair

namespace Components

variable {H K : SymmetricMonoidalHomomorphism P.Free C}
  (D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData)
  (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f))

/-- The squares commute with the images of the generating 2-morphisms. -/
def IsNaturalAtGenerators : Prop :=
  ∀ {a b : P.Free} {f g : a ⟶ b} (η : P.Hom₂ f g),
    D.app a ◁ K.map₂ (ofHom₂ η) ≫ (D.sentenceSquare σ g).hom =
      (D.sentenceSquare σ f).hom ≫ H.map₂ (ofHom₂ η) ▷ D.app b

variable {D σ}

/-- Squares commuting with the generating 2-morphisms commute with every 2-morphism. -/
theorem IsNaturalAtGenerators.natural (h : D.IsNaturalAtGenerators σ) {a b : P.Free}
    {f g : a ⟶ b} (η : f ⟶ g) :
    D.app a ◁ K.map₂ η ≫ (D.sentenceSquare σ g).hom =
      (D.sentenceSquare σ f).hom ≫ H.map₂ η ▷ D.app b :=
  (IsSquareCompatible.of_generators
    (fun η => ⟨⟨h η⟩⟩) η).isCompatiblePair.commutes

variable (D σ)

/-- The transformation determined by components and by squares at the generating 1-morphisms
commuting with the generating 2-morphisms. -/
def transformation (h : D.IsNaturalAtGenerators σ) : SymmetricMonoidalTransformation H K where
  app := D.app
  naturality f := (D.sentenceSquare σ f).symm
  naturality_naturality {a b f g} η := by
    have e := h.natural η
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  naturality_id a := by
    change (D.idSquare a).inv ≫ D.app a ◁ (K.mapId a).hom = _
    simp
  naturality_comp {a b c} f g := by
    change (D.compSquare (D.sentenceSquare σ f) (D.sentenceSquare σ g)).inv ≫
      D.app a ◁ (K.mapComp f g).hom = _
    simp
  tensorCell := D.tensorCell
  unitCell := D.unitCell
  tensorCell_natural {a a' b b'} f g := by
    have e := ((D.isCompatibleData σ).tensorComparisonNat f g).commutes
    have e' : BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (D.sentenceSquare σ f) (D.sentenceSquare σ g))
          (D.tensorCell a' b'))
        (BicatSquare.paste (D.tensorCell a b) (D.sentenceSquare σ (tensorHom f g)))
        (H.tensorComparisonNat f g) (K.tensorComparisonNat f g) := e
    have r := BicatSquare.IsNatural.isCompatible_paste
      (T := (BicatSquare.tensor (D.sentenceSquare σ f) (D.sentenceSquare σ g)).symm)
      (T' := (D.sentenceSquare σ (tensorHom f g)).symm) (BicatSquare.IsCompatible.rotate e')
    rw [BicatSquare.tensor_symm] at r
    exact r
  mbta1 a b c := ((D.isCompatibleData σ).associativityCell a b c).commutes
  mbta2 a := ((D.isCompatibleData σ).leftUnitCell a).commutes
  mbta3 a := ((D.isCompatibleData σ).rightUnitCell a).commutes
  bta1 a b := ((D.isCompatibleData σ).braidingCell a b).commutes

end Components

variable {H K : SymmetricMonoidalHomomorphismData P.Free C}
  (app₀ : ∀ x : P.Obj, H.obj (Free.mk (.of x)) ⟶ K.obj (Free.mk (.of x)))

/-- Components at all words from components at the generating objects. -/
def wordApp : ∀ w : Word P.Obj, H.obj (Free.mk w) ⟶ K.obj (Free.mk w)
  | .unit => H.unitComparison.inv ≫ K.unitComparison.hom
  | .of x => app₀ x
  | .tensor a b => (H.tensorComparison (Free.mk a) (Free.mk b)).inv ≫
      tensorHom (wordApp a) (wordApp b) ≫ (K.tensorComparison (Free.mk a) (Free.mk b)).hom

/-- Components with `Π` and `M` from components at the generating objects. -/
def componentsOfGenerators : Components H K where
  app a := wordApp app₀ a.word
  tensorCell a b := (λ_ _).symm ≪≫
    whiskerRightIso (H.tensorComparison a b).unit
      (tensorHom (wordApp app₀ a.word) (wordApp app₀ b.word) ≫ (K.tensorComparison a b).hom) ≪≫
    α_ _ _ _
  unitCell := (α_ _ _ _).symm ≪≫ whiskerRightIso H.unitComparison.unit.symm _ ≪≫ λ_ _

end SymmetricMonoidalPresentation.Free

end Canon

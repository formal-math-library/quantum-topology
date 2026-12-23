import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComponents
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationPair

/-!
# Transformations are determined by their squares at the generators

A transformation out of a presented symmetric monoidal bicategory has components with the 2-cells
`Π` and `M`, and its square at every sentence is the one built from these and its squares at the
generating 1-morphisms.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {H K : SymmetricMonoidalHomomorphism P.Free C}
  (θ : SymmetricMonoidalTransformation H K)

/-- The components of a transformation, with its 2-cells `Π` and `M`. -/
abbrev componentsOf :
    Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData where
  app := θ.app
  tensorCell := θ.tensorCell
  unitCell := θ.unitCell

/-- A square at a weak inverse is the inverse square. -/
theorem inverseSquare_square {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) :
    (componentsOf θ).inverseSquare i (θ.square f) = θ.square g :=
  BicatSquare.solveLeft_eq_of_paste_eq _ _ (BicatSquare.changeEnds_of_isCompatible
    ((θ.isCompatible_square_id a).symm.trans ((θ.isCompatible_square_map₂ i.unit).trans
      (θ.isCompatible_square_comp f g)))).symm

/-- The square of a transformation at a composite. -/
theorem compSquare_square {a b c : P.Free} (f : a ⟶ b) (g : b ⟶ c) :
    (componentsOf θ).compSquare (θ.square f) (θ.square g) = θ.square (f ≫ g) :=
  BicatSquare.changeEnds_symm_of_isCompatible (θ.isCompatible_square_comp f g)

/-- The square of a transformation at a tensor product. -/
theorem tensorSquare_square {a a' b b' : P.Free} (f : a ⟶ a') (g : b ⟶ b') :
    (componentsOf θ).tensorSquare (θ.square f) (θ.square g) = θ.square (tensorHom f g) :=
  BicatSquare.solveLeft_eq_of_paste_eq _ _ (BicatSquare.changeEnds_of_isCompatible
    ((SymmetricMonoidalTransformation.isCompatibleData θ).tensorComparisonNat f g).commutes).symm

/-- The square of a transformation at an associator. -/
theorem associatorSquare_square (a b c : P.Free) :
    (componentsOf θ).associatorSquare a b c = θ.square (associator a b c).hom :=
  BicatSquare.solveLeft_eq_of_paste_eq _ _
    (BicatSquare.solveLeft_eq_of_paste_eq _ _
      (BicatSquare.changeEnds_of_isCompatible (θ.mbta1 a b c)).symm).symm

/-- The square of a transformation at a left unitor. -/
theorem leftUnitorSquare_square (a : P.Free) :
    (componentsOf θ).leftUnitorSquare a = θ.square (leftUnitor a).hom :=
  BicatSquare.solveLeft_eq_of_paste_eq _ _
    (BicatSquare.solveLeft_eq_of_paste_eq _ _
      (BicatSquare.changeEnds_symm_of_isCompatible (θ.mbta2 a)).symm).symm

/-- The square of a transformation at a right unitor. -/
theorem rightUnitorSquare_square (a : P.Free) :
    (componentsOf θ).rightUnitorSquare a = θ.square (rightUnitor a).hom :=
  BicatSquare.changeEnds_symm_of_isCompatible (θ.mbta3 a)

/-- The square of a transformation at a braiding. -/
theorem braidingSquare_square (a b : P.Free) :
    (componentsOf θ).braidingSquare a b = θ.square (braiding a b) :=
  BicatSquare.solveLeft_eq_of_paste_eq _ _
    (BicatSquare.changeEnds_symm_of_isCompatible (θ.bta1 a b)).symm

/-- The squares of a transformation are those built from its squares at the generators. -/
theorem sentenceSquare_square : ∀ {x y : Word P.Obj} (g : Sentence P.Hom x y),
    (componentsOf θ).sentenceSquare (fun f => θ.square (ofHom f)) g =
      θ.square (show Free.mk (P := P) x ⟶ Free.mk y from g)
  | _, _, .of _ => rfl
  | _, _, .id x => BicatSquare.changeEnds_symm_of_isCompatible (θ.isCompatible_square_id ⟨x⟩)
  | _, _, .idInv x => by
    refine Eq.trans ?_ (inverseSquare_square θ (f := 𝟙 (⟨x⟩ : P.Free))
      ⟨cohIso (Coherence.idUnit x), cohIso (Coherence.idCounit x)⟩)
    exact congrArg ((componentsOf θ).inverseSquare _)
      (BicatSquare.changeEnds_symm_of_isCompatible (θ.isCompatible_square_id ⟨x⟩))
  | _, _, .assoc x y z => associatorSquare_square θ ⟨x⟩ ⟨y⟩ ⟨z⟩
  | _, _, .assocInv x y z =>
    (congrArg ((componentsOf θ).inverseSquare _) (associatorSquare_square θ ⟨x⟩ ⟨y⟩ ⟨z⟩)).trans
      (inverseSquare_square θ
        (WeakInverse.ofEquivalence (associator (⟨x⟩ : P.Free) ⟨y⟩ ⟨z⟩)))
  | _, _, .leftUnitor x => leftUnitorSquare_square θ ⟨x⟩
  | _, _, .leftUnitorInv x =>
    (congrArg ((componentsOf θ).inverseSquare _) (leftUnitorSquare_square θ ⟨x⟩)).trans
      (inverseSquare_square θ (WeakInverse.ofEquivalence (leftUnitor (⟨x⟩ : P.Free))))
  | _, _, .rightUnitor x => rightUnitorSquare_square θ ⟨x⟩
  | _, _, .rightUnitorInv x =>
    (congrArg ((componentsOf θ).inverseSquare _) (rightUnitorSquare_square θ ⟨x⟩)).trans
      (inverseSquare_square θ (WeakInverse.ofEquivalence (rightUnitor (⟨x⟩ : P.Free))))
  | _, _, .braiding x y => braidingSquare_square θ ⟨x⟩ ⟨y⟩
  | _, _, .braidingInv x y => by
    refine Eq.trans ?_ (inverseSquare_square θ (f := braiding (⟨x⟩ : P.Free) ⟨y⟩)
      ⟨cohIso (Coherence.braidingUnit x y), cohIso (Coherence.braidingCounit x y)⟩)
    exact congrArg ((componentsOf θ).inverseSquare _) (braidingSquare_square θ ⟨x⟩ ⟨y⟩)
  | _, _, .comp g g' =>
    (congrArg₂ (componentsOf θ).compSquare (sentenceSquare_square g)
      (sentenceSquare_square g')).trans (compSquare_square θ _ _)
  | _, _, .tensor g g' =>
    (congrArg₂ (componentsOf θ).tensorSquare (sentenceSquare_square g)
      (sentenceSquare_square g')).trans (tensorSquare_square θ _ _)

/-- The squares of a transformation at the generators commute with the generating 2-morphisms. -/
theorem isNaturalAtGenerators_square :
    (componentsOf θ).IsNaturalAtGenerators fun f => θ.square (ofHom f) := by
  intro a b f g η
  rw [show (componentsOf θ).sentenceSquare (fun f => θ.square (ofHom f)) g = θ.square g from
      sentenceSquare_square θ g,
    show (componentsOf θ).sentenceSquare (fun f => θ.square (ofHom f)) f = θ.square f from
      sentenceSquare_square θ f]
  exact (SymmetricMonoidalTransformation.map₂_pair θ (ofHom₂ η)).commutes

end SymmetricMonoidalPresentation.Free

end Canon

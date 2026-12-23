import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.CoevEquivalence

/-!
# Homomorphisms and bending with duals

A symmetric monoidal homomorphism carries a dual to a dual and commutes with bending along the
coevaluations. So it is an equivalence on the 1-morphisms out of an object with a dual as soon as
it is one on the 1-morphisms out of the unit.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData HomFunctor
  SymmetricMonoidalHomomorphismData

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace HomFunctor

/-- A pseudofunctor commutes with composition in front, naturally. -/
def mapFunctorPrecomp (F : B ⥤ᵖ C) {x y : B} (f : x ⟶ y) (z : B) :
    precomp z f ⋙ F.mapFunctor x z ≅ F.mapFunctor y z ⋙ precomp (F.obj z) (F.map f) :=
  NatIso.ofComponents (fun g => F.mapComp f g) fun {g g'} η => by
    change F.map₂ (f ◁ η) ≫ (F.mapComp f g').hom =
      (F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η
    simp [F.map₂_whisker_left]

end HomFunctor

variable [SymmetricMonoidalBicategoryData B] [SymmetricMonoidalBicategoryData C]

/-- A homomorphism carries a dual to a dual: the value on it, with the images of the evaluation and
the coevaluation between the comparisons. -/
def SymmetricMonoidalHomomorphismData.imageDualData (Z : SymmetricMonoidalHomomorphismData B C)
    {a : B} (d : DualData a) : DualData (Z.obj a) where
  dual := Z.obj d.dual
  ev := Z.imageEv d.ev
  coev := Z.imageCoev d.coev
  zigzag := d.zigzag.map fun i => Z.imageZigzagFst d.ev d.coev ≪≫ Z.map₂Iso i ≪≫ Z.mapId a
  zigzag' := d.zigzag'.map fun i =>
    Z.imageZigzagSnd d.ev d.coev ≪≫ Z.map₂Iso i ≪≫ Z.mapId d.dual

namespace SymmetricMonoidalHomomorphism

variable (H : SymmetricMonoidalHomomorphism B C)

/-- The squares comparing the tensor products with a fixed left factor are natural. -/
theorem tensorComparisonNatSecond_natural (c : B) {a b : B} {g g' : a ⟶ b} (η : g ⟶ g') :
    tensorHom₂ (𝟙 (𝟙 (H.obj c))) (H.map₂ η) ▷ (H.tensorComparison c b).hom ≫
        (H.tensorComparisonNatSecond c g').hom =
      (H.tensorComparisonNatSecond c g).hom ≫
        (H.tensorComparison c a).hom ◁ H.map₂ (tensorHom₂ (𝟙 (𝟙 c)) η) := by
  have h := H.tensorComparisonNat_natural (𝟙 (𝟙 c)) η
  rw [H.map₂_id] at h
  have h' : tensorHom₂ (𝟙 (𝟙 (H.obj c))) (H.map₂ η) ≫ tensorHom₂ (H.mapId c).inv (𝟙 (H.map g')) =
      tensorHom₂ (H.mapId c).inv (𝟙 (H.map g)) ≫
        tensorHom₂ (𝟙 (H.map (𝟙 c))) (H.map₂ η) := by
    rw [← tensorHom₂_comp, ← tensorHom₂_comp]
    simp
  change _ ≫ tensorHom₂ (H.mapId c).inv (𝟙 (H.map g')) ▷ _ ≫
      (H.tensorComparisonNat (𝟙 c) g').hom =
    (tensorHom₂ (H.mapId c).inv (𝟙 (H.map g)) ▷ _ ≫
      (H.tensorComparisonNat (𝟙 c) g).hom) ≫ _
  rw [← comp_whiskerRight_assoc, h', comp_whiskerRight, Category.assoc, Category.assoc, h]

/-- Tensoring in the target and tensoring in the source agree, up to the comparisons. -/
def mapFunctorTensorLeft (c a b : B) :
    H.mapFunctor a b ⋙ tensorLeft (H.obj c) (H.obj a) (H.obj b) ⋙
        precomp _ (H.tensorComparison c a).inv ≅
      tensorLeft c a b ⋙ H.mapFunctor (tensorObj c a) (tensorObj c b) ⋙
        postcomp _ (H.tensorComparison c b).inv :=
  (NatIso.ofComponents (fun g => BicatSquare.mate (H.tensorComparisonNatSecond c g)) fun η =>
    BicatSquare.mate_natural _ _ _ _ (H.tensorComparisonNatSecond_natural c η)).symm

/-- A homomorphism commutes with bending along a coevaluation, up to the comparisons. -/
def mapFunctorCoevTensor {a : B} (d : DualData a) (b : B) :
    H.mapFunctor a b ⋙ (tensorLeft (H.obj d.dual) (H.obj a) (H.obj b) ⋙
        precomp _ (H.imageCoev d.coev)) ≅
      (tensorLeft d.dual a b ⋙ precomp _ d.coev) ⋙
        H.mapFunctor unit (tensorObj d.dual b) ⋙
          precomp _ H.unitComparison.hom ⋙ postcomp _ (H.tensorComparison d.dual b).inv :=
  calc _ ≅ H.mapFunctor a b ⋙ tensorLeft (H.obj d.dual) (H.obj a) (H.obj b) ⋙
          (precomp _ (H.tensorComparison d.dual a).inv ⋙
            precomp _ (H.unitComparison.hom ≫ H.map d.coev)) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (precompComp _ _ _).symm)
    _ ≅ (H.mapFunctor a b ⋙ tensorLeft (H.obj d.dual) (H.obj a) (H.obj b) ⋙
          precomp _ (H.tensorComparison d.dual a).inv) ⋙
            precomp _ (H.unitComparison.hom ≫ H.map d.coev) := Iso.refl _
    _ ≅ (tensorLeft d.dual a b ⋙ H.mapFunctor (tensorObj d.dual a) (tensorObj d.dual b) ⋙
          postcomp _ (H.tensorComparison d.dual b).inv) ⋙
            precomp _ (H.unitComparison.hom ≫ H.map d.coev) :=
        Functor.isoWhiskerRight (H.mapFunctorTensorLeft d.dual a b) _
    _ ≅ tensorLeft d.dual a b ⋙ H.mapFunctor (tensorObj d.dual a) (tensorObj d.dual b) ⋙
          (postcomp _ (H.tensorComparison d.dual b).inv ⋙
            precomp _ (H.unitComparison.hom ≫ H.map d.coev)) := Iso.refl _
    _ ≅ tensorLeft d.dual a b ⋙ H.mapFunctor (tensorObj d.dual a) (tensorObj d.dual b) ⋙
          ((precomp _ (H.map d.coev) ⋙ precomp _ H.unitComparison.hom) ⋙
            postcomp _ (H.tensorComparison d.dual b).inv) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ ((precompPostcomp _ _).symm ≪≫
          Functor.isoWhiskerRight (precompComp _ _ _).symm _))
    _ ≅ tensorLeft d.dual a b ⋙ (H.mapFunctor (tensorObj d.dual a) (tensorObj d.dual b) ⋙
          precomp _ (H.map d.coev)) ⋙
            (precomp _ H.unitComparison.hom ⋙
              postcomp _ (H.tensorComparison d.dual b).inv) := Iso.refl _
    _ ≅ tensorLeft d.dual a b ⋙ (precomp _ d.coev ⋙
          H.mapFunctor unit (tensorObj d.dual b)) ⋙
            (precomp _ H.unitComparison.hom ⋙
              postcomp _ (H.tensorComparison d.dual b).inv) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
          (mapFunctorPrecomp H.toPseudofunctor d.coev (tensorObj d.dual b)).symm _)
    _ ≅ _ := Iso.refl _

end SymmetricMonoidalHomomorphism

/-- A homomorphism is an equivalence on the 1-morphisms out of an object with a dual if it is one
on the 1-morphisms out of the unit. -/
theorem SymmetricMonoidalHomomorphism.isEquivalence_mapFunctor_of_dual
    {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
    (H : SymmetricMonoidalHomomorphism B C) {a : B} (d : DualData a) (b : B)
    (h : (H.mapFunctor unit (tensorObj d.dual b)).IsEquivalence) :
    (H.mapFunctor a b).IsEquivalence := by
  have := d.isEquivalence_coevTensor b
  have := (H.imageDualData d).isEquivalence_coevTensor (H.obj b)
  have := isEquivalence_precomp (WeakInverse.ofEquivalence H.unitComparison)
    (H.obj (tensorObj d.dual b))
  have := isEquivalence_postcomp (unit : C)
    (WeakInverse.ofEquivalence (H.tensorComparison d.dual b)).symm
  have : (H.mapFunctor a b ⋙ (H.imageDualData d).coevTensor (H.obj b)).IsEquivalence :=
    have h₁ : (d.coevTensor b ⋙ H.mapFunctor unit (tensorObj d.dual b) ⋙
        precomp _ H.unitComparison.hom ⋙
          postcomp _ (H.tensorComparison d.dual b).inv).IsEquivalence := inferInstance
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (H.mapFunctorCoevTensor d b).symm h₁
  exact Functor.isEquivalence_of_comp_right (H.mapFunctor a b)
    ((H.imageDualData d).coevTensor (H.obj b))

end Canon

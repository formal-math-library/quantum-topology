import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Layers

/-!
# Cells between exchanges of neighbouring factors

The exchange of the first two factors of a product nested to the right has a square in all three
factors, is inverse to the opposite exchange, and satisfies the braid relation. The braid relation
is first obtained for three factors from the hexagonator and the naturality of the braiding, and
then carried past a further factor on the right.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- The square of the exchange in its three factors. -/
def swapHeadNat {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare (swapHead a b c) (swapHead a' b' c') (tensorHom f (tensorHom g h))
      (tensorHom g (tensorHom f h)) :=
  BicatSquare.paste (associatorInvNat f g h)
    (BicatSquare.paste (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h))
      (associatorNat g f h))

/-- An exchange followed by the opposite exchange is an identity. -/
def swapHeadInvolution (a b c : M) :
    swapHead a b c ≫ swapHead b a c ≅ 𝟙 (tensorObj a (tensorObj b c)) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _
      (α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (associator b a c).unit.symm _ ≪≫ λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorRight (braiding a b) (braiding b a) c ≪≫
          tensorIso (syllepsis a b).symm (Iso.refl _) ≪≫ tensorId (tensorObj a b) c) _ ≪≫
        λ_ _) ≪≫
    (associator a b c).counit

/-- An exchange followed by the exchange in the last two factors is a braiding with their
product. -/
def hexagonExchange (a b c : M) :
    swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c) ≅
      braiding a (tensorObj b c) ≫ (associator b c a).hom :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ (hexagonatorForward a b c).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (associator a b c).counit _ ≪≫ λ_ _

/-- The braid relation of three factors. -/
def braidTriple (a b c : M) :
    swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a ≅
      tensorHom (𝟙 a) (braiding b c) ≫ swapHead a c b ≫ tensorHom (𝟙 c) (braiding a b) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (hexagonExchange a b c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (associator b c a).unit.symm _ ≪≫ λ_ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (braidingNat (𝟙 a) (braiding b c)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (hexagonExchange a c b).symm

/-- The bracketing of four factors nested to the right, from the first three bracketed. -/
abbrev chartTriple (a b c d : M) :
    tensorObj (tensorObj a (tensorObj b c)) d ⟶ tensorObj a (tensorObj b (tensorObj c d)) :=
  (associator a (tensorObj b c) d).hom ≫ tensorHom (𝟙 a) (associator b c d).hom

/-- The bracketing has an inverse. -/
abbrev chartTripleInverse (a b c d : M) : WeakInverse (chartTriple a b c d)
    (tensorHom (𝟙 a) (associator b c d).inv ≫ (associator a (tensorObj b c) d).inv) :=
  (WeakInverse.ofEquivalence (associator a (tensorObj b c) d)).comp
    (WeakInverse.tensorLeft a (.ofEquivalence (associator b c d)))

/-- The exchange of the first two of three factors, past a further factor. -/
def chartTripleHead (a b c d : M) :
    BicatSquare (chartTriple a b c d) (chartTriple b a c d) (tensorHom (swapHead a b c) (𝟙 d))
      (swapHead a b (tensorObj c d)) :=
  BicatSquare.changeSides
    (comp₃TensorRight (associator a b c).inv (tensorHom (braiding a b) (𝟙 c))
      (associator b a c).hom d)
    (Iso.refl _)
    ((BicatSquare.invert (u := (associator (tensorObj a b) c d).hom) (v := chartTriple a b c d)
          (f := tensorHom (associator a b c).hom (𝟙 d))
          (g := (associator a b (tensorObj c d)).hom)
          (pentagonator a b c d) ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d)
          (.ofEquivalence (associator a b (tensorObj c d)))).comp
      (BicatSquare.comp (u := (associator (tensorObj a b) c d).hom)
        (v := (associator (tensorObj b a) c d).hom) (w := chartTriple b a c d)
        (associatorNatFirst (braiding a b) c d) (pentagonator b a c d)))

/-- The exchange of the last two of three factors, past a further factor. -/
def chartTripleTail (a b c d : M) :
    BicatSquare (chartTriple a b c d) (chartTriple a c b d)
      (tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)) (tensorHom (𝟙 a) (swapHead b c d)) :=
  BicatSquare.paste (associatorNatSecond a (braiding b c) d)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      ((λ_ _).symm ≪≫ whiskerRightIso (associator b c d).unit _ ≪≫ α_ _ _ _ :
        BicatSquare (associator b c d).hom (associator c b d).hom
          (tensorHom (braiding b c) (𝟙 d)) (swapHead b c d)))

/-- The square of the left side of the braid relation. -/
def chartTripleBraidLeft (a b c d : M) :
    BicatSquare (chartTriple a b c d) (chartTriple c b a d)
      (tensorHom (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) (𝟙 d))
      (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d) ≫
        swapHead b c (tensorObj a d)) :=
  BicatSquare.changeSides (comp₃TensorRight _ _ _ d) (Iso.refl _)
    ((chartTripleHead a b c d).comp ((chartTripleTail b a c d).comp (chartTripleHead b c a d)))

/-- The square of the right side of the braid relation. -/
def chartTripleBraidRight (a b c d : M) :
    BicatSquare (chartTriple a b c d) (chartTriple c b a d)
      (tensorHom (tensorHom (𝟙 a) (braiding b c) ≫ swapHead a c b ≫
        tensorHom (𝟙 c) (braiding a b)) (𝟙 d))
      (tensorHom (𝟙 a) (swapHead b c d) ≫ swapHead a c (tensorObj b d) ≫
        tensorHom (𝟙 c) (swapHead a b d)) :=
  BicatSquare.changeSides (comp₃TensorRight _ _ _ d) (Iso.refl _)
    ((chartTripleTail a b c d).comp ((chartTripleHead a c b d).comp (chartTripleTail c a b d)))

/-- The braid relation between exchanges, with a further factor on the right. -/
def swapHeadBraid (a b c d : M) :
    swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d) ≫
        swapHead b c (tensorObj a d) ≅
      tensorHom (𝟙 a) (swapHead b c d) ≫ swapHead a c (tensorObj b d) ≫
        tensorHom (𝟙 c) (swapHead a b d) :=
  BicatSquare.transport (chartTripleInverse a b c d) (chartTripleBraidLeft a b c d)
    (chartTripleBraidRight a b c d) (tensorIso (braidTriple a b c) (Iso.refl _))

end Canon.SymmetricMonoidalBicategoryData

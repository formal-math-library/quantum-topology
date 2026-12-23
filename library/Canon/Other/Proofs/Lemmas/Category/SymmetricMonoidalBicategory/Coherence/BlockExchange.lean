import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange

/-!
# Exchanging a factor with a pair

Exchanging a factor with the two factors of a pair, one after the other, is exchanging it with
their product, up to rebracketing.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- The square of two exchanges of `x`, with `a` and with `b`, past a further factor. -/
def chartTripleTwoExchanges (x a b c : M) :
    BicatSquare (chartTriple x a b c) (chartTriple a b x c)
      (tensorHom (swapHead x a b ≫ tensorHom (𝟙 a) (braiding x b)) (𝟙 c))
      (swapHead x a (tensorObj b c) ≫ tensorHom (𝟙 a) (swapHead x b c)) :=
  BicatSquare.changeSides (compTensorRight _ _ c) (Iso.refl _)
    ((chartTripleHead x a b c).comp (chartTripleTail a x b c))

/-- The square of the exchange of `x` with the product of `a` and `b`, past a further factor. -/
def chartTripleBlock (x a b c : M) :
    BicatSquare (chartTriple x a b c) (chartTriple a b x c)
      (tensorHom (braiding x (tensorObj a b) ≫ (associator a b x).hom) (𝟙 c))
      (tensorHom (𝟙 x) (associator a b c).inv ≫ swapHead x (tensorObj a b) c ≫
        (associator a b (tensorObj x c)).hom) :=
  whiskerRightIso (compTensorRight _ _ c).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (braiding x (tensorObj a b)) (𝟙 c)) (pentagonator a b x c) ≪⊗≫
    whiskerRightIso (associator x (tensorObj a b) c).unit
      (tensorHom (braiding x (tensorObj a b)) (𝟙 c) ≫ (associator (tensorObj a b) x c).hom ≫
        (associator a b (tensorObj x c)).hom) ≪⊗≫
    whiskerLeftIso (associator x (tensorObj a b) c).hom
      (whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (associator a b c))).unit
        ((associator x (tensorObj a b) c).inv ≫ tensorHom (braiding x (tensorObj a b)) (𝟙 c) ≫
          (associator (tensorObj a b) x c).hom ≫ (associator a b (tensorObj x c)).hom)) ≪⊗≫
    Iso.refl _

/-- Two exchanges of `x`, with `a` and with `b`, are one exchange with their product. -/
def blockExchange (x a b c : M) :
    swapHead x a (tensorObj b c) ≫ tensorHom (𝟙 a) (swapHead x b c) ≅
      tensorHom (𝟙 x) (associator a b c).inv ≫ swapHead x (tensorObj a b) c ≫
        (associator a b (tensorObj x c)).hom :=
  BicatSquare.transport (chartTripleInverse x a b c) (chartTripleTwoExchanges x a b c)
    (chartTripleBlock x a b c) (tensorIso (hexagonExchange x a b) (Iso.refl _))

/-- Transport characterises the exchange with a pair. -/
theorem isNatural_blockExchange (x a b c : M) :
    BicatSquare.IsNatural (chartTripleTwoExchanges x a b c) (chartTripleBlock x a b c)
      (tensorHom₂ (hexagonExchange x a b).hom (𝟙 (𝟙 c))) (blockExchange x a b c).hom :=
  BicatSquare.isNatural_transport (chartTripleInverse x a b c) _ _
    (tensorIso (hexagonExchange x a b) (Iso.refl _))

end Canon.SymmetricMonoidalBicategoryData

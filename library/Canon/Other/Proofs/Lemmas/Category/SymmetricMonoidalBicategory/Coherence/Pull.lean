import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# Pushing a letter through a word of exchanges

A pick names a letter of a list by its position. It has a 1-morphism pushing that letter to the
right end, made of a braiding and inverse associators. A word of exchanges carries every pick of
its target back to a pick of its source, leaving a word on the remaining letters and a square.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

/-- A position of the letter `x` in a list, with the list of the other letters. -/
inductive SwapWord.Pick {O : Type o} (x : O) : List O → List O → Type o
  /-- The first position. -/
  | head (L : List O) : SwapWord.Pick x (x :: L) L
  /-- A position behind the first letter. -/
  | tail (y : O) {L L' : List O} (P : SwapWord.Pick x L L') : SwapWord.Pick x (y :: L) (y :: L')

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} (obj : O → M)

/-- An exchange of the first two factors followed by the braiding of the first with the rest. -/
def swapHeadToEnd (a b c : M) :
    swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c) ≫ (associator b c a).inv ≅
      braiding a (tensorObj b c) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (hexagonExchange a b c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (associator b c a).unit.symm ≪≫ ρ_ _

/-- An exchange followed by the braiding of the second factor with the rest pushes that factor to
the right end. -/
def swapHeadSndToEnd (a b c : M) :
    swapHead a b c ≫ braiding b (tensorObj a c) ≅
      tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv :=
  whiskerLeftIso _ (swapHeadToEnd b a c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (swapHeadInvolution a b c) _ ≪≫ λ_ _

/-- The inverse bracketing carries an exchange past a further factor. -/
def swapHeadChart (a b c d : M) :
    BicatSquare (tensorHom (𝟙 a) (associator b c d).inv ≫ (associator a (tensorObj b c) d).inv)
      (tensorHom (𝟙 b) (associator a c d).inv ≫ (associator b (tensorObj a c) d).inv)
      (swapHead a b (tensorObj c d)) (tensorHom (swapHead a b c) (𝟙 d)) :=
  BicatSquare.invertSides (chartTripleHead a b c d) (chartTripleInverse a b c d)
    (chartTripleInverse b a c d)

namespace SwapWord

/-- The 1-morphism pushing the picked letter to the right end. -/
@[reducible]
def Pick.eval {x : O} : ∀ {L L' : List O}, Pick x L L' →
    (nest obj L ⟶ tensorObj (nest obj L') (obj x))
  | _, _, .head L => braiding (obj x) (nest obj L)
  | _, _, .tail y (L' := L') P =>
      tensorHom (𝟙 (obj y)) (Pick.eval P) ≫ (associator (obj y) (nest obj L') (obj x)).inv

/-- The rebracketed 1-morphism of a pick behind two letters. -/
abbrev Pick.evalTailTail {x : O} (a b : O) {L L' : List O} (P : Pick x L L') :
    (Pick.tail a (Pick.tail b P)).eval obj ≅
      tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (P.eval obj)) ≫
        (tensorHom (𝟙 (obj a)) (associator (obj b) (nest obj L') (obj x)).inv ≫
          (associator (obj a) (tensorObj (obj b) (nest obj L')) (obj x)).inv) :=
  whiskerRightIso (compTensorLeft _ _ _).symm _ ≪≫ α_ _ _ _

/-- What a word leaves of a pick of its target. -/
structure Pulled {x : O} {L L₂ L₂' : List O} (e : SwapWord L L₂) (P : Pick x L₂ L₂') where
  /-- The other letters of the source. -/
  rest : List O
  /-- The position in the source. -/
  pick : Pick x L rest
  /-- The word on the other letters. -/
  word : SwapWord rest L₂'
  /-- The square between the two pushes. -/
  square : BicatSquare (pick.eval obj) (P.eval obj) (e.eval obj)
    (tensorHom (word.eval obj) (𝟙 (obj x)))

/-- The square of a letter carried through an exchange from the second position. -/
def squareFst (a b : O) (L : List O) :
    BicatSquare (braiding (obj a) (tensorObj (obj b) (nest obj L)))
      ((Pick.tail b (Pick.head (x := a) L)).eval obj)
      (swapHead (obj a) (obj b) (nest obj L))
      (tensorHom (𝟙 (nest obj (b :: L))) (𝟙 (obj a))) :=
  BicatSquare.changeSides (Iso.refl _) (tensorId _ _).symm
    (swapHeadToEnd (obj a) (obj b) (nest obj L) ≪≫ (ρ_ _).symm)

/-- The square of a letter carried through an exchange from the first position. -/
def squareSnd (a b : O) (L : List O) :
    BicatSquare ((Pick.tail a (Pick.head (x := b) L)).eval obj)
      (braiding (obj b) (tensorObj (obj a) (nest obj L)))
      (swapHead (obj a) (obj b) (nest obj L))
      (tensorHom (𝟙 (nest obj (a :: L))) (𝟙 (obj b))) :=
  BicatSquare.changeSides (Iso.refl _) (tensorId _ _).symm
    (swapHeadSndToEnd (obj a) (obj b) (nest obj L) ≪≫ (ρ_ _).symm)

/-- The square of a letter carried past an exchange to the left of it. -/
def squarePast {x : O} (a b : O) {L L' : List O} (P : Pick x L L') :
    BicatSquare ((Pick.tail a (Pick.tail b P)).eval obj) ((Pick.tail b (Pick.tail a P)).eval obj)
      (swapHead (obj a) (obj b) (nest obj L))
      (tensorHom (swapHead (obj a) (obj b) (nest obj L')) (𝟙 (obj x))) :=
  (BicatSquare.changeSides (u := swapHead (obj a) (obj b) (nest obj L))
    (v := tensorHom (swapHead (obj a) (obj b) (nest obj L')) (𝟙 (obj x)))
    (P.evalTailTail obj a b).symm (P.evalTailTail obj b a).symm
    (BicatSquare.paste
      (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (P.eval obj)).symm
      (swapHeadChart (obj a) (obj b) (nest obj L') (obj x))).symm).symm

/-- A pick of the target of a word is carried back to its source. -/
def pull : ∀ {L L₂ : List O} (e : SwapWord L L₂) {x : O} {L₂' : List O} (P : Pick x L₂ L₂'),
    Pulled obj e P
  | _, _, .id _, _, _, P =>
    ⟨_, P, .id _, BicatSquare.changeSides (Iso.refl _) (tensorId _ _).symm
      (BicatSquare.idSides (P.eval obj))⟩
  | _, _, .comp e e', _, _, P =>
    let r := pull e' P
    let r' := pull e r.pick
    ⟨_, r'.pick, .comp r'.word r.word,
      BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _) (r'.square.comp r.square)⟩
  | _, _, .lift a e, _, _, .head _ =>
    ⟨_, .head _, e, braidingNat (𝟙 (obj a)) (e.eval obj)⟩
  | _, _, .lift a e, x, _, .tail _ P =>
    let r := pull e P
    ⟨_, .tail a r.pick, .lift a r.word,
      BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) r.square)
        (associatorInvNat (𝟙 (obj a)) (r.word.eval obj) (𝟙 (obj x)))⟩
  | _, _, .swap a b L, _, _, .head _ =>
    ⟨_, .tail a (.head L), .id _, squareSnd obj a b L⟩
  | _, _, .swap a b L, _, _, .tail _ (.head _) =>
    ⟨_, .head _, .id _, squareFst obj a b L⟩
  | _, _, .swap a b _, _, _, .tail _ (.tail _ (L' := L') P) =>
    ⟨_, .tail a (.tail b P), .swap a b L', squarePast obj a b P⟩

end SwapWord

end Canon.SymmetricMonoidalBicategoryData

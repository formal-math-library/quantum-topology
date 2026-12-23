import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Shifted

/-!
# Two letters slide past an elbow

Two letters in front of an elbow slide past its pair one after the other. The slide of their
exchange past the elbow agrees with these slides when the two orders differ by a move of words and
the naturality of the elbow at that exchange.

## Main definitions

* `evHeadSlideTwice`, `coevHeadSlideTwice`: two letters slide past an elbow.
* `SlideTwiceEv`, `SlideTwiceCoev`: the agreement with the slide of their exchange.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} (obj : O → M) {a b : O}

/-- The word by which `x`, then `y`, move behind a pair that is at the head. -/
@[reducible]
def slideTwiceWord (a b y x : O) (L : List O) :
    SwapWord (y :: x :: a :: b :: L) (a :: b :: y :: x :: L) :=
  .comp (.lift y (.comp (.swap x a (b :: L)) (.lift a (.swap x b L))))
    (.comp (.swap y a (b :: x :: L)) (.lift a (.swap y b (x :: L))))

/-- The word by which `y`, then `x`, move from behind a pair to its front. -/
@[reducible]
def slideTwiceBackWord (a b y x : O) (L : List O) :
    SwapWord (a :: b :: y :: x :: L) (y :: x :: a :: b :: L) :=
  .comp (.comp (.lift a (.swap b y (x :: L))) (.swap a y (b :: x :: L)))
    (.lift y (.comp (.lift a (.swap b x L)) (.swap a x (b :: L))))

/-- Two letters slide past a pair that is removed. -/
def evHeadSlideTwice (e : tensorObj (obj a) (obj b) ⟶ unit) (y x : O) (L : List O) :
    (slideTwiceWord a b y x L).eval obj ≫ evHead e (nest obj (y :: x :: L)) ≅
      tensorHom (𝟙 (obj y)) (tensorHom (𝟙 (obj x)) (evHead e (nest obj L))) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫ evHeadSlide e (obj y) (nest obj (x :: L))) ≪≫
    compTensorLeft (obj y) _ _ ≪≫
    tensorIso (Iso.refl _) (α_ _ _ _ ≪≫ evHeadSlide e (obj x) (nest obj L))

/-- Two letters slide past a pair that is inserted. -/
def coevHeadSlideTwice (c : unit ⟶ tensorObj (obj a) (obj b)) (y x : O) (L : List O) :
    coevHead c (nest obj (y :: x :: L)) ≫ (slideTwiceBackWord a b y x L).eval obj ≅
      tensorHom (𝟙 (obj y)) (tensorHom (𝟙 (obj x)) (coevHead c (nest obj L))) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevHeadShift c (obj y) (nest obj (x :: L))).symm _ ≪≫
    compTensorLeft (obj y) _ _ ≪≫
    tensorIso (Iso.refl _) (coevHeadShift c (obj x) (nest obj L)).symm

/-- The slide of an exchange past a removed pair is computed by sliding both letters. -/
def SlideTwiceEv (e : tensorObj (obj a) (obj b) ⟶ unit) : Prop :=
  ∀ (x y : O) (L : List O), ∃ m : SwapMove
      (.comp (.swap x y (a :: b :: L)) (slideTwiceWord a b y x L))
      (.comp (slideTwiceWord a b x y L) (.lift a (.lift b (.swap x y L)))),
    whiskerLeftIso _ (evHeadSlideTwice obj e y x L) ≪≫
        (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (evHead e (nest obj L))).symm =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (m.eval obj) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (evHeadNat e (swapHead (obj x) (obj y) (nest obj L))) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (evHeadSlideTwice obj e x y L) _

/-- The slide of an exchange past an inserted pair is computed by sliding both letters. -/
def SlideTwiceCoev (c : unit ⟶ tensorObj (obj a) (obj b)) : Prop :=
  ∀ (x y : O) (L : List O), ∃ m : SwapMove
      (.comp (.lift a (.lift b (.swap x y L))) (slideTwiceBackWord a b y x L))
      (.comp (slideTwiceBackWord a b x y L) (.swap x y (a :: b :: L))),
    whiskerLeftIso _ (coevHeadSlideTwice obj c y x L).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadNat c (swapHead (obj x) (obj y) (nest obj L))) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (m.eval obj) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadSlideTwice obj c x y L) _ =
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (coevHead c (nest obj L))).symm

end Canon.SymmetricMonoidalBicategoryData

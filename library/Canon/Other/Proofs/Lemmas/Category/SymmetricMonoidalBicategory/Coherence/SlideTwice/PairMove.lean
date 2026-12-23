import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairHexagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# The braid relation with a pair as a move

Two letters pass a pair and each other in the two orders. The braid relation with the pair is the
cell named by a move between the two words.

## Main definitions

* `SwapMove.pairBraid`: the move.

## Main results

* `SwapMove.pairBraid_eval`: it names the braid relation with the pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} (obj : O → M)

/-- The tensor product of an identity and a square, through the comparison of composites. -/
theorem tensor_id_left_symm_eq (x : M) {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {f : p ⟶ p'}
    {g : q ⟶ q'} (s : BicatSquare u v f g) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s).symm =
      compTensorLeft x u g ≪≫ tensorIso (Iso.refl _) s.symm ≪≫ (compTensorLeft x f v).symm := by
  ext
  simp
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
    ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
  simp

namespace SwapMove

/-- The move regrouping the words after an exchange. -/
@[reducible]
def regroup (x p : O) {A B C : List O} (u : SwapWord (x :: A) B) (t : SwapWord B C) :
    SwapMove (.comp (.comp (.swap x p A) (.lift p u)) (.lift p t))
      (.comp (.swap x p A) (.lift p (.comp u t))) :=
  .trans (.assoc _ _ _) (.whiskerLeft _ (.liftComp p u t))

/-- The move of two braid relations past a further exchange, for the first letter of the pair. -/
@[reducible]
def pairBraidHead (x y a b : O) (L : List O) :
    SwapMove
      (.comp (.comp (.swap x y (a :: b :: L))
          (.lift y (.comp (.swap x a (b :: L)) (.lift a (.swap x b L)))))
        (.swap y a (b :: x :: L)))
      (.comp (.lift x (.swap y a (b :: L)))
        (.comp (.swap x a (y :: b :: L))
          (.lift a (.comp (.swap x y (b :: L)) (.lift y (.swap x b L)))))) :=
  .trans (.whiskerRight (.symm (regroup x y _ _)) _) <|
    .trans
      (.trans (.assoc _ _ _) <| .trans (.whiskerLeft _ (.symm (.slide y a (.swap x b L)))) <|
        .trans (.symm (.assoc _ _ _)) <|
          .trans (.whiskerRight (.trans (.assoc _ _ _) (.braid x y a (b :: L))) _) (.assoc _ _ _))
      (.whiskerLeft _ (regroup x a _ _))

/-- The move of a braid relation past an exchange in front, for the last letter of the pair. -/
@[reducible]
def pairBraidTail (x y a b : O) (L : List O) :
    SwapMove
      (.comp (.comp (.swap x a (y :: b :: L))
          (.lift a (.comp (.swap x y (b :: L)) (.lift y (.swap x b L)))))
        (.lift a (.swap y b (x :: L))))
      (.comp (.lift x (.lift a (.swap y b L)))
        (.comp (.swap x a (b :: y :: L))
          (.lift a (.comp (.swap x b (y :: L)) (.lift b (.swap x y L)))))) :=
  .trans (.assoc _ _ _) <| .trans
    (.whiskerLeft _
      (.trans (.liftComp a _ _) <|
        .trans (.lift a (.trans (.assoc _ _ _) (.braid x y b L))) (.symm (.liftComp a _ _)))) <|
    .trans (.symm (.assoc _ _ _)) <|
      .trans (.whiskerRight (.slide x a (.swap y b L)) _) (.assoc _ _ _)

/-- Two letters pass a pair and each other in the two orders. -/
def pairBraid (x y a b : O) (L : List O) :
    SwapMove (.comp (.swap x y (a :: b :: L)) (slideTwiceWord a b y x L))
      (.comp (slideTwiceWord a b x y L) (.lift a (.lift b (.swap x y L)))) :=
  .trans (.symm (.assoc _ _ _)) <| .trans
    (.trans (.symm (.assoc _ _ _)) <| .trans (.whiskerRight (pairBraidHead x y a b L) _) <|
      .trans (.assoc _ _ _) <|
        .trans (.whiskerLeft _ (pairBraidTail x y a b L)) (.symm (.assoc _ _ _))) <|
    .trans (.whiskerRight (.liftComp x _ _) _) <|
      .trans (.whiskerLeft _ (.symm (regroup x a _ _))) (.symm (.assoc _ _ _))

/-- The move names the braid relation with the pair. -/
theorem pairBraid_eval (x y a b : O) (L : List O) :
    (pairBraid x y a b L).eval obj =
      SymmetricMonoidalBicategoryData.pairBraid (obj x) (obj y) (obj a) (obj b) (nest obj L) := by
  simp only [pairBraid, SymmetricMonoidalBicategoryData.pairBraid, pairBraidHead, pairBraidTail,
    regroup, SwapMove.eval, SwapWord.eval, pairExchangeHead, pairExchangeTail]
  have h := tensor_id_left_symm_eq (obj a) (braidFace (obj x) (obj y) (obj b) (nest obj L))
  simp only [braidFace, Iso.symm_symm_eq] at h ⊢
  erw [← h]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    ((α_ _ _ _ ≪≫ swapHeadBraid (obj x) (obj y) (obj b) (nest obj L)).symm) = T
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp

end SwapMove

end Canon.SymmetricMonoidalBicategoryData

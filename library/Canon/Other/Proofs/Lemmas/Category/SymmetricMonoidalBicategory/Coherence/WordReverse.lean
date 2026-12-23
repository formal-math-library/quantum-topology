import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# Words of exchanges run backwards

A word of exchanges run backwards undoes it: both composites move to empty words.
-/

namespace Canon.SymmetricMonoidalBicategoryData

universe o

variable {O : Type o}

/-- A word of exchanges run backwards. -/
@[reducible]
def SwapWord.reverse : ∀ {L L' : List O}, SwapWord L L' → SwapWord L' L
  | _, _, .id L => .id L
  | _, _, .swap x y L => .swap y x L
  | _, _, .comp e e' => .comp (SwapWord.reverse e') (SwapWord.reverse e)
  | _, _, .lift x e => .lift x (SwapWord.reverse e)

/-- A word followed by its reverse moves to the empty word. -/
def SwapMove.compReverse : ∀ {L L' : List O} (e : SwapWord L L'),
    SwapMove (.comp e e.reverse) (.id L)
  | _, _, .id L => .leftUnit _
  | _, _, .swap x y L => .involution x y L
  | _, _, .comp e e' =>
    .trans (.assoc _ _ _)
      (.trans
        (.whiskerLeft e (.trans (.symm (.assoc _ _ _))
          (.trans (.whiskerRight (SwapMove.compReverse e') _) (.leftUnit _))))
        (SwapMove.compReverse e))
  | _, _, .lift x e =>
    .trans (.liftComp x _ _) (.trans (.lift x (SwapMove.compReverse e)) (.liftId x _))

/-- The reverse of a word followed by the word moves to the empty word. -/
def SwapMove.reverseComp : ∀ {L L' : List O} (e : SwapWord L L'),
    SwapMove (.comp e.reverse e) (.id L')
  | _, _, .id L => .leftUnit _
  | _, _, .swap x y L => .involution y x L
  | _, _, .comp e e' =>
    .trans (.assoc _ _ _)
      (.trans
        (.whiskerLeft e'.reverse (.trans (.symm (.assoc _ _ _))
          (.trans (.whiskerRight (SwapMove.reverseComp e) _) (.leftUnit _))))
        (SwapMove.reverseComp e'))
  | _, _, .lift x e =>
    .trans (.liftComp x _ _) (.trans (.lift x (SwapMove.reverseComp e)) (.liftId x _))

end Canon.SymmetricMonoidalBicategoryData

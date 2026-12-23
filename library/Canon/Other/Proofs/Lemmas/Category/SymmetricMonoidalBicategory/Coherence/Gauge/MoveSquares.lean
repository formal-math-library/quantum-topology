import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairPass
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PassageTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairMove

/-!
# Squares named by moves

Squares named by moves are closed under composition, transposition and changes of their sides and
edges along moves. In particular the passages of a pair behind another are named by moves.

## Main results

* `isMoveSquare_pairBraidSquare`: the braid relation with a pair is named by a move.
* `isMoveSquare_pairPassWords`: the passage of a pair past the move of two others is named by a
  move.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

namespace IsMoveSquare

variable {L₁ L₂ L₁' L₂' : List O} {p : SwapWord L₁ L₂} {p' : SwapWord L₁' L₂'}
  {e : SwapWord L₁ L₁'} {e' : SwapWord L₂ L₂'}
  {s : BicatSquare (p.eval obj) (p'.eval obj) (e.eval obj) (e'.eval obj)}

/-- A transposed square is named by a move. -/
theorem transpose (hs : IsMoveSquare s) :
    IsMoveSquare (p := e) (p' := e') (e := p) (e' := p') s.symm := by
  obtain ⟨m, hm⟩ := hs
  exact ⟨.symm m, by simp [SwapMove.eval, hm]⟩

/-- Composition preserves squares named by moves. -/
theorem comp {L₁'' L₂'' : List O} {p'' : SwapWord L₁'' L₂''} {f : SwapWord L₁' L₁''}
    {f' : SwapWord L₂' L₂''} {t : BicatSquare (p'.eval obj) (p''.eval obj) (f.eval obj)
      (f'.eval obj)} (hs : IsMoveSquare s) (ht : IsMoveSquare t) :
    IsMoveSquare (p := p) (p' := p'') (e := .comp e f) (e' := .comp e' f')
      (BicatSquare.comp s t) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := ht
  refine ⟨.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight m _) (.trans (.assoc _ _ _)
    (.trans (.whiskerLeft _ n) (.symm (.assoc _ _ _))))), ?_⟩
  ext
  simp [SwapMove.eval, hm, hn]

/-- Changing the sides along moves preserves squares named by moves. -/
theorem changeSides {e₁ : SwapWord L₁ L₁'} {e₁' : SwapWord L₂ L₂'} (hs : IsMoveSquare s)
    {q : e.eval obj ≅ e₁.eval obj} {q' : e'.eval obj ≅ e₁'.eval obj}
    (hq : ∃ k : SwapMove e e₁, k.eval obj = q) (hq' : ∃ k : SwapMove e' e₁', k.eval obj = q') :
    IsMoveSquare (p := p) (p' := p') (e := e₁) (e' := e₁') (BicatSquare.changeSides q q' s) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨k', rfl⟩ := hq'
  refine ⟨.trans (.whiskerLeft _ (.symm k')) (.trans m (.whiskerRight k _)), ?_⟩
  ext
  simp [SwapMove.eval, hm]

/-- Changing the edges along moves preserves squares named by moves. -/
theorem changeEdges {p₁ : SwapWord L₁ L₂} {p₁' : SwapWord L₁' L₂'} (hs : IsMoveSquare s)
    {q : p.eval obj ≅ p₁.eval obj} {q' : p'.eval obj ≅ p₁'.eval obj}
    (hq : ∃ k : SwapMove p p₁, k.eval obj = q) (hq' : ∃ k : SwapMove p' p₁', k.eval obj = q') :
    IsMoveSquare (p := p₁) (p' := p₁') (e := e) (e' := e')
      (whiskerLeftIso (e.eval obj) q'.symm ≪≫ s ≪≫ whiskerRightIso q (e'.eval obj)) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨k', rfl⟩ := hq'
  refine ⟨.trans (.whiskerRight (.symm k) _) (.trans m (.whiskerLeft _ k')), ?_⟩
  ext
  simp [SwapMove.eval, hm]

end IsMoveSquare

variable (obj)

/-- The word by which a letter moves behind a pair. -/
abbrev swapPairWord (x a b : O) (L : List O) :
    SwapWord (x :: a :: b :: L) (a :: b :: x :: L) :=
  .comp (.swap x a (b :: L)) (.lift a (.swap x b L))

/-- The word by which a pair moves behind another. -/
abbrev swapPairTwiceWord (a b : O) (L : List O) :
    SwapWord (a :: b :: a :: b :: L) (a :: b :: a :: b :: L) :=
  .comp (.lift a (swapPairWord b a b L)) (swapPairWord a a b (b :: L))

/-- The braid relation with a pair is named by a move. -/
theorem isMoveSquare_pairBraidSquare (x y a b : O) (L : List O) :
    IsMoveSquare (obj := obj) (p := .lift x (swapPairWord y a b L))
      (p' := swapPairWord y a b (x :: L))
      (e := .comp (.swap x y (a :: b :: L)) (.lift y (swapPairWord x a b L)))
      (e' := .comp (swapPairWord x a b (y :: L)) (.lift a (.lift b (.swap x y L))))
      (pairBraidSquare (obj x) (obj y) (obj a) (obj b) (nest obj L)) := by
  refine ⟨.trans (.symm (.assoc _ _ _)) (.trans (.symm (SwapMove.pairBraid x y a b L))
    (.symm (.assoc _ _ _))), ?_⟩
  simp only [SwapMove.eval, SwapMove.pairBraid_eval]
  ext
  simp

/-- The squares of the moves of a pair are named by moves. -/
theorem isMoveSquare_swapPairNat (x a b : O) {L L' : List O} (e : SwapWord L L') :
    IsMoveSquare (p := swapPairWord x a b L) (p' := swapPairWord x a b L')
      (e := .lift x (.lift a (.lift b e))) (e' := .lift a (.lift b (.lift x e)))
      (swapPairNat (𝟙 (obj x)) (e.eval obj) (obj a) (obj b)) :=
  IsMoveSquare.paste (isMoveSquare_swap x a (.lift b e)) ((isMoveSquare_swap x b e).lift a)

/-- The comparison of composites behind a pair is named by a move. -/
theorem exists_eval_compTensorLeftTwice (x y : O) {L L' L'' : List O} (e : SwapWord L L')
    (e' : SwapWord L' L'') :
    ∃ k : SwapMove (.comp (.lift x (.lift y e)) (.lift x (.lift y e')))
        (.lift x (.lift y (.comp e e'))),
      k.eval obj = compTensorLeftTwice (obj x) (obj y) (e.eval obj) (e'.eval obj) :=
  ⟨.trans (.liftComp x _ _) (.lift x (.liftComp y e e')), rfl⟩

/-- The regrouping behind an exchange is named by a move. -/
theorem exists_eval_exchangeRegroup (x p : O) {A B C : List O} (u : SwapWord (x :: A) B)
    (t : SwapWord B C) :
    ∃ k : SwapMove (.comp (.comp (.swap x p A) (.lift p u)) (.lift p t))
        (.comp (.swap x p A) (.lift p (.comp u t))),
      k.eval obj = exchangeRegroup (obj x) (obj p) (u.eval obj) (t.eval obj) :=
  ⟨SwapMove.regroup x p u t, rfl⟩

/-- An identity is named by a move. -/
theorem exists_eval_refl {L L' : List O} (e : SwapWord L L') :
    ∃ k : SwapMove e e, k.eval obj = Iso.refl _ :=
  ⟨.refl e, rfl⟩

/-- The inverse of a cell named by a move is named by a move. -/
theorem exists_eval_symm {L L' : List O} {e e' : SwapWord L L'} {q : e.eval obj ≅ e'.eval obj}
    (h : ∃ k : SwapMove e e', k.eval obj = q) : ∃ k : SwapMove e' e, k.eval obj = q.symm := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨.symm k, rfl⟩

/-- A factor passes the move of the last member of a pair, by a move. -/
theorem isMoveSquare_passFirst (x a b : O) (L : List O) :
    IsMoveSquare (obj := obj) (p := .lift x (.lift a (swapPairWord b a b L)))
      (p' := .lift a (swapPairWord b a b (x :: L)))
      (e := .comp (swapPairWord x a b (a :: b :: L)) (.lift a (.lift b (swapPairWord x a b L))))
      (e' := .comp (.comp (.swap x a (a :: b :: b :: L)) (.lift a (swapPairWord x a b (b :: L))))
        (.lift a (.lift a (.lift b (.swap x b L)))))
      (BicatSquare.changeSides
        (exchangeRegroup (obj x) (obj a)
          (swapHead (obj x) (obj b) (nest obj (a :: b :: L)))
          (tensorHom (𝟙 (obj b)) (swapPair (obj x) (obj a) (obj b) (nest obj L)))).symm
        (exchangeRegroup (obj x) (obj a)
          (swapPair (obj x) (obj a) (obj b) (nest obj (b :: L)))
          (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b))
            (swapHead (obj x) (obj b) (nest obj L))))).symm
        (BicatSquare.comp
          (u := tensorHom (𝟙 (obj x)) (tensorHom (𝟙 (obj a))
            (swapPair (obj b) (obj a) (obj b) (nest obj L))))
          (f := swapHead (obj x) (obj a) (nest obj (b :: a :: b :: L)))
          (g := swapHead (obj x) (obj a) (nest obj (a :: b :: b :: L)))
          (swapHeadNat (𝟙 (obj x)) (𝟙 (obj a))
            (swapPair (obj b) (obj a) (obj b) (nest obj L))).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
            (pairBraidSquare (obj x) (obj b) (obj a) (obj b) (nest obj L))))) :=
  ((isMoveSquare_swap x a (swapPairWord b a b L)).transpose.comp
      ((isMoveSquare_pairBraidSquare obj x b a b L).lift a)).changeSides
    (exists_eval_symm obj (exists_eval_exchangeRegroup obj x a (.swap x b (a :: b :: L))
      (.lift b (swapPairWord x a b L))))
    (exists_eval_symm obj (exists_eval_exchangeRegroup obj x a (swapPairWord x a b (b :: L))
      (.lift a (.lift b (.swap x b L)))))

/-- A factor passes the move of the first member of a pair, by a move. -/
theorem isMoveSquare_passSecond (x a b : O) (L : List O) :
    IsMoveSquare (obj := obj) (p := .lift x (swapPairWord a a b (b :: L)))
      (p' := swapPairWord a a b (b :: x :: L))
      (e := .comp (.comp (.swap x a (a :: b :: b :: L)) (.lift a (swapPairWord x a b (b :: L))))
        (.lift a (.lift a (.lift b (.swap x b L)))))
      (e' := .comp (swapPairWord x a b (a :: b :: L)) (.lift a (.lift b (swapPairWord x a b L))))
      (BicatSquare.changeSides (Iso.refl _)
        (α_ _ _ _ ≪≫ whiskerLeftIso (swapPair (obj x) (obj a) (obj b) (nest obj (a :: b :: L)))
          (compTensorLeftTwice (obj a) (obj b) (swapHead (obj x) (obj a) (nest obj (b :: L)))
            (tensorHom (𝟙 (obj a)) (swapHead (obj x) (obj b) (nest obj L)))))
        (BicatSquare.comp (pairBraidSquare (obj x) (obj a) (obj a) (obj b) (nest obj (b :: L)))
          (swapPairNat (𝟙 (obj a)) (swapHead (obj x) (obj b) (nest obj L)) (obj a) (obj b)))) :=
  ((isMoveSquare_pairBraidSquare obj x a a b (b :: L)).comp
      (isMoveSquare_swapPairNat obj a a b (.swap x b L))).changeSides
    (exists_eval_refl obj _)
    (by
      obtain ⟨k, hk⟩ := exists_eval_compTensorLeftTwice obj a b (.swap x a (b :: L))
        (.lift a (.swap x b L))
      exact ⟨.trans (.assoc _ _ _) (.whiskerLeft _ k), by simp only [SwapMove.eval, hk]⟩)

/-- A pair passes the move of a pair behind another by a move. -/
theorem isMoveSquare_pairPassWords (a b : O) (L : List O) :
    IsMoveSquare (obj := obj)
      (p := .comp (.lift a (.lift b (.lift a (swapPairWord b a b L))))
        (.lift a (.lift b (swapPairWord a a b (b :: L)))))
      (p' := swapPairTwiceWord a b (a :: b :: L))
      (e := .comp
        (.lift a (.comp (swapPairWord b a b (a :: b :: L))
          (.lift a (.lift b (swapPairWord b a b L)))))
        (.comp (swapPairWord a a b (a :: b :: b :: L))
          (.lift a (.lift b (swapPairWord a a b (b :: L))))))
      (e' := .comp
        (.lift a (.comp (swapPairWord b a b (a :: b :: L))
          (.lift a (.lift b (swapPairWord b a b L)))))
        (.comp (swapPairWord a a b (a :: b :: b :: L))
          (.lift a (.lift b (swapPairWord a a b (b :: L))))))
      (pairPassWords (obj a) (obj b) (nest obj L)) :=
  (((isMoveSquare_passFirst obj b a b L).lift a).paste
      ((isMoveSquare_passSecond obj b a b L).lift a)).comp
    ((isMoveSquare_passFirst obj a a b (b :: L)).paste
      (isMoveSquare_passSecond obj a a b (b :: L)))

/-- The regrouping of a pair passing two others is named by a move. -/
theorem exists_eval_pairPassRegroup (a b : O) (L : List O) :
    ∃ k : SwapMove
        (.comp
          (.lift a (.comp (swapPairWord b a b (a :: b :: L))
            (.lift a (.lift b (swapPairWord b a b L)))))
          (.comp (swapPairWord a a b (a :: b :: b :: L))
            (.lift a (.lift b (swapPairWord a a b (b :: L))))))
        (.comp (swapPairTwiceWord a b (a :: b :: L))
          (.lift a (.lift b (swapPairTwiceWord a b L)))),
      k.eval obj = pairPassRegroup (obj a) (obj b) (nest obj L) := by
  obtain ⟨m, hm⟩ := isMoveSquare_swapPairNat obj a a b (swapPairWord b a b L)
  obtain ⟨n, hn⟩ := exists_eval_compTensorLeftTwice obj a b (.lift a (swapPairWord b a b L))
    (swapPairWord a a b (b :: L))
  refine ⟨.trans (.whiskerRight (.symm (.liftComp a _ _)) _) (.trans (.assoc _ _ _)
    (.trans (.whiskerLeft _ (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight (.symm m) _)
      (.trans (.assoc _ _ _) (.whiskerLeft _ n))))) (.symm (.assoc _ _ _)))), ?_⟩
  ext
  simp [SwapMove.eval, hm, hn]

/-- The passages of a pair past another are rearranged as their exchange by a move. -/
theorem exists_eval_passesBlockSwap (a b : O) (L : List O) :
    ∃ k : SwapMove (swapPairTwiceWord a b L) (blockSwap a b L),
      k.eval obj = passesBlockSwap (obj a) (obj b) (nest obj L) := by
  refine ⟨.trans (.whiskerRight (.symm (.liftComp a _ _)) _) (.trans (.assoc _ _ _)
    (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight (.symm (.slide a a (.swap b b L))) _) (.assoc _ _ _))))), ?_⟩
  ext
  simp only [passesBlockSwap, SwapMove.eval, Iso.symm_symm_eq]
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

end Canon.SymmetricMonoidalBicategoryData

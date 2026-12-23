import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.InvertsPaste
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.MoveSquares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairExchangeOrder
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullBlock

/-!
# The exchange of two pairs twice

The exchange of two pairs split with the left pair first is inverted by the one split with the
right pair first. The two orders differ by a slide, so the exchange of two pairs twice cancels as
a move of letters.

## Main results

* `inverts_splitLeftFirst`: the two splittings cancel each other.
* `exists_isCompatible_pairExchange`: the exchange of two pairs twice cancels by a move.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u o

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Two opposite exchanges of a pair with a product cancel. -/
theorem inverts_blockPull (x a b z : M) :
    Inverts (blockPull x a b z) (pairInsertSquare x a b z)
      (swapHeadInverse x (tensorObj a b) z).counit (swapPairInverse x a b z).counit :=
  (inverts_invertSides (pairInsertSquare x a b z) (swapHeadInverse x (tensorObj a b) z)
    (swapPairInverse x a b z)).reverse (swapHeadInverse x (tensorObj a b) z).counit
      (isZigzag_swapHeadInvolution x (tensorObj a b) z) (isZigzag_swapPairInverse x a b z)

/-- The cancellation of the passages of two pairs with the opposite passages. -/
abbrev cancelPasses (a b z : M) :
    (tensorHom (𝟙 a) (swapPair b a b z) ≫ swapPair a a b (tensorObj b z)) ≫
        pullPair a a b (tensorObj b z) ≫ tensorHom (𝟙 a) (pullPair b a b z) ≅
      𝟙 (tensorObj a (tensorObj b (tensorObj a (tensorObj b z)))) :=
  cancelIso₂
    (cancelTensorLeft a (cancelIso₂ (swapHeadInvolution b a (tensorObj b z))
      (cancelTensorLeft a (swapHeadInvolution b b z))))
    (cancelIso₂ (swapHeadInvolution a a (tensorObj b (tensorObj b z)))
      (cancelTensorLeft a (swapHeadInvolution a b (tensorObj b z))))

/-- The word by which a letter moves in front of a pair. -/
abbrev pullPairWord {O : Type o} (x a b : O) (L : List O) :
    SwapWord (a :: b :: x :: L) (x :: a :: b :: L) :=
  .comp (.lift a (.swap b x L)) (.swap a x (b :: L))

/-- The rearrangement of the two orders of splitting is named by a move. -/
theorem exists_eval_pairsSlide {O : Type o} (obj : O → M) (a b : O) (L : List O) :
    ∃ k : SwapMove (swapPairTwiceWord a b L)
        (.comp (pullPairWord a a b (b :: L)) (.lift a (pullPairWord b a b L))),
      k.eval obj = pairsSlide (obj a) (obj b) (obj a) (obj b) (nest obj L) := by
  refine ⟨.trans (.whiskerRight (.symm (.liftComp a _ _)) _) (.trans (.assoc _ _ _)
    (.trans (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight (.symm (.slide a a (.swap b b L))) _) (.trans (.assoc _ _ _)
        (.whiskerLeft _ (.liftComp a _ _)))))) (.symm (.assoc _ _ _)))), ?_⟩
  ext
  simp only [pairsSlide, SwapMove.eval, Iso.symm_symm_eq]
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Two moves of cancellation, one inside the other, give one of cancellation. -/
abbrev SwapMove.cancel₂ {O : Type o}
    {L₁ L₂ L₃ : List O} {e₁ : SwapWord L₁ L₂} {e₂ : SwapWord L₂ L₃} {f₂ : SwapWord L₃ L₂}
    {f₁ : SwapWord L₂ L₁} (k₁ : SwapMove (.comp e₁ f₁) (.id L₁))
    (k₂ : SwapMove (.comp e₂ f₂) (.id L₂)) :
    SwapMove (.comp (.comp e₁ e₂) (.comp f₂ f₁)) (.id L₁) :=
  .trans (.assoc _ _ _) (.trans (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
    (.trans (.whiskerRight k₂ _) (.leftUnit _)))) k₁)

/-- The cancellation of the passages of two pairs is named by a move. -/
theorem exists_eval_cancelPasses {O : Type o} (obj : O → M) (a b : O) (L : List O) :
    ∃ k : SwapMove (.comp (swapPairTwiceWord a b L)
        (.comp (pullPairWord a a b (b :: L)) (.lift a (pullPairWord b a b L)))) (.id _),
      k.eval obj = cancelPasses (obj a) (obj b) (nest obj L) :=
  ⟨.cancel₂
    (.trans (.liftComp a _ _) (.trans (.lift a (.cancel₂ (.involution b a (b :: L))
      (.trans (.liftComp a _ _) (.trans (.lift a (.involution b b L)) (.liftId a _)))))
      (.liftId a _)))
    (.cancel₂ (.involution a a (b :: b :: L))
      (.trans (.liftComp a _ _) (.trans (.lift a (.involution a b (b :: L))) (.liftId a _)))),
    rfl⟩

/-- The exchange of two pairs split either way first cancel each other. -/
theorem inverts_splitLeftFirst (a b z : M) :
    Inverts (splitLeftFirst a b a b z) (splitRightFirst a b a b z)
      (swapHeadInvolution (tensorObj a b) (tensorObj a b) z) (cancelPasses a b z) := by
  have h₂ := (inverts_id (𝟙 a)).tensor (inverts_invertSides (pairInsertSquare b a b z)
    (swapHeadInverse b (tensorObj a b) z) (swapPairInverse b a b z))
  have h₃ := inverts_invertSides (pairInsertSquare a a b (tensorObj b z))
    (swapHeadInverse a (tensorObj a b) (tensorObj b z)) (swapPairInverse a a b (tensorObj b z))
  have e₁ : ∀ {x y : M} {f : x ⟶ y} {g : y ⟶ x} (p : f ≫ g ≅ 𝟙 x),
      tensorCancel (λ_ (𝟙 a)) p = cancelTensorLeft a p := by
    intro x y f g p
    ext
    simp
    erw [← tensor.map₂_comp_assoc]
    simp
  have h := (inverts_blockPull (tensorObj a b) a b z).comp (s := blockPull (tensorObj a b) a b z)
    (t := BicatSquare.paste
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairInsertSquare b a b z))
      (pairInsertSquare a a b (tensorObj b z)))
    (t' := BicatSquare.paste (blockPull a a b (tensorObj b z))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (blockPull b a b z)))
    (ρ := cancelPasses a b z) ?_
  · exact h
  have k := h₂.paste h₃
  simp only [e₁] at k
  convert k using 1
  all_goals first | rfl | (ext; simp)

/-- The exchange of two pairs twice cancels as a move of letters. -/
theorem exists_isCompatible_pairExchange {O : Type o} (obj : O → M) (a b : O) :
    ∃ n : SwapMove (.comp (blockSwap a b []) (blockSwap a b [])) (.id [a, b, a, b]),
      IsCompatible
        (BicatSquare.paste (pairExchange (obj a) (obj b) unit) (pairExchange (obj a) (obj b) unit))
        (BicatSquare.id (tensorHom (𝟙 (tensorObj (obj a) (obj b)))
            (associator (obj a) (obj b) unit).hom ≫
          (associator (obj a) (obj b) (tensorObj (obj a) (tensorObj (obj b) unit))).hom))
        (swapHeadInvolution (tensorObj (obj a) (obj b)) (tensorObj (obj a) (obj b)) unit)
        (n.eval obj) := by
  let A := obj a
  let B := obj b
  obtain ⟨kσ, hσ⟩ := exists_eval_passesBlockSwap obj a b ([] : List O)
  obtain ⟨ks, hs⟩ := exists_eval_pairsSlide obj a b ([] : List O)
  obtain ⟨kκ, hκ⟩ := exists_eval_cancelPasses obj a b ([] : List O)
  let n : SwapMove (.comp (blockSwap a b []) (blockSwap a b [])) (.id [a, b, a, b]) :=
    .trans (.whiskerRight (.symm kσ) _) (.trans (.whiskerLeft _ (.trans (.symm kσ) ks)) kκ)
  have hn : n.eval obj = whiskerRightIso (passesBlockSwap A B unit).symm _ ≪≫
      whiskerLeftIso _ ((passesBlockSwap A B unit).symm ≪≫ pairsSlide A B A B unit) ≪≫
      cancelPasses A B unit := by
    simp only [n, SwapMove.eval, hσ, hs, hκ]
    rfl
  refine ⟨n, ?_⟩
  rw [hn]
  let N := associatorNatThird A B (associator A B unit).hom
  have hord := (isNatural_pairSplit_order A B A B).changeSides_eq (q := N.symm) (p := N)
  have hE : pairExchange A B unit =
      whiskerLeftIso _ ((passesBlockSwap A B unit).symm ≪≫ pairsSlide A B A B unit) ≪≫
        BicatSquare.changeSides (Iso.refl _) N.symm (splitRightFirst A B A B unit) := by
    have e : splitLeftFirst A B A B unit = whiskerLeftIso _ (pairsSlide A B A B unit) ≪≫
        BicatSquare.changeSides N N.symm (splitRightFirst A B A B unit) := by
      rw [hord]
      ext
      simp
    simp only [pairExchange]
    change whiskerLeftIso _ _ ≪≫ BicatSquare.changeSides _ _ (splitLeftFirst A B A B unit) = _
    rw [e]
    exact changeSides_whiskerLeft _ _ N _ _
  have h : IsCompatible
      (BicatSquare.paste
        (BicatSquare.changeSides N.symm (Iso.refl _) (splitLeftFirst A B A B unit))
        (BicatSquare.changeSides (Iso.refl _) N.symm (splitRightFirst A B A B unit)))
      (BicatSquare.id _) (swapHeadInvolution (tensorObj A B) (tensorObj A B) unit)
      (cancelPasses A B unit) := by
    rw [BicatSquare.paste_changeSides]
    convert IsCompatible.changeSides (inverts_splitLeftFirst A B unit) N.symm N.symm using 1
    ext; simp
  conv => arg 1; arg 2; rw [hE]
  exact isCompatible_paste_whiskerLeft h _ _

end Canon.SymmetricMonoidalBicategoryData

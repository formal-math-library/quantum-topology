import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Coherent

/-!
# The cancellation of two exchanges respects the gauges

The exchange of two pairs twice is cancelled by a move whose cell is natural in what follows the
pairs, as is the absorption of the exchange by inserted pairs. So if this cell respects the gauges
over the empty list it does over every list.

## Main definitions

* `blockSwapInvolution`: the move cancelling two exchanges of pairs.

## Main results

* `blockSwapInvolution_natural`: its cell is natural in what follows the pairs.
* `respectsGauge_blockSwapInvolution`: it respects the gauges once it does over the empty list.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- A cancellation in front of a further word. -/
abbrev SwapMove.cancelHead {L L' L'' : List O} {e : SwapWord L L'} {e' : SwapWord L' L}
    (m : SwapMove (.comp e e') (.id L)) (X : SwapWord L L'') :
    SwapMove (.comp e (.comp e' X)) X :=
  .trans (.symm (.assoc e e' X)) (.trans (.whiskerRight m X) (.leftUnit X))

/-- A cancellation with a letter put in front. -/
abbrev SwapMove.cancelLift (x : O) {L L' : List O} {e : SwapWord L L'} {e' : SwapWord L' L}
    (m : SwapMove (.comp e e') (.id L)) :
    SwapMove (.comp (.lift x e) (.lift x e')) (.id (x :: L)) :=
  .trans (.liftComp x e e') (.trans (.lift x m) (.liftId x L))

/-- The first letters of the two pairs cross, then the last ones, and the middle ones twice. -/
def blockSwapInvolution (a b : O) (L : List O) :
    SwapMove (.comp (blockSwap a b L) (blockSwap a b L)) (.id (a :: b :: a :: b :: L)) :=
  .trans (.assoc _ _ _)
    (.trans (.whiskerLeft _ (.trans (.assoc _ _ _) (.whiskerLeft _ (.assoc _ _ _))))
      (.trans
        (.whiskerLeft _ (.whiskerLeft _ (.whiskerLeft _
          (SwapMove.cancelHead (SwapMove.cancelLift a (.involution a b (b :: L))) _))))
        (.trans
          (.whiskerLeft _ (.whiskerLeft _
            (.trans (.symm (.assoc _ _ _))
              (.trans (.whiskerRight (.symm (.slide a a (.swap b b L))) _) (.assoc _ _ _)))))
          (.trans (.whiskerLeft _ (SwapMove.cancelHead (.involution a a (b :: b :: L)) _))
            (.trans
              (.whiskerLeft _ (SwapMove.cancelHead
                (SwapMove.cancelLift a (SwapMove.cancelLift a (.involution b b L))) _))
              (SwapMove.cancelLift a (.involution b a (b :: L))))))))

/-- The cell cancelling two exchanges in front of a further square. -/
theorem isCompatible_cancelHead {B : Type u} [Bicategory.{w, v} B] {x y z x' y' z' : B}
    {e : x ⟶ y} {e' : y ⟶ x} {X : x ⟶ z} {d : x' ⟶ y'} {d' : y' ⟶ x'} {Y : x' ⟶ z'} {f : x ⟶ x'}
    {g : y ⟶ y'} {h : z ⟶ z'} {s : BicatSquare e d f g} {s' : BicatSquare e' d' g f}
    {p : e ≫ e' ≅ 𝟙 x} {q : d ≫ d' ≅ 𝟙 x'}
    (hm : IsCompatible (BicatSquare.paste s s') (BicatSquare.id f) p q)
    (t : BicatSquare X Y f h) :
    IsCompatible (BicatSquare.paste s (BicatSquare.paste s' t)) t
      ((α_ e e' X).symm ≪≫ whiskerRightIso p X ≪≫ λ_ X)
      ((α_ d d' Y).symm ≪≫ whiskerRightIso q Y ≪≫ λ_ Y) :=
  (isCompatible_paste_assoc s s' t).symm.trans ((hm.pasteRight t).trans (isCompatible_id_paste t))

/-- The cell cancelling two exchanges beside a further factor. -/
theorem isCompatible_cancelLift (k : M) {x y x' y' : M} {e : x ⟶ y} {e' : y ⟶ x} {d : x' ⟶ y'}
    {d' : y' ⟶ x'} {f : x ⟶ x'} {g : y ⟶ y'} {s : BicatSquare e d f g}
    {s' : BicatSquare e' d' g f} {p : e ≫ e' ≅ 𝟙 x} {q : d ≫ d' ≅ 𝟙 x'}
    (hm : IsCompatible (BicatSquare.paste s s') (BicatSquare.id f) p q) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 k)) s)
        (BicatSquare.tensor (BicatSquare.id (𝟙 k)) s'))
      (BicatSquare.id (tensorHom (𝟙 k) f))
      (compTensorLeft k e e' ≪≫ tensorIso (Iso.refl _) p ≪≫ tensorId k x)
      (compTensorLeft k d d' ≪≫ tensorIso (Iso.refl _) q ≪≫ tensorId k x') :=
  (isCompatible_compTensorLeft (𝟙 k) s s').trans
    (((isCompatible_refl _).tensor hm).trans (isCompatible_tensor_id _ _))

variable {a b : O}

/-- The cancellation of two exchanges of pairs is natural in what follows them. -/
theorem blockSwapInvolution_natural {L L' : List O} (h : nest obj L ⟶ nest obj L') :
    IsCompatible (BicatSquare.paste (blockSwapNat obj a b h) (blockSwapNat obj a b h))
      (BicatSquare.id (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b))
        (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h)))))
      ((blockSwapInvolution a b L).eval obj) ((blockSwapInvolution a b L').eval obj) := by
  let A := BicatSquare.id (𝟙 (obj a))
  let B := BicatSquare.id (𝟙 (obj b))
  let W := swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) h
  let N₁ := BicatSquare.tensor A
    (swapHeadNat (𝟙 (obj b)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h))
  let N₂ :=
    swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (tensorHom (𝟙 (obj b)) h))
  let N₃ := BicatSquare.tensor A (BicatSquare.tensor A W)
  let N₄ := BicatSquare.tensor A
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (tensorHom (𝟙 (obj b)) h))
  let R := BicatSquare.paste N₂ (BicatSquare.paste N₃ N₄)
  have c₄₁ : IsCompatible (BicatSquare.paste N₄ N₁) (BicatSquare.id _) _ _ :=
    isCompatible_cancelLift (obj a) (swapHeadInvolution_natural _ _ _)
  have c₁₄ : IsCompatible (BicatSquare.paste N₁ N₄) (BicatSquare.id _) _ _ :=
    isCompatible_cancelLift (obj a) (swapHeadInvolution_natural _ _ _)
  have c₂₂ : IsCompatible (BicatSquare.paste N₂ N₂) (BicatSquare.id _) _ _ :=
    swapHeadInvolution_natural _ _ _
  have c₃₃ : IsCompatible (BicatSquare.paste N₃ N₃) (BicatSquare.id _) _ _ :=
    isCompatible_cancelLift (obj a)
      (isCompatible_cancelLift (obj a) (swapHeadInvolution_natural _ _ _))
  have c₃₂ : IsCompatible (BicatSquare.paste N₃ N₂) (BicatSquare.paste N₂ N₃) _ _ :=
    ((isCompatible_swapHeadNat_squares A A W).symm.symm)
  exact (isCompatible_paste_assoc N₁ R (BicatSquare.paste N₁ R)).trans
    (((((isCompatible_paste_assoc N₂ (BicatSquare.paste N₃ N₄) _).trans
        ((isCompatible_paste_assoc N₃ N₄ _).pasteLeft N₂))).pasteLeft N₁).trans
      (((((isCompatible_cancelHead c₄₁ R).pasteLeft N₃).pasteLeft N₂).pasteLeft N₁).trans
        (((((isCompatible_paste_assoc N₃ N₂ (BicatSquare.paste N₃ N₄)).symm.trans
            ((c₃₂.pasteRight _).trans
              (isCompatible_paste_assoc N₂ N₃ (BicatSquare.paste N₃ N₄)))).pasteLeft
                N₂).pasteLeft N₁).trans
          (((isCompatible_cancelHead c₂₂ (BicatSquare.paste N₃ (BicatSquare.paste N₃ N₄))).pasteLeft
              N₁).trans
            (((isCompatible_cancelHead c₃₃ N₄).pasteLeft N₁).trans c₁₄)))))

variable (c : unit ⟶ tensorObj (obj a) (obj b))

variable (a b) in
/-- Two absorptions in a row. -/
abbrev absorbTwice (L : List O) :
    coevHead c (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)) ≫
        ((blockSwap a b L).eval obj ≫ (blockSwap a b L).eval obj) ≅
      coevHead c (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)) :=
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevHeadTwiceBlockSwap obj c L) _ ≪≫
    (α_ _ _ _ ≪≫ coevHeadTwiceBlockSwap obj c L)

/-- The cancellation respects the gauges over every list once it does over the empty one. -/
theorem respectsGauge_blockSwapInvolution
    (h₀ : RespectsGauge c (p := .comp (.swap () () []) (.swap () () []))
      (q := .id [(), ()]) ((blockSwapInvolution a b []).eval obj)) (L : List Unit) :
    RespectsGauge c (p := .comp (.swap () () L) (.swap () () L)) (q := .id (() :: () :: L))
      ((blockSwapInvolution a b (pairList a b L)).eval obj) := by
  let h := pairsHom obj c L
  let N₁ := coevHeadNat c h
  let N₂ := coevHeadNat c (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h))
  let S := blockSwapNat obj a b h
  have hT := coevHeadTwiceBlockSwap_natural obj c h
  have hX : IsCompatible (BicatSquare.paste N₁ (BicatSquare.paste N₂ (BicatSquare.paste S S)))
      (BicatSquare.paste N₁ N₂) (absorbTwice a b c []) (absorbTwice a b c (pairList a b L)) :=
    ((isCompatible_paste_assoc N₂ S S).symm.pasteLeft N₁).trans
      ((isCompatible_paste_assoc N₁ (BicatSquare.paste N₂ S) S).symm.trans
        ((hT.pasteRight S).trans ((isCompatible_paste_assoc N₁ N₂ S).trans hT)))
  have hY := (((blockSwapInvolution_natural h).pasteLeft N₂).trans
    (isCompatible_paste_id N₂)).pasteLeft N₁
  simp only [IsCompatible] at hX hY
  simp only [RespectsGauge] at h₀
  have e₀ : (whiskerLeftIso (coevHead c (nest obj []))
      (whiskerLeftIso _ ((blockSwapInvolution a b []).eval obj) ≪≫ ρ_ _)).hom =
      (absorbTwice a b c []).hom := by
    simp only [pairsGauge, pairsHom, pairList, SwapWord.double] at h₀
    simp only [absorbTwice]
    generalize coevHeadTwiceBlockSwap obj c ([] : List O) = T at h₀ ⊢
    generalize (blockSwapInvolution a b ([] : List O)).eval obj = θ at h₀ ⊢
    refine whiskerLeft_injective_of_iso (λ_ (𝟙 (nest obj ([] : List O)))) ?_
    dsimp [whiskerLeftIso, whiskerRightIso] at h₀ ⊢
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) h₀) ?_) <;> bicategory
  rw [e₀] at hY
  rw [← hX, cancel_mono] at hY
  simp only [RespectsGauge, pairsGauge]
  simp only [absorbTwice] at hY
  generalize coevHeadTwiceBlockSwap obj c (pairList a b L) = T at hY ⊢
  generalize (blockSwapInvolution a b (pairList a b L)).eval obj = θ at hY ⊢
  dsimp [whiskerLeftIso, whiskerRightIso, h] at hY ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) hY) ?_) <;> bicategory

end Canon.SymmetricMonoidalBicategoryData

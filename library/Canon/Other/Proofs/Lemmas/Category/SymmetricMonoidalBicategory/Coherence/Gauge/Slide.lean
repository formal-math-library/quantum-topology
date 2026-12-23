import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Closure

/-!
# The slide respects the gauges

The exchange of two pairs has a square in what follows them, named by a move of slides. The
absorption of that exchange by two inserted pairs is natural along it, so the doubled slide
respects the gauges.

## Main results

* `coevHeadTwiceBlockSwap_natural`: the absorption of an exchange of pairs is natural.
* `exists_respectsGauge_slide`: a move between the doubled sides of a slide respects the gauges.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- A square between the exchanges of two words is named by a move when a move evaluates to it. -/
def IsMoveSquare {L₁ L₂ L₁' L₂' : List O} {p : SwapWord L₁ L₂} {p' : SwapWord L₁' L₂'}
    {e : SwapWord L₁ L₁'} {e' : SwapWord L₂ L₂'}
    (s : BicatSquare (p.eval obj) (p'.eval obj) (e.eval obj) (e'.eval obj)) : Prop :=
  ∃ m : SwapMove (.comp p e') (.comp e p'), m.eval obj = s.symm

/-- The slide names the square of an exchange. -/
theorem isMoveSquare_swap (x y : O) {L L' : List O} (e : SwapWord L L') :
    IsMoveSquare (p := .swap x y L) (p' := .swap x y L') (e := .lift x (.lift y e))
      (e' := .lift y (.lift x e)) (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (e.eval obj)) :=
  ⟨.slide x y e, rfl⟩

/-- Pasting preserves squares named by moves. -/
theorem IsMoveSquare.paste {L₁ L₂ L₃ L₁' L₂' L₃' : List O} {p : SwapWord L₁ L₂}
    {q : SwapWord L₂ L₃} {p' : SwapWord L₁' L₂'} {q' : SwapWord L₂' L₃'} {e₁ : SwapWord L₁ L₁'}
    {e₂ : SwapWord L₂ L₂'} {e₃ : SwapWord L₃ L₃'}
    {s : BicatSquare (p.eval obj) (p'.eval obj) (e₁.eval obj) (e₂.eval obj)}
    {t : BicatSquare (q.eval obj) (q'.eval obj) (e₂.eval obj) (e₃.eval obj)}
    (hs : IsMoveSquare (e := e₁) (e' := e₂) s) (ht : IsMoveSquare (e := e₂) (e' := e₃) t) :
    IsMoveSquare (p := .comp p q) (p' := .comp p' q') (e := e₁) (e' := e₃)
      (BicatSquare.paste s t) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := ht
  refine ⟨.trans (.assoc _ _ _) (.trans (.whiskerLeft _ n) (.trans (.symm (.assoc _ _ _))
    (.trans (.whiskerRight m _) (.assoc _ _ _)))), ?_⟩
  ext
  simp [SwapMove.eval, hm, hn]

/-- Putting a letter in front preserves squares named by moves. -/
theorem IsMoveSquare.lift (x : O) {L₁ L₂ L₁' L₂' : List O} {p : SwapWord L₁ L₂}
    {p' : SwapWord L₁' L₂'} {e : SwapWord L₁ L₁'} {e' : SwapWord L₂ L₂'}
    {s : BicatSquare (p.eval obj) (p'.eval obj) (e.eval obj) (e'.eval obj)}
    (hs : IsMoveSquare s) :
    IsMoveSquare (p := .lift x p) (p' := .lift x p') (e := .lift x e) (e' := .lift x e')
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) s) := by
  obtain ⟨m, hm⟩ := hs
  refine ⟨.trans (.liftComp x _ _) (.trans (.lift x m) (.symm (.liftComp x _ _))), ?_⟩
  ext
  simp only [SwapMove.eval, hm, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Iso.symm_inv]
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
    ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
  simp [unitors_equal]

variable (obj) {a b : O}

/-- The square of the exchange of two pairs in what follows them. -/
abbrev blockSwapNat (a b : O) {L L' : List O} (h : nest obj L ⟶ nest obj L') :
    BicatSquare ((blockSwap a b L).eval obj) ((blockSwap a b L').eval obj)
      (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b))
        (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h))))
      (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b))
        (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h)))) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
      (swapHeadNat (𝟙 (obj b)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h)))
    (BicatSquare.paste
      (swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (tensorHom (𝟙 (obj b)) h)))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
            (swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) h)))
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
          (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (tensorHom (𝟙 (obj b)) h)))))

variable (a b) in
/-- The square of the exchange of two pairs over a word is named by a move. -/
theorem isMoveSquare_blockSwap {L L' : List O} (e : SwapWord L L') :
    IsMoveSquare (p := blockSwap a b L) (p' := blockSwap a b L')
      (e := .lift a (.lift b (.lift a (.lift b e)))) (e' := .lift a (.lift b (.lift a (.lift b e))))
      (blockSwapNat obj a b (e.eval obj)) := by
  have h₁ := (isMoveSquare_swap (obj := obj) b a (.lift b e)).lift a
  have h₂ := isMoveSquare_swap (obj := obj) a a (.lift b (.lift b e))
  have h₃ := ((isMoveSquare_swap (obj := obj) b b e).lift a).lift a
  have h₄ := (isMoveSquare_swap (obj := obj) a b (.lift b e)).lift a
  have h := h₁.paste (h₂.paste (h₃.paste h₄))
  exact h

variable (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The interchange of an inserted pair commutes with squares. -/
theorem isCompatible_coevHeadNat_squares {x x' y y' : M} {u : x ⟶ y} {v : x' ⟶ y'} {f : x ⟶ x'}
    {g : y ⟶ y'} (s : BicatSquare u v f g) :
    IsCompatible (BicatSquare.paste s (coevHeadNat c g))
      (BicatSquare.paste (coevHeadNat c f)
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj b))) s)))
      (coevHeadNat c u) (coevHeadNat c v) := by
  apply IsNatural.isCompatible_paste
  have h := coevHeadNat_natural c s.hom
  rw [coevHeadNat_comp, coevHeadNat_comp] at h
  convert (isNatural_changeSides _ _ _).trans
    (h.trans (isNatural_changeSides _ _ _).inv_cells) using 1
  · simp
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
    simp [unitors_equal]
    congr 2
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
    simp

/-- The absorption of an exchange of pairs is natural in what follows them. -/
theorem coevHeadTwiceBlockSwap_natural {L L' : List O} (h : nest obj L ⟶ nest obj L') :
    IsCompatible
      (BicatSquare.paste (coevHeadNat c h)
        (BicatSquare.paste (coevHeadNat c (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h)))
          (blockSwapNat obj a b h)))
      (BicatSquare.paste (coevHeadNat c h)
        (coevHeadNat c (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h))))
      (coevHeadTwiceBlockSwap obj c L) (coevHeadTwiceBlockSwap obj c L') := by
  let A := BicatSquare.id (𝟙 (obj a))
  let B := BicatSquare.id (𝟙 (obj b))
  let K := coevHeadNat c h
  let N₁ := BicatSquare.tensor A
    (swapHeadNat (𝟙 (obj b)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h))
  let N₄ := BicatSquare.tensor A
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (tensorHom (𝟙 (obj b)) h))
  let K₂ := BicatSquare.tensor A (BicatSquare.tensor B K)
  let W := swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) h
  let W' := BicatSquare.tensor A W
  let Q := BicatSquare.paste
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (tensorHom (𝟙 (obj b)) h))) N₄
  refine (((isCompatible_paste_assoc K (coevHeadNat c (tensorHom (𝟙 (obj a))
        (tensorHom (𝟙 (obj b)) h))) (blockSwapNat obj a b h)).symm.trans
      (((isCompatible_coevHeadNat_squares obj c K).pasteRight (blockSwapNat obj a b h)).trans
        (IsCompatible.trans ?_
          ((((isCompatible_swapHeadNat_squares A A W).symm.pasteRight N₄).pasteLeft
              (BicatSquare.paste K (BicatSquare.paste K₂ N₁))).trans
            (IsCompatible.trans ?_
              (((((isCompatible_comp₃TensorLeft (𝟙 (obj a)) (BicatSquare.tensor B K)
                      (swapHeadNat (𝟙 (obj b)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h)) W').trans
                    ((isCompatible_refl A).tensor
                      (coevHeadSlide_natural c (𝟙 (obj b)) h))).pasteRight Q).pasteLeft K).trans
                (IsCompatible.trans ?_
                  ((coevHeadSlide_natural c (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) h)).pasteLeft
                      K)))))))) :)
  all_goals
    try dsimp only [A, B, K, N₁, N₄, K₂, W, W', Q, blockSwapNat]
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

/-- An absorption natural along squares commutes with absorbing what follows. -/
theorem absorb_natural {B : Type u} [Bicategory.{w, v} B] {x y y' m m' n n' : B} {P : x ⟶ y}
    {P' : x ⟶ y'} {u₁ : y ⟶ m} {u₁' : y' ⟶ m'} {u₂ : m ⟶ n} {u₂' : m' ⟶ n'} {F : n ⟶ n}
    {F' : n' ⟶ n'} {h : y ⟶ y'} {hm : m ⟶ m'} {hn : n ⟶ n'} {τ : u₁ ≫ u₂ ≫ F ≅ u₁ ≫ u₂}
    {τ' : u₁' ≫ u₂' ≫ F' ≅ u₁' ≫ u₂'} (s₁ : BicatSquare u₁ u₁' h hm)
    (s₂ : BicatSquare u₂ u₂' hm hn) (S : BicatSquare F F' hn hn) (p : P ≫ h ≅ P')
    (H : IsCompatible (BicatSquare.paste s₁ (BicatSquare.paste s₂ S)) (BicatSquare.paste s₁ s₂)
      τ τ') :
    ((P ≫ u₁) ≫ u₂) ◁ S.inv ≫ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (P ≫ u₁) s₂.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P s₁.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso p u₁') u₂') F' ≪≫
        (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P' τ' ≪≫ (α_ _ _ _).symm)).hom =
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P τ ≪≫ (α_ _ _ _).symm) hn ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso (P ≫ u₁) s₂.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P s₁.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso p u₁') u₂')).hom := by
  simp only [IsCompatible] at H
  have H' : τ.hom ▷ hn ≫ (BicatSquare.paste s₁ s₂).inv =
      (BicatSquare.paste s₁ (BicatSquare.paste s₂ S)).inv ≫ h ◁ τ'.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← H, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp [whiskerLeftIso, whiskerRightIso] at H' ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (τ.hom ▷ hn ≫ ((α_ (u₁) u₂ hn).hom ≫ u₁ ◁ s₂.inv ≫ (α_ u₁ hm u₂').inv ≫
          s₁.inv ▷ u₂' ≫ (α_ h u₁' u₂').hom)) ⊗≫ p.hom ▷ (u₁' ≫ u₂') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ u₁ ◁ u₂ ◁ S.inv ⊗≫ P ◁ u₁ ◁ s₂.inv ▷ F' ⊗≫ P ◁ s₁.inv ▷ (u₂' ≫ F') ⊗≫
          ((P ≫ h) ◁ τ'.hom ≫ p.hom ▷ (u₁' ≫ u₂')) ⊗≫ 𝟙 _ := by
      simp only [Category.assoc] at H' ⊢
      rw [H']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A move between the two sides of a doubled slide respects the gauges. -/
theorem exists_respectsGauge_slide {L L' : List Unit} (e : SwapWord L L') :
    ∃ n : SwapMove
        ((SwapWord.comp (.swap () () L) (.lift () (.lift () e))).double a b)
        ((SwapWord.comp (.lift () (.lift () e)) (.swap () () L')).double a b),
      RespectsGauge c (p := .comp (.swap () () L) (.lift () (.lift () e)))
        (q := .comp (.lift () (.lift () e)) (.swap () () L')) (n.eval obj) := by
  obtain ⟨n, hn⟩ := isMoveSquare_blockSwap obj a b (e.double a b)
  refine ⟨n, ?_⟩
  simp only [RespectsGauge, hn, Iso.symm_hom]
  exact absorb_natural (coevHeadNat c ((e.double a b).eval obj))
    (coevHeadNat c (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) ((e.double a b).eval obj))))
    (blockSwapNat obj a b ((e.double a b).eval obj)) (pairsGauge obj c e)
    (coevHeadTwiceBlockSwap_natural obj c ((e.double a b).eval obj))

end Canon.SymmetricMonoidalBicategoryData

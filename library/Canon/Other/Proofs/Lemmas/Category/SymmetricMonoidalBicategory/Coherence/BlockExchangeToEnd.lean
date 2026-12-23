import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# An exchange with a pair followed by a braiding

Two exchanges of a factor with the members of a pair, followed by its braiding with what remains,
make up one braiding with the product of all three, by two hexagonators. The exchange with the
product of the pair gives the same cell: this is the equation (SM3.i), carried past the
bracketings.

## Main results

* `twiceExchangeHex`, `blockExchangeHex`: the two cells to one braiding.
* `blockExchange_hex`: they agree along the exchange with a pair.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace BicatSquare

/-- The image of a square pasted with a 2-cell between composites behind it. -/
theorem map₂_square_whisker {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C]
    (F : B ⥤ᵖ C) {p₀ p₁ p₂ p₃ q₁ q₂ : B} {f : p₀ ⟶ p₁} {g : p₁ ⟶ p₂} {u : p₀ ⟶ q₁}
    {s : q₁ ⟶ p₂} {X : p₂ ⟶ p₃} {Q : q₁ ⟶ q₂} {L : q₂ ⟶ p₃} (t : f ≫ g ≅ u ≫ s)
    (H : s ≫ X ≅ Q ≫ L) {R : f ≫ g ≫ X ⟶ u ≫ Q ≫ L}
    (hR : t.hom ▷ X ≫ (α_ u s X).hom ≫ u ◁ H.hom = (α_ f g X).hom ≫ R) :
    ((F.mapComp f g).inv ≫ F.map₂ t.hom ≫ (F.mapComp u s).hom) ▷ F.map X ≫ (α_ _ _ _).hom ≫
        F.map u ◁ ((F.mapComp s X).inv ≫ F.map₂ H.hom ≫ (F.mapComp Q L).hom) =
      (α_ _ _ _).hom ≫ F.map f ◁ (F.mapComp g X).inv ≫ (F.mapComp f (g ≫ X)).inv ≫ F.map₂ R ≫
        (F.mapComp u (Q ≫ L)).hom ≫ F.map u ◁ (F.mapComp Q L).hom := by
  rw [show R = (α_ f g X).inv ≫ t.hom ▷ X ≫ (α_ u s X).hom ≫ u ◁ H.hom by
    rw [hR, Iso.inv_hom_id_assoc]]
  simp [BicatSquare.map₂_associator_inv]

/-- The image of a 2-cell conjugated by a cancellation in front. -/
theorem map₂_whisker_cancel {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C]
    (F : B ⥤ᵖ C) {p₀ p₁ p₂ p₃ p₄ q₁ : B} {e : p₀ ⟶ p₁} {e' : p₁ ⟶ p₀} (ε : e ≫ e' ≅ 𝟙 p₀)
    {f : p₁ ⟶ p₂} {g : p₂ ⟶ p₃} {h : p₃ ⟶ p₄} {u : p₀ ⟶ q₁} {k : q₁ ⟶ p₄}
    (R : e' ≫ u ≫ k ≅ f ≫ g ≫ h) :
    ((F.map e ◁ (F.mapComp f g).inv ≫ (F.mapComp e (f ≫ g)).inv) ▷ F.map h ≫
        (F.mapComp (e ≫ f ≫ g) h).inv ≫
        F.map₂ ((α_ e (f ≫ g) h).hom ≫ e ◁ ((α_ f g h).hom ≫ R.inv) ≫ (α_ e e' (u ≫ k)).inv ≫
          ε.hom ▷ (u ≫ k) ≫ (λ_ (u ≫ k)).hom) ≫ (F.mapComp u k).hom) =
      𝟙 _ ⊗≫ F.map e ◁ (F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv ≫
          F.map₂ R.inv ≫ (F.mapComp e' (u ≫ k)).hom ≫ F.map e' ◁ (F.mapComp u k).hom) ⊗≫
        ((F.mapComp e e').inv ≫ F.map₂ ε.hom ≫ (F.mapId p₀).hom) ▷ (F.map u ≫ F.map k) ⊗≫
        𝟙 _ := by
  simp [BicatSquare.map₂_associator_inv, bicategoricalComp]
  simp [← whisker_exchange_assoc]
  rw [whisker_exchange_assoc]
  simp

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory

/-- An equation of pastings passes to the pastings with three sides inverted. -/
theorem hexagon_pasting {B : Type u} [Bicategory.{w, v} B]
    {n₀ m₀ n₁ q₀ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ : B}
    {f' : n₀ ⟶ m₀} {f : m₀ ⟶ n₀} (ci : f' ≫ f ≅ 𝟙 n₀) (ci' : 𝟙 m₀ ≅ f ≫ f')
    {A₂ : n₀ ⟶ n₁} {A₂' : n₁ ⟶ n₀} (η₂ : 𝟙 n₀ ≅ A₂ ≫ A₂') (ε₂ : A₂' ≫ A₂ ≅ 𝟙 n₁)
    {K : n₁ ⟶ q₀} {K' : q₀ ⟶ n₁} (ηK : 𝟙 n₁ ≅ K ≫ K') (εK : K' ≫ K ≅ 𝟙 q₀)
    {A₃ : m₀ ⟶ n₂} {A₄ : n₂ ⟶ q₀} {A₄' : q₀ ⟶ n₂} (η₄ : 𝟙 n₂ ≅ A₄ ≫ A₄')
    (ε₄ : A₄' ≫ A₄ ≅ 𝟙 q₀) (π₁ : f ≫ A₂ ≫ K ≅ A₃ ≫ A₄)
    {βa : n₂ ⟶ n₃} {A₅ : n₃ ⟶ n₄} {Bn : m₀ ⟶ n₅} {A₆ : n₅ ⟶ n₃}
    (first : Bn ≫ A₆ ≅ A₃ ≫ βa)
    {g : n₅ ⟶ n₆} {A₇ : n₆ ⟶ n₇} {L₁ : n₇ ⟶ n₄} (π₂ : g ≫ A₇ ≫ L₁ ≅ A₆ ≫ A₅)
    {Mb : n₆ ⟶ n₈} {A₈ : n₈ ⟶ n₉} {Nb : n₇ ⟶ n₉} (second : Mb ≫ A₈ ≅ A₇ ≫ Nb)
    {L₂ : n₉ ⟶ n₁₀} {S₂ : n₄ ⟶ n₁₀} (tt : Nb ≫ L₂ ≅ L₁ ≫ S₂)
    {X : n₁₀ ⟶ n₁₁} {Q : n₄ ⟶ n₁₂} {L₃ : n₁₂ ⟶ n₁₁} (H₂ : S₂ ≫ X ≅ Q ≫ L₃)
    (r₂ : Nb ≫ L₂ ≫ X ≅ L₁ ≫ Q ≫ L₃)
    (hr₂ : tt.hom ▷ X ≫ (α_ L₁ S₂ X).hom ≫ L₁ ◁ H₂.hom = (α_ Nb L₂ X).hom ≫ r₂.hom)
    {β₀ : q₀ ⟶ n₁₃} {A₉ : n₁₃ ⟶ n₁₂} (R₁ : A₄ ≫ β₀ ≫ A₉ ≅ βa ≫ A₅ ≫ Q)
    {pB : n₀ ⟶ n₁₄} {P₅ : n₁₄ ⟶ n₈} {A₁₀ : n₁₄ ⟶ n₁₅} {A₁₁ : n₁₅ ⟶ n₁₀}
    (π₃ : P₅ ≫ A₈ ≫ L₂ ≅ A₁₀ ≫ A₁₁)
    (r₃ : f ≫ pB ≫ P₅ ≅ Bn ≫ g ≫ Mb)
    {WX : n₁₅ ⟶ n₁₆} {A₁₂ : n₁₆ ⟶ n₁₁} (third : WX ≫ A₁₂ ≅ A₁₁ ≫ X)
    {βW : n₁ ⟶ n₁₇} {A₁₃ : n₁₇ ⟶ n₁₆} (R₄ : A₂ ≫ βW ≫ A₁₃ ≅ pB ≫ A₁₀ ≫ WX)
    {Kx : n₁₇ ⟶ n₁₃} (π₄ : Kx ≫ A₉ ≫ L₃ ≅ A₁₃ ≫ A₁₂) (bn : K ≫ β₀ ≅ βW ≫ Kx)
    (z₂ : η₂.inv ▷ A₂ ≫ (λ_ A₂).hom = (α_ A₂ A₂' A₂).hom ≫ A₂ ◁ ε₂.hom ≫ (ρ_ A₂).hom)
    (zK : ηK.inv ▷ K ≫ (λ_ K).hom = (α_ K K' K).hom ≫ K ◁ εK.hom ≫ (ρ_ K).hom)
    (z₄ : η₄.inv ▷ A₄ ≫ (λ_ A₄).hom = (α_ A₄ A₄' A₄).hom ≫ A₄ ◁ ε₄.hom ≫ (ρ_ A₄).hom)
    (sm : 𝟙 _ ⊗≫ f ◁ A₂ ◁ βW ◁ π₄.inv ⊗≫ f ◁ A₂ ◁ bn.inv ▷ (A₉ ≫ L₃) ⊗≫
        π₁.hom ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ A₃ ◁ R₁.hom ▷ L₃ ⊗≫ first.inv ▷ (A₅ ≫ Q ≫ L₃) ⊗≫
        Bn ◁ π₂.inv ▷ (Q ≫ L₃) ⊗≫ 𝟙 (Bn ≫ g ≫ A₇ ≫ L₁ ≫ Q ≫ L₃) =
      𝟙 (f ≫ A₂ ≫ βW ≫ A₁₃ ≫ A₁₂) ⊗≫ f ◁ R₄.hom ▷ A₁₂ ⊗≫ f ◁ pB ◁ A₁₀ ◁ third.hom ⊗≫
        f ◁ pB ◁ π₃.inv ▷ X ⊗≫ r₃.hom ▷ (A₈ ≫ L₂ ≫ X) ⊗≫
        Bn ◁ g ◁ second.hom ▷ (L₂ ≫ X) ⊗≫ Bn ◁ g ◁ A₇ ◁ r₂.hom ⊗≫ 𝟙 _) :
    𝟙 (((f' ≫ Bn ≫ g) ≫ Mb) ≫ A₈ ≫ L₂ ≫ X) ⊗≫ f' ◁ r₃.inv ▷ (A₈ ≫ L₂ ≫ X) ⊗≫
        ci.hom ▷ (pB ≫ P₅ ≫ A₈ ≫ L₂ ≫ X) ⊗≫
        pB ◁ π₃.hom ▷ X ⊗≫ η₂.hom ▷ (pB ≫ A₁₀ ≫ A₁₁ ≫ X) ⊗≫
        A₂ ◁ ηK.hom ▷ (A₂' ≫ pB ≫ A₁₀ ≫ A₁₁ ≫ X) ⊗≫
        A₂ ◁ K ◁ K' ◁ A₂' ◁ pB ◁ A₁₀ ◁ third.inv ⊗≫
        A₂ ◁ K ◁ K' ◁ A₂' ◁ R₄.inv ▷ A₁₂ ⊗≫ A₂ ◁ K ◁ K' ◁ ε₂.hom ▷ (βW ≫ A₁₃ ≫ A₁₂) ⊗≫
        A₂ ◁ K ◁ K' ◁ βW ◁ π₄.inv ⊗≫ A₂ ◁ K ◁ K' ◁ bn.inv ▷ (A₉ ≫ L₃) ⊗≫
        A₂ ◁ K ◁ εK.hom ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) =
      𝟙 (((f' ≫ Bn ≫ g) ≫ Mb) ≫ A₈ ≫ L₂ ≫ X) ⊗≫
        (BicatSquare.comp
            (BicatSquare.comp
              (BicatSquare.invert (u := A₃) (v := A₂ ≫ K) (f := f) (g := A₄) π₁ ⟨ci', ci⟩ ⟨η₄, ε₄⟩)
              (BicatSquare.comp (u := A₃) (v := A₆) (w := A₇ ≫ L₁) (f := Bn) (f' := g) (g := βa)
                (g' := A₅) first π₂))
            (BicatSquare.paste (u := A₇) (v := A₈) (u' := L₁) (v' := L₂) (f := Mb) (g := Nb)
              (h := S₂) second tt)).hom ▷ X ⊗≫
        A₂ ◁ K ◁ A₄' ◁ βa ◁ A₅ ◁ H₂.hom ⊗≫ A₂ ◁ K ◁ A₄' ◁ R₁.inv ▷ L₃ ⊗≫
        A₂ ◁ K ◁ ε₄.hom ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) := by
  have zK' : ηK.hom ▷ K ≫ (α_ K K' K).hom ≫ K ◁ εK.hom ≫ (ρ_ K).hom = (λ_ K).hom := by
    rw [← zK, hom_inv_whiskerRight_assoc]
  have z₂' : η₂.hom ▷ A₂ ≫ (α_ A₂ A₂' A₂).hom ≫ A₂ ◁ ε₂.hom ≫ (ρ_ A₂).hom = (λ_ A₂).hom := by
    rw [← z₂, hom_inv_whiskerRight_assoc]
  have z₄' : η₄.hom ▷ A₄ ≫ (α_ A₄ A₄' A₄).hom ≫ A₄ ◁ ε₄.hom ≫ (ρ_ A₄).hom = (λ_ A₄).hom := by
    rw [← z₄, hom_inv_whiskerRight_assoc]
  let E := Iso.refl (f ≫ A₂ ≫ βW ≫ A₁₃ ≫ A₁₂) ≪⊗≫ whiskerLeftIso f (whiskerRightIso R₄ A₁₂)
    ≪⊗≫ whiskerLeftIso (f ≫ pB ≫ A₁₀) third
    ≪⊗≫ whiskerLeftIso (f ≫ pB) (whiskerRightIso π₃.symm X)
    ≪⊗≫ whiskerRightIso r₃ (A₈ ≫ L₂ ≫ X) ≪⊗≫ Iso.refl (Bn ≫ g ≫ Mb ≫ A₈ ≫ L₂ ≫ X)
  let T := Iso.refl (Bn ≫ g ≫ Mb ≫ A₈ ≫ L₂ ≫ X)
    ≪⊗≫ whiskerLeftIso (Bn ≫ g) (whiskerRightIso second (L₂ ≫ X))
    ≪⊗≫ whiskerLeftIso (Bn ≫ g ≫ A₇) r₂ ≪⊗≫ Iso.refl (Bn ≫ g ≫ A₇ ≫ L₁ ≫ Q ≫ L₃)
  let U := Iso.refl (f ≫ A₂ ≫ βW ≫ A₁₃ ≫ A₁₂) ≪⊗≫ whiskerLeftIso (f ≫ A₂ ≫ βW) π₄.symm
    ≪⊗≫ whiskerLeftIso (f ≫ A₂) (whiskerRightIso bn.symm (A₉ ≫ L₃))
    ≪⊗≫ Iso.refl (f ≫ A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃)
  let V := Iso.refl (f ≫ A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) ≪⊗≫ whiskerRightIso π₁ (β₀ ≫ A₉ ≫ L₃)
    ≪⊗≫ whiskerLeftIso A₃ (whiskerRightIso R₁ L₃)
    ≪⊗≫ whiskerRightIso first.symm (A₅ ≫ Q ≫ L₃)
    ≪⊗≫ whiskerLeftIso Bn (whiskerRightIso π₂.symm (Q ≫ L₃))
    ≪⊗≫ Iso.refl (Bn ≫ g ≫ A₇ ≫ L₁ ≫ Q ≫ L₃)
  have hUV : E.hom ≫ T.hom = U.hom ≫ V.hom := by
    dsimp [E, T, U, V, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
      BicategoricalCoherence.iso]
    calc
      _ = _ := by bicategory
      _ = _ := sm.symm
      _ = _ := by bicategory
  have hZ : E.inv ≫ U.hom = T.hom ≫ V.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hUV]
  calc
    _ = 𝟙 _ ⊗≫ f' ◁ r₃.inv ▷ (A₈ ≫ L₂ ≫ X) ⊗≫ ci.hom ▷ (pB ≫ P₅ ≫ A₈ ≫ L₂ ≫ X) ⊗≫
          pB ◁ π₃.hom ▷ X ⊗≫ η₂.hom ▷ (pB ≫ A₁₀ ≫ A₁₁ ≫ X) ⊗≫
          A₂ ◁ (ηK.hom ▷ (A₂' ≫ pB ≫ A₁₀ ≫ A₁₁ ≫ X) ≫
            (K ≫ K') ◁ (𝟙 _ ⊗≫ A₂' ◁ pB ◁ A₁₀ ◁ third.inv ⊗≫ A₂' ◁ R₄.inv ▷ A₁₂ ⊗≫
              ε₂.hom ▷ (βW ≫ A₁₃ ≫ A₁₂) ⊗≫ βW ◁ π₄.inv ⊗≫ bn.inv ▷ (A₉ ≫ L₃) ⊗≫
              𝟙 (K ≫ β₀ ≫ A₉ ≫ L₃))) ⊗≫
          A₂ ◁ K ◁ εK.hom ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ r₃.inv ▷ (A₈ ≫ L₂ ≫ X) ⊗≫ ci.hom ▷ (pB ≫ P₅ ≫ A₈ ≫ L₂ ≫ X) ⊗≫
          pB ◁ π₃.hom ▷ X ⊗≫
          (η₂.hom ▷ (pB ≫ A₁₀ ≫ A₁₁ ≫ X) ≫
            (A₂ ≫ A₂') ◁ (𝟙 _ ⊗≫ pB ◁ A₁₀ ◁ third.inv ⊗≫ R₄.inv ▷ A₁₂ ⊗≫
              𝟙 (A₂ ≫ βW ≫ A₁₃ ≫ A₁₂))) ⊗≫
          A₂ ◁ ε₂.hom ▷ (βW ≫ A₁₃ ≫ A₁₂) ⊗≫ A₂ ◁ βW ◁ π₄.inv ⊗≫
          A₂ ◁ bn.inv ▷ (A₉ ≫ L₃) ⊗≫
          A₂ ◁ (ηK.hom ▷ K ≫ (α_ K K' K).hom ≫ K ◁ εK.hom ≫ (ρ_ K).hom) ▷ (β₀ ≫ A₉ ≫ L₃)
            ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ r₃.inv ▷ (A₈ ≫ L₂ ≫ X) ⊗≫ ci.hom ▷ (pB ≫ P₅ ≫ A₈ ≫ L₂ ≫ X) ⊗≫
          pB ◁ π₃.hom ▷ X ⊗≫ pB ◁ A₁₀ ◁ third.inv ⊗≫ R₄.inv ▷ A₁₂ ⊗≫
          (η₂.hom ▷ A₂ ≫ (α_ A₂ A₂' A₂).hom ≫ A₂ ◁ ε₂.hom ≫ (ρ_ A₂).hom) ▷
            (βW ≫ A₁₃ ≫ A₁₂) ⊗≫
          A₂ ◁ βW ◁ π₄.inv ⊗≫ A₂ ◁ bn.inv ▷ (A₉ ≫ L₃) ⊗≫ 𝟙 _ := by
      rw [zK', ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ r₃.inv ▷ (A₈ ≫ L₂ ≫ X) ⊗≫
          (ci.hom ▷ (pB ≫ P₅ ≫ A₈ ≫ L₂ ≫ X) ≫
            𝟙 n₀ ◁ (𝟙 _ ⊗≫ pB ◁ π₃.hom ▷ X ⊗≫ pB ◁ A₁₀ ◁ third.inv ⊗≫ R₄.inv ▷ A₁₂ ⊗≫
              A₂ ◁ βW ◁ π₄.inv ⊗≫ A₂ ◁ bn.inv ▷ (A₉ ≫ L₃) ⊗≫
              𝟙 (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃))) ⊗≫ 𝟙 _ := by rw [z₂']; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ (E.inv ≫ U.hom) ⊗≫ ci.hom ▷ (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      dsimp [E, U, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
        BicategoricalCoherence.iso]
      bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ (T.hom ≫ V.inv) ⊗≫ ci.hom ▷ (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 _ := by
      rw [hZ]
    _ = 𝟙 _ ⊗≫ f' ◁ Bn ◁ g ◁ second.hom ▷ (L₂ ≫ X) ⊗≫
          f' ◁ Bn ◁ g ◁ A₇ ◁ (tt.hom ▷ X ≫ (α_ L₁ S₂ X).hom ≫ L₁ ◁ H₂.hom) ⊗≫
          f' ◁ Bn ◁ π₂.hom ▷ (Q ≫ L₃) ⊗≫ f' ◁ first.hom ▷ (A₅ ≫ Q ≫ L₃) ⊗≫
          f' ◁ A₃ ◁ R₁.inv ▷ L₃ ⊗≫
          f' ◁ A₃ ◁ (η₄.hom ▷ A₄ ≫ (α_ A₄ A₄' A₄).hom ≫ A₄ ◁ ε₄.hom ≫ (ρ_ A₄).hom) ▷
            (β₀ ≫ A₉ ≫ L₃) ⊗≫
          f' ◁ π₁.inv ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ ci.hom ▷ (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 _ := by
      rw [hr₂, z₄']
      dsimp [T, V, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
        BicategoricalCoherence.iso]
      bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ Bn ◁ g ◁ second.hom ▷ (L₂ ≫ X) ⊗≫ f' ◁ Bn ◁ g ◁ A₇ ◁ tt.hom ▷ X ⊗≫
          f' ◁ ((𝟙 (Bn ≫ g ≫ A₇ ≫ L₁) ⊗≫ Bn ◁ π₂.hom ⊗≫ first.hom ▷ A₅ ⊗≫
              𝟙 (A₃ ≫ βa ≫ A₅)) ▷ (S₂ ≫ X) ≫ (A₃ ≫ βa ≫ A₅) ◁ H₂.hom) ⊗≫
          f' ◁ A₃ ◁ R₁.inv ▷ L₃ ⊗≫
          f' ◁ A₃ ◁ (η₄.hom ▷ A₄ ≫ (α_ A₄ A₄' A₄).hom ≫ A₄ ◁ ε₄.hom ≫ (ρ_ A₄).hom) ▷
            (β₀ ≫ A₉ ≫ L₃) ⊗≫
          f' ◁ π₁.inv ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ ci.hom ▷ (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ Bn ◁ g ◁ second.hom ▷ (L₂ ≫ X) ⊗≫ f' ◁ Bn ◁ g ◁ A₇ ◁ tt.hom ▷ X ⊗≫
          f' ◁ Bn ◁ π₂.hom ▷ (S₂ ≫ X) ⊗≫ f' ◁ first.hom ▷ (A₅ ≫ S₂ ≫ X) ⊗≫
          f' ◁ A₃ ◁ (η₄.hom ▷ (βa ≫ A₅ ≫ S₂ ≫ X) ≫
            (A₄ ≫ A₄') ◁ (𝟙 _ ⊗≫ βa ◁ A₅ ◁ H₂.hom ⊗≫ R₁.inv ▷ L₃ ⊗≫
              𝟙 (A₄ ≫ β₀ ≫ A₉ ≫ L₃))) ⊗≫
          f' ◁ A₃ ◁ A₄ ◁ ε₄.hom ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫
          f' ◁ π₁.inv ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ ci.hom ▷ (A₂ ≫ K ≫ β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange η₄.hom]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ Bn ◁ g ◁ second.hom ▷ (L₂ ≫ X) ⊗≫ f' ◁ Bn ◁ g ◁ A₇ ◁ tt.hom ▷ X ⊗≫
          f' ◁ Bn ◁ π₂.hom ▷ (S₂ ≫ X) ⊗≫ f' ◁ first.hom ▷ (A₅ ≫ S₂ ≫ X) ⊗≫
          f' ◁ A₃ ◁ η₄.hom ▷ (βa ≫ A₅ ≫ S₂ ≫ X) ⊗≫
          ((𝟙 (f' ≫ A₃ ≫ A₄) ⊗≫ f' ◁ π₁.inv ⊗≫ ci.hom ▷ (A₂ ≫ K) ⊗≫ 𝟙 (A₂ ≫ K)) ▷
              (A₄' ≫ βa ≫ A₅ ≫ S₂ ≫ X) ≫
            (A₂ ≫ K) ◁ (𝟙 _ ⊗≫ A₄' ◁ βa ◁ A₅ ◁ H₂.hom ⊗≫ A₄' ◁ R₁.inv ▷ L₃ ⊗≫
              ε₄.hom ▷ (β₀ ≫ A₉ ≫ L₃) ⊗≫ 𝟙 (β₀ ≫ A₉ ≫ L₃))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (𝟙 (f' ≫ A₃ ≫ A₄) ⊗≫ _)]; bicategory
    _ = _ := by
      dsimp [BicatSquare.invert, whiskerLeftIso, whiskerRightIso]
      bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An equivalence tensored on the left satisfies the triangle identity. -/
theorem isZigzag_tensorLeft (x : M) {a b : M} (e : a ≌ b) :
    IsZigzag (WeakInverse.tensorLeft x (.ofEquivalence e)).unit.symm
      (WeakInverse.tensorLeft x (.ofEquivalence e)).counit := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring x
  have h := IsZigzag.map F (isZigzag_equivalence e)
  have hid : ∀ y : M, F.mapId y = tensorId x y := fun y => by
    ext
    exact (congrArg (· ≫ (tensorId x y).hom) (tensor.map₂_id _)).trans (Category.id_comp _)
  rw [hid, hid] at h
  have e₁ : (WeakInverse.tensorLeft x (.ofEquivalence e)).unit.symm =
      (F.mapComp e.hom e.inv).symm ≪≫ F.map₂Iso e.unit.symm ≪≫ tensorId x a := by
    ext
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  have e₂ : (WeakInverse.tensorLeft x (.ofEquivalence e)).counit =
      (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ tensorId x b := by
    ext
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  rw [e₁, e₂]
  exact h

/-- An exchange with the inverse bracketing removed in front is a hexagonator. -/
theorem associator_hexagonExchange (a b c : M) :
    ((λ_ _).inv ≫ (associator a b c).unit.hom ▷ (tensorHom (braiding a b) (𝟙 c) ≫
          (associator b a c).hom) ≫ (α_ _ _ _).hom) ▷ tensorHom (𝟙 b) (braiding a c) ≫
        (α_ _ _ _).hom ≫ (associator a b c).hom ◁ (hexagonExchange a b c).hom =
      (α_ _ _ _).hom ≫ (hexagonatorForward a b c).inv := by
  have z := isZigzag_equivalence (associator a b c)
  simp only [IsZigzag, Iso.symm_hom] at z
  simp only [hexagonExchange]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ ((associator a b c).unit.hom ▷ (tensorHom (braiding a b) (𝟙 c) ≫
          (associator b a c).hom ≫ tensorHom (𝟙 b) (braiding a c)) ≫
        ((associator a b c).hom ≫ (associator a b c).inv) ◁ (hexagonatorForward a b c).inv) ⊗≫
        (associator a b c).hom ◁ (associator a b c).counit.hom ▷
          (braiding a (tensorObj b c) ≫ (associator b c a).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (hexagonatorForward a b c).inv ⊗≫
        ((associator a b c).unit.hom ▷ (associator a b c).hom ≫ (α_ _ _ _).hom ≫
          (associator a b c).hom ◁ (associator a b c).counit.hom ≫ (ρ_ _).hom) ▷
          (braiding a (tensorObj b c) ≫ (associator b c a).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← z, hom_inv_whiskerRight_assoc]; bicategory

/-- Two exchanges of `x` and the braiding with what remains are one braiding of `x`. -/
def twiceExchangeHex (x a b z : M) :
    (swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)) ≅
      braiding x (tensorObj a (tensorObj b z)) ≫ (associator a (tensorObj b z) x).hom ≫
        tensorHom (𝟙 a) (associator b z x).hom :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (compTensorLeft a (swapHead x b z) (tensorHom (𝟙 b) (braiding x z)) ≪≫
      tensorIso (Iso.refl _) (hexagonExchange x b z) ≪≫
      (compTensorLeft a (braiding x (tensorObj b z)) (associator b z x).hom).symm) ≪⊗≫
    whiskerRightIso (hexagonExchange x a (tensorObj b z))
      (tensorHom (𝟙 a) (associator b z x).hom) ≪⊗≫ Iso.refl _

/-- An exchange with a product and the braiding with what remains are one braiding. -/
def blockExchangeHex (x a b z : M) :
    (tensorHom (𝟙 x) (associator a b z).inv ≫ swapHead x (tensorObj a b) z ≫
          (associator a b (tensorObj x z)).hom) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)) ≅
      braiding x (tensorObj a (tensorObj b z)) ≫ (associator a (tensorObj b z) x).hom ≫
        tensorHom (𝟙 a) (associator b z x).hom :=
  let k := tensorHom (𝟙 x) (associator a b z).inv
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (k ≫ swapHead x (tensorObj a b) z)
      (associatorNatThird a b (braiding x z)).symm ≪⊗≫
    whiskerLeftIso k (whiskerRightIso (hexagonExchange x (tensorObj a b) z)
      (associator a b (tensorObj z x)).hom) ≪⊗≫
    whiskerLeftIso (k ≫ braiding x (tensorObj (tensorObj a b) z))
      (pentagonator a b z x).symm ≪⊗≫
    whiskerLeftIso k (whiskerRightIso (braidingNat (𝟙 x) (associator a b z).hom).symm
      ((associator a (tensorObj b z) x).hom ≫ tensorHom (𝟙 a) (associator b z x).hom)) ≪⊗≫
    whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).counit
      (braiding x (tensorObj a (tensorObj b z)) ≫ (associator a (tensorObj b z) x).hom ≫
        tensorHom (𝟙 a) (associator b z x).hom) ≪⊗≫ Iso.refl _

/-- A tensored exchange followed by a tensored braiding, as a tensored hexagonator. -/
theorem tensorLeft_hexagonExchange (a x b z : M) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((λ_ _).symm ≪≫ whiskerRightIso (associator x b z).unit _ ≪≫ α_ _ _ _ :
            BicatSquare (associator x b z).hom (associator b x z).hom
              (tensorHom (braiding x b) (𝟙 z)) (swapHead x b z))).hom ▷
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)) ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 a) (associator x b z).hom ◁
          (compTensorLeft a (swapHead x b z) (tensorHom (𝟙 b) (braiding x z)) ≪≫
            tensorIso (Iso.refl _) (hexagonExchange x b z) ≪≫
            (compTensorLeft a (braiding x (tensorObj b z)) (associator b z x).hom).symm).hom =
      (α_ _ _ _).hom ≫ (comp₃TensorLeft a _ _ _ ≪≫
        tensorIso (Iso.refl _) (hexagonatorForward x b z).symm ≪≫
        (comp₃TensorLeft a _ _ _).symm).hom := by
  let t : tensorHom (braiding x b) (𝟙 z) ≫ (associator b x z).hom ≅
      (associator x b z).hom ≫ swapHead x b z :=
    (λ_ _).symm ≪≫ whiskerRightIso (associator x b z).unit _ ≪≫ α_ _ _ _
  have e : BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (t : BicatSquare (associator x b z).hom (associator b x z).hom _ _) =
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) t ≪≫ (compTensorLeft a _ _).symm := by
    ext
    simp [unitors_equal]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
    simp
  rw [e]
  simp only [comp₃TensorLeft, SymmetricMonoidalHomomorphism.compTensorLeft_eq, Iso.trans_hom,
    Iso.symm_hom]
  refine (BicatSquare.map₂_square_whisker (SymmetricMonoidalHomomorphism.leftTensoring a) t
    (hexagonExchange x b z) (associator_hexagonExchange x b z)).trans ?_
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

/-- An exchange followed by a braiding, tensored on the right, as a conjugated hexagonator. -/
theorem tensorRight_hexagonExchange (x a b z : M) :
    (whiskerRightIso (comp₃TensorRight (associator x a b).inv
          (tensorHom (braiding x a) (𝟙 b)) (associator a x b).hom z) _ ≪≫
        compTensorRight _ _ z ≪≫ tensorIso (hexagonExchange x a b) (Iso.refl _) ≪≫
        (compTensorRight _ _ z).symm).hom =
      𝟙 _ ⊗≫ tensorHom (associator x a b).inv (𝟙 z) ◁
          (comp₃TensorRight _ _ _ z ≪≫
            tensorIso (hexagonatorForward x a b) (Iso.refl _) ≪≫
            (comp₃TensorRight _ _ _ z).symm).inv ⊗≫
        ((WeakInverse.ofEquivalence (associator x a b)).tensorRight z).counit.hom ▷
          (tensorHom (braiding x (tensorObj a b)) (𝟙 z) ≫
            tensorHom (associator a b x).hom (𝟙 z)) ⊗≫ 𝟙 _ := by
  simp only [comp₃TensorRight, SymmetricMonoidalHomomorphism.compTensorRight_eq,
    ← rightTensoring_mapId, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, Category.assoc]
  refine Eq.trans ?_ ((BicatSquare.map₂_whisker_cancel
    (SymmetricMonoidalHomomorphism.rightTensoring z) (associator x a b).counit
    (hexagonatorForward x a b)).trans ?_)
  · dsimp only [hexagonExchange, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
    rfl
  · refine congrArg (fun q => 𝟙 _ ⊗≫ _ ◁ q ⊗≫ _) ?_
    exact (Category.assoc _ _ _).symm

/-- The square of the exchange with a product, without the comparison of composites. -/
theorem chartTripleBlock_hom (x a b z : M) :
    (compTensorRight (braiding x (tensorObj a b)) (associator a b x).hom z).hom ▷
        chartTriple a b x z ≫ (chartTripleBlock x a b z).hom =
      𝟙 _ ⊗≫ tensorHom (braiding x (tensorObj a b)) (𝟙 z) ◁ (pentagonator a b x z).hom ⊗≫
        (associator x (tensorObj a b) z).unit.hom ▷ (tensorHom (braiding x (tensorObj a b)) (𝟙 z) ≫
          (associator (tensorObj a b) x z).hom ≫ (associator a b (tensorObj x z)).hom) ⊗≫
        (associator x (tensorObj a b) z).hom ◁
          (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.hom ▷
            ((associator x (tensorObj a b) z).inv ≫ tensorHom (braiding x (tensorObj a b)) (𝟙 z) ≫
              (associator (tensorObj a b) x z).hom ≫ (associator a b (tensorObj x z)).hom) ⊗≫
        𝟙 _ := by
  simp only [chartTripleBlock]
  generalize compTensorRight (braiding x (tensorObj a b)) (associator a b x).hom z = c
  simp [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.iso]

/-- The square of two exchanges, without the comparison of composites. -/
theorem chartTripleTwoExchanges_hom (x a b z : M) :
    (whiskerRightIso (comp₃TensorRight (associator x a b).inv
          (tensorHom (braiding x a) (𝟙 b)) (associator a x b).hom z)
          (tensorHom (tensorHom (𝟙 a) (braiding x b)) (𝟙 z)) ≪≫
        compTensorRight _ _ z).hom ▷ chartTriple a b x z ≫
        (chartTripleTwoExchanges x a b z).hom =
      (BicatSquare.comp (BicatSquare.comp
        (BicatSquare.invert (u := (associator (tensorObj x a) b z).hom)
          (v := chartTriple x a b z) (f := tensorHom (associator x a b).hom (𝟙 z))
          (g := (associator x a (tensorObj b z)).hom) (pentagonator x a b z)
          ((WeakInverse.ofEquivalence (associator x a b)).tensorRight z)
          (.ofEquivalence (associator x a (tensorObj b z))))
        (BicatSquare.comp (u := (associator (tensorObj x a) b z).hom)
          (v := (associator (tensorObj a x) b z).hom) (w := chartTriple a x b z)
          (associatorNatFirst (braiding x a) b z) (pentagonator a x b z)))
        (chartTripleTail a x b z)).hom := by
  simp only [chartTripleTwoExchanges, chartTripleHead]
  rw [BicatSquare.comp_changeSides_left, BicatSquare.changeSides_changeSides]
  generalize comp₃TensorRight (associator x a b).inv (tensorHom (braiding x a) (𝟙 b))
    (associator a x b).hom z = c₁
  generalize compTensorRight _ (tensorHom (𝟙 a) (braiding x b)) z = c₂
  simp
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, ← comp_whiskerRight, Iso.hom_inv_id]
  simp

/-- The exchange with a pair behind the bracketing, as a pasting of structure cells. -/
theorem chartTriple_blockExchange (x a b z : M) :
    (whiskerRightIso (comp₃TensorRight (associator x a b).inv
          (tensorHom (braiding x a) (𝟙 b)) (associator a x b).hom z)
          (tensorHom (tensorHom (𝟙 a) (braiding x b)) (𝟙 z)) ≪≫
        compTensorRight _ _ z).hom ▷ chartTriple a b x z ≫
        (chartTripleTwoExchanges x a b z).hom ≫ chartTriple x a b z ◁ (blockExchange x a b z).hom =
      𝟙 _ ⊗≫ tensorHom (associator x a b).inv (𝟙 z) ◁
          (comp₃TensorRight _ _ _ z ≪≫ tensorIso (hexagonatorForward x a b) (Iso.refl _) ≪≫
            (comp₃TensorRight _ _ _ z).symm).inv ▷ chartTriple a b x z ⊗≫
        ((WeakInverse.ofEquivalence (associator x a b)).tensorRight z).counit.hom ▷
          (tensorHom (braiding x (tensorObj a b)) (𝟙 z) ≫
            tensorHom (associator a b x).hom (𝟙 z) ≫ chartTriple a b x z) ⊗≫
        tensorHom (braiding x (tensorObj a b)) (𝟙 z) ◁ (pentagonator a b x z).hom ⊗≫
        (associator x (tensorObj a b) z).unit.hom ▷
          (tensorHom (braiding x (tensorObj a b)) (𝟙 z) ≫
            (associator (tensorObj a b) x z).hom ≫ (associator a b (tensorObj x z)).hom) ⊗≫
        (associator x (tensorObj a b) z).hom ◁
          (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.hom ▷
            ((associator x (tensorObj a b) z).inv ≫ tensorHom (braiding x (tensorObj a b)) (𝟙 z) ≫
              (associator (tensorObj a b) x z).hom ≫ (associator a b (tensorObj x z)).hom) ⊗≫
        𝟙 (chartTriple x a b z ≫ tensorHom (𝟙 x) (associator a b z).inv ≫
          swapHead x (tensorObj a b) z ≫ (associator a b (tensorObj x z)).hom) := by
  have ht := isNatural_blockExchange x a b z
  simp only [BicatSquare.IsNatural] at ht
  let E := whiskerRightIso (comp₃TensorRight (associator x a b).inv
      (tensorHom (braiding x a) (𝟙 b)) (associator a x b).hom z)
      (tensorHom (tensorHom (𝟙 a) (braiding x b)) (𝟙 z)) ≪≫ compTensorRight _ _ z
  let c := compTensorRight (braiding x (tensorObj a b)) (associator a b x).hom z
  rw [← ht]
  change E.hom ▷ _ ≫ (tensorIso (hexagonExchange x a b) (Iso.refl (𝟙 z))).hom ▷ _ ≫ _ = _
  calc
    _ = 𝟙 _ ⊗≫ E.hom ▷ chartTriple a b x z ⊗≫
          (tensorIso (hexagonExchange x a b) (Iso.refl (𝟙 z))).hom ▷ chartTriple a b x z ⊗≫
          (c.inv ≫ c.hom) ▷ chartTriple a b x z ⊗≫ (chartTripleBlock x a b z).hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      dsimp [E, whiskerRightIso, whiskerLeftIso]
      bicategory
    _ = 𝟙 _ ⊗≫ (E ≪≫ tensorIso (hexagonExchange x a b) (Iso.refl _) ≪≫ c.symm).hom ▷
          chartTriple a b x z ⊗≫
          (c.hom ▷ chartTriple a b x z ≫ (chartTripleBlock x a b z).hom) ⊗≫ 𝟙 _ := by
      dsimp [E, c, whiskerRightIso, whiskerLeftIso]
      bicategory
    _ = _ := by
      rw [chartTripleBlock_hom, show (E ≪≫ _ ≪≫ _).hom = _ from
        (congrArg Iso.hom (Iso.trans_assoc _ _ _)).trans (tensorRight_hexagonExchange x a b z)]
      generalize comp₃TensorRight (associator x a b).hom (braiding x (tensorObj a b))
        (associator a b x).hom z = c₁
      dsimp [whiskerRightIso, whiskerLeftIso]
      bicategory

/-- The exchange with a product, followed by a braiding, is the two exchanges followed by it. -/
theorem blockExchange_hex (x a b z : M) :
    (blockExchange x a b z).hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)) ≫
        (blockExchangeHex x a b z).hom =
      (twiceExchangeHex x a b z).hom := by
  let T := chartTriple x a b z
  let T' := chartTriple a b x z
  let X := tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z))
  let E := whiskerRightIso (comp₃TensorRight (associator x a b).inv
      (tensorHom (braiding x a) (𝟙 b)) (associator a x b).hom z)
      (tensorHom (tensorHom (𝟙 a) (braiding x b)) (𝟙 z)) ≪≫ compTensorRight _ _ z
  let Two := chartTripleTwoExchanges x a b z
  let P := (whiskerRightIso (whiskerRightIso E T' ≪≫ Two) X ≪≫ α_ _ _ _ :
    _ ≅ T ≫ (swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z)) ≫ X)
  refine whiskerLeft_injective_of_iso (chartTripleInverse x a b z).counit ?_
  rw [← cancel_epi P.hom]
  have h := hexagon_pasting
    (ci := ((WeakInverse.ofEquivalence (associator x a b)).tensorRight z).counit)
    (ci' := ((WeakInverse.ofEquivalence (associator x a b)).tensorRight z).unit)
    (η₂ := (associator x (tensorObj a b) z).unit)
    (ε₂ := (associator x (tensorObj a b) z).counit)
    (ηK := (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit)
    (εK := (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).counit)
    (η₄ := (associator x a (tensorObj b z)).unit) (ε₄ := (associator x a (tensorObj b z)).counit)
    (π₁ := pentagonator x a b z) (first := associatorNatFirst (braiding x a) b z)
    (π₂ := pentagonator a x b z) (second := associatorNatSecond a (braiding x b) z) (tt := _)
    (H₂ := _) (r₂ := _) (tensorLeft_hexagonExchange a x b z)
    (R₁ := hexagonatorForward x a (tensorObj b z))
    (π₃ := pentagonator a b x z) (r₃ := comp₃TensorRight _ _ _ z ≪≫
      tensorIso (hexagonatorForward x a b) (Iso.refl _) ≪≫ (comp₃TensorRight _ _ _ z).symm)
    (third := associatorNatThird a b (braiding x z))
    (R₄ := hexagonatorForward x (tensorObj a b) z) (π₄ := pentagonator a b z x)
    (bn := braidingNat (𝟙 x) (associator a b z).hom) ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ ((congrArg
      (fun q => 𝟙 _ ⊗≫ q ⊗≫ 𝟙 (T ≫ braiding x (tensorObj a (tensorObj b z)) ≫
        (associator a (tensorObj b z) x).hom ≫ tensorHom (𝟙 a) (associator b z x).hom)) h).trans ?_)
    · calc
        _ = 𝟙 _ ⊗≫ (E.hom ▷ T' ≫ Two.hom ≫ T ◁ (blockExchange x a b z).hom) ▷ X ⊗≫
              T ◁ (blockExchangeHex x a b z).hom ⊗≫ 𝟙 _ := by
          dsimp [P, X, T, T', E, Two, whiskerRightIso, whiskerLeftIso]
          bicategory
        _ = _ := by
          rw [chartTriple_blockExchange]
          simp only [blockExchangeHex, hexagonExchange]
          generalize WeakInverse.tensorLeft x (.ofEquivalence (associator a b z)) = W
          dsimp [X, T, T', whiskerRightIso, whiskerLeftIso,
            bicategoricalIsoComp, BicategoricalCoherence.iso]
          bicategory
    · symm
      calc
        _ = 𝟙 _ ⊗≫ (E.hom ▷ T' ≫ Two.hom) ▷ X ⊗≫
              T ◁ (twiceExchangeHex x a b z).hom ⊗≫ 𝟙 _ := by
          dsimp [P, X, T, T', E, Two, whiskerRightIso, whiskerLeftIso]
          bicategory
        _ = _ := by
          rw [chartTripleTwoExchanges_hom]
          simp only [twiceExchangeHex, chartTripleTail]
          generalize compTensorLeft a (swapHead x b z) _ ≪≫ _ = H₂
          simp only [hexagonExchange]
          dsimp [X, T, T', whiskerRightIso, whiskerLeftIso,
            bicategoricalIsoComp, BicategoricalCoherence.iso]
          bicategory
  · simpa [IsZigzag] using isZigzag_equivalence (associator x (tensorObj a b) z)
  · simpa [IsZigzag] using isZigzag_tensorLeft x (associator a b z)
  · simpa [IsZigzag] using isZigzag_equivalence (associator x a (tensorObj b z))
  · have h₃ := sm3i x a b z
    exact h₃

end SymmetricMonoidalBicategoryData

end Canon

import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Pentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares

/-!
# Exchanges behind a factor, pushed to the right end

A composite of exchanges of a factor which makes up one braiding still does so behind a further
factor, and the cubes of such composites stack.

## Main definitions

* `stackToEnd`: the cell of a composite of exchanges behind a further factor.
* `lowerToEnd`: the cell of a composite followed by a further one.
* `tripleExchangeHex`: three exchanges of a factor followed by a braiding are one braiding.

## Main results

* `isCompatible_stack`, `isCompatible_lower`: cubes stack.
* `stackToEnd_lower`: the two orders of stacking agree.
* `isCompatible_braidFace_hex`: the braid relation pushed to the right end, on bracketings.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A composite which is one braiding, behind an exchange with a further factor. -/
abbrev stackToEnd (x p : M) {A B D : M} {u : tensorObj x A ⟶ B} {U : B ⟶ D}
    {c : tensorObj A x ⟶ D} (e : u ≫ U ≅ braiding x A ≫ c) :
    (swapHead x p A ≫ tensorHom (𝟙 p) u) ≫ tensorHom (𝟙 p) U ≅
      braiding x (tensorObj p A) ≫ (associator p A x).hom ≫ tensorHom (𝟙 p) c :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (compTensorLeft p u U ≪≫ tensorIso (Iso.refl _) e ≪≫
      (compTensorLeft p (braiding x A) c).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (hexagonExchange x p A) _ ≪≫ α_ _ _ _

/-- Two exchanges followed by a braiding are one exchange behind another. -/
theorem twiceExchangeHex_eq (x a b z : M) :
    twiceExchangeHex x a b z = stackToEnd x a (hexagonExchange x b z) := by
  simp only [twiceExchangeHex, stackToEnd]
  generalize compTensorLeft a (swapHead x b z) (tensorHom (𝟙 b) (braiding x z)) ≪≫ _ = L
  generalize hexagonExchange x a (tensorObj b z) = H
  ext
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Three exchanges of a factor followed by its braiding with the rest are one braiding. -/
abbrev tripleExchangeHex (x p q r z : M) :
    (swapHead x p (tensorObj q (tensorObj r z)) ≫ tensorHom (𝟙 p) (swapPair x q r z)) ≫
        tensorHom (𝟙 p) (tensorHom (𝟙 q) (tensorHom (𝟙 r) (braiding x z))) ≅
      braiding x (tensorObj p (tensorObj q (tensorObj r z))) ≫ furtherChart p q r z x :=
  stackToEnd x p (twiceExchangeHex x q r z)

/-- A composite which is one braiding, followed by a further composite. -/
abbrev lowerToEnd {X Y B C D E : M} {u : X ⟶ B} {t₁ : B ⟶ C} {t₂ : C ⟶ E} {s₁ : B ⟶ D}
    {s₂ : D ⟶ E} {b : X ⟶ Y} {c : Y ⟶ D} (ρ : t₁ ≫ t₂ ≅ s₁ ≫ s₂) (e : u ≫ s₁ ≅ b ≫ c) :
    (u ≫ t₁) ≫ t₂ ≅ b ≫ c ≫ s₂ :=
  α_ _ _ _ ≪≫ whiskerLeftIso u ρ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e s₂ ≪≫ α_ _ _ _

/-- A pseudofunctor carries stacking in front of a composite to stacking in front of a composite,
behind a cell. -/
theorem map₂_lower {B₀ C₀ : Type u} [Bicategory.{w, v} B₀] [Bicategory.{w, v} C₀] (F : B₀ ⥤ᵖ C₀)
    {X Y B C D E : B₀} {S T : C₀} {S₀ : S ⟶ F.obj X} {P : S ⟶ T} {Q : T ⟶ F.obj Y}
    {u : X ⟶ B} {t₁ : B ⟶ C} {t₂ : C ⟶ E} {s₁ : B ⟶ D} {s₂ : D ⟶ E} {b : X ⟶ Y} {c : Y ⟶ D}
    (H : S₀ ≫ F.map b ≅ P ≫ Q) (ρ : t₁ ≫ t₂ ≅ s₁ ≫ s₂) (e : u ≫ s₁ ≅ b ≫ c) :
    whiskerRightIso (α_ S₀ (F.map u) (F.map t₁) ≪≫ whiskerLeftIso S₀ (F.mapComp u t₁).symm)
          (F.map t₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso S₀ ((F.mapComp (u ≫ t₁) t₂).symm ≪≫ F.map₂Iso (lowerToEnd ρ e) ≪≫
          F.mapComp b (c ≫ s₂)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso H _ ≪≫ α_ _ _ _ =
      lowerToEnd ((F.mapComp t₁ t₂).symm ≪≫ F.map₂Iso ρ ≪≫ F.mapComp s₁ s₂)
          (α_ S₀ (F.map u) (F.map s₁) ≪≫ whiskerLeftIso S₀ ((F.mapComp u s₁).symm ≪≫
              F.map₂Iso e ≪≫ F.mapComp b c) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso H _ ≪≫ α_ P Q (F.map c)) ≪≫
        whiskerLeftIso P (α_ _ _ _ ≪≫ whiskerLeftIso Q (F.mapComp c s₂).symm) := by
  ext
  simp only [lowerToEnd, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, whiskerLeftIso_hom, whiskerRightIso_hom]
  simp [BicatSquare.map₂_associator_inv, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, cancel_epi]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  bicategory

/-- Stacking behind a factor commutes with stacking in front of a composite. -/
theorem stackToEnd_lower (x p : M) {A B C D E : M} {u : tensorObj x A ⟶ B} {t₁ : B ⟶ C}
    {t₂ : C ⟶ E} {s₁ : B ⟶ D} {s₂ : D ⟶ E} {c : tensorObj A x ⟶ D}
    (ρ : t₁ ≫ t₂ ≅ s₁ ≫ s₂) (e : u ≫ s₁ ≅ braiding x A ≫ c) :
    whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (swapHead x p A) (compTensorLeft p u t₁)) _ ≪≫
        stackToEnd x p (lowerToEnd (Y := tensorObj A x) ρ e) =
      lowerToEnd (compTensorLeft p t₁ t₂ ≪≫ tensorIso (Iso.refl (𝟙 p)) ρ ≪≫
          (compTensorLeft p s₁ s₂).symm) (stackToEnd x p e) ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft p c s₂)) := by
  simp only [stackToEnd, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact map₂_lower (SymmetricMonoidalHomomorphism.leftTensoring (M := M) p)
    (hexagonExchange x p A) ρ e

omit [SymmetricMonoidalBicategory M] in
/-- Cubes stack in front of composites. -/
theorem isCompatible_lower {X X' Y Y' B B' C C' D D' E E' : M} {u : X ⟶ B} {v : X' ⟶ B'}
    {t₁ : B ⟶ C} {t₁' : B' ⟶ C'} {t₂ : C ⟶ E} {t₂' : C' ⟶ E'} {s₁ : B ⟶ D} {s₁' : B' ⟶ D'}
    {s₂ : D ⟶ E} {s₂' : D' ⟶ E'} {b : X ⟶ Y} {b' : X' ⟶ Y'} {c : Y ⟶ D} {c' : Y' ⟶ D'}
    {f : X ⟶ X'} {g : B ⟶ B'} {g₁ : C ⟶ C'} {g₂ : E ⟶ E'} {g₃ : D ⟶ D'} {k : Y ⟶ Y'}
    {ρ : t₁ ≫ t₂ ≅ s₁ ≫ s₂} {ρ' : t₁' ≫ t₂' ≅ s₁' ≫ s₂'} {e : u ≫ s₁ ≅ b ≫ c}
    {e' : v ≫ s₁' ≅ b' ≫ c'} {H : BicatSquare u v f g} {T₁ : BicatSquare t₁ t₁' g g₁}
    {T₂ : BicatSquare t₂ t₂' g₁ g₂} {U₁ : BicatSquare s₁ s₁' g g₃}
    {U₂ : BicatSquare s₂ s₂' g₃ g₂} {B₀ : BicatSquare b b' f k} {C₀ : BicatSquare c c' k g₃}
    (hT : BicatSquare.IsCompatible (BicatSquare.paste T₁ T₂) (BicatSquare.paste U₁ U₂) ρ ρ')
    (hH : BicatSquare.IsCompatible (BicatSquare.paste H U₁) (BicatSquare.paste B₀ C₀) e e') :
    BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.paste H T₁) T₂)
      (BicatSquare.paste B₀ (BicatSquare.paste C₀ U₂)) (lowerToEnd ρ e) (lowerToEnd ρ' e') :=
  (BicatSquare.isCompatible_paste_assoc H T₁ T₂).trans ((hT.pasteLeft H).trans
    ((BicatSquare.isCompatible_paste_assoc H U₁ U₂).symm.trans
      ((hH.pasteRight U₂).trans (BicatSquare.isCompatible_paste_assoc B₀ C₀ U₂))))

/-- Cubes of composites which are one braiding stack behind exchanges with a further factor. -/
theorem isCompatible_stack (x p : M) {A A' B B' D D' : M} {h : A ⟶ A'} {u : tensorObj x A ⟶ B}
    {v : tensorObj x A' ⟶ B'} {g : B ⟶ B'} {g' : D ⟶ D'} {U : B ⟶ D} {U' : B' ⟶ D'}
    {c : tensorObj A x ⟶ D} {c' : tensorObj A' x ⟶ D'} {e : u ≫ U ≅ braiding x A ≫ c}
    {e' : v ≫ U' ≅ braiding x A' ≫ c'} {s : BicatSquare u v (tensorHom (𝟙 x) h) g}
    {X : BicatSquare U U' g g'} {C : BicatSquare c c' (tensorHom h (𝟙 x)) g'}
    (hs : BicatSquare.IsCompatible (BicatSquare.paste s X)
      (BicatSquare.paste (braidingNat (𝟙 x) h) C) e e') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 p) h)
          (BicatSquare.tensor (BicatSquare.id (𝟙 p)) s))
        (BicatSquare.tensor (BicatSquare.id (𝟙 p)) X))
      (BicatSquare.paste (braidingNat (𝟙 x) (tensorHom (𝟙 p) h))
        (BicatSquare.paste (u := (associator p A x).hom) (v := (associator p A' x).hom)
          (associatorNatSecond p h x) (BicatSquare.tensor (BicatSquare.id (𝟙 p)) C)))
      (stackToEnd x p e) (stackToEnd x p e') := by
  let N := swapHeadNat (𝟙 x) (𝟙 p) h
  let B₀ := braidingNat (𝟙 x) h
  let P₀ := BicatSquare.tensor (BicatSquare.id (𝟙 p)) B₀
  let Q₀ := BicatSquare.tensor (BicatSquare.id (𝟙 p)) C
  have k₁ := (isCompatible_compTensorLeft (𝟙 p) s X).trans
    (((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 p))).tensor hs).trans
      (isCompatible_compTensorLeft (𝟙 p) B₀ C).symm)
  exact (BicatSquare.isCompatible_paste_assoc N _ _).trans ((k₁.pasteLeft N).trans
    ((BicatSquare.isCompatible_paste_assoc N P₀ Q₀).symm.trans
      (((hexagonExchange_natural (𝟙 x) (𝟙 p) h).pasteRight Q₀).trans
        (BicatSquare.isCompatible_paste_assoc (braidingNat (𝟙 x) (tensorHom (𝟙 p) h))
          (associatorNatSecond p h x) Q₀))))

/-- The braid relation followed by the braiding of its first factor with the rest is the braiding
at the exchange of the other two. -/
theorem isCompatible_braidFace_hex (x a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (braidFace x a b z)
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 b) (braiding x z)) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)))
            (tensorHom (𝟙 b) (tensorHom (𝟙 a) (braiding x z))) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (swapHead a b z)) (chartTripleHead a b z x))
      (twiceExchangeHex x a b z) (twiceExchangeHex x b a z) := by
  have h : ∀ c d : M, twiceExchangeHex x c d z =
      whiskerRightIso (blockExchange x c d z) _ ≪≫ blockExchangeHex x c d z := fun c d => by
    ext; simp [blockExchange_hex]
  rw [h, h]
  exact ((isCompatible_braidFace x a b z).pasteRight _).trans
    (isCompatible_blockExchangeHex x a b z)

end Canon.SymmetricMonoidalBicategoryData

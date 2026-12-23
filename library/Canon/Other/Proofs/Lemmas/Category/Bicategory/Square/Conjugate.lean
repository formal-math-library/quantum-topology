import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural

/-!
# Squares to and from a conjugate

A 1-morphism that is a conjugate `Fi ≫ S ≫ A` of `S` along weakly invertible 1-morphisms has
squares to `S` and from it. They are inverse, and natural wherever the conjugation is.

## Main definitions

* `BicatSquare.conjForward`, `BicatSquare.conjBack`: the two squares.

## Main results

* `BicatSquare.conjForward_back`, `BicatSquare.conjBack_forward`: they are inverse.
* `BicatSquare.conjForward_natural`, `BicatSquare.conjBack_natural`: they are natural.
-/

namespace Canon.BicatSquare

open CategoryTheory Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] {s s₁ t t₁ s' s₁' t' t₁' : C}
  {S : s ⟶ t} {S₁ : s₁ ⟶ t₁} {V : s' ⟶ t'} {V₁ : s₁' ⟶ t₁'}
  {F : s ⟶ s'} {Fi : s' ⟶ s} {F₁ : s₁ ⟶ s₁'} {Fi₁ : s₁' ⟶ s₁}
  {A : t ⟶ t'} {Ai : t' ⟶ t} {A₁ : t₁ ⟶ t₁'} {Ai₁ : t₁' ⟶ t₁}

/-- The square from a 1-morphism to its conjugate. -/
abbrev conjForward (η : F ≫ Fi ≅ 𝟙 s) (B : V ≅ Fi ≫ S ≫ A) : BicatSquare S V F A :=
  whiskerLeftIso F B ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso η _ ≪≫ λ_ _

/-- The square from a conjugate to the 1-morphism. -/
abbrev conjBack (θ : A ≫ Ai ≅ 𝟙 t) (B : V ≅ Fi ≫ S ≫ A) : BicatSquare V S Fi Ai :=
  whiskerLeftIso Fi ((ρ_ S).symm ≪≫ whiskerLeftIso S θ.symm) ≪≫
    whiskerLeftIso Fi (α_ S A Ai).symm ≪≫ (α_ Fi (S ≫ A) Ai).symm ≪≫ whiskerRightIso B.symm Ai

/-- The square to a conjugate followed by the square from it is empty. -/
theorem conjForward_back (η : F ≫ Fi ≅ 𝟙 s) (θ : A ≫ Ai ≅ 𝟙 t) (B : V ≅ Fi ≫ S ≫ A) :
    IsNatural (idSides S) (comp (conjForward η B) (conjBack θ B)) η.inv θ.inv := by
  simp only [IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ η.inv ▷ S ⊗≫ (F ≫ Fi ≫ S) ◁ θ.inv ⊗≫ F ◁ (B.inv ≫ B.hom) ▷ Ai ⊗≫
          η.hom ▷ (S ≫ A ≫ Ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ η.inv ▷ S ⊗≫ ((F ≫ Fi) ◁ (S ◁ θ.inv) ≫ η.hom ▷ (S ≫ A ≫ Ai)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (η.inv ≫ η.hom) ▷ S ⊗≫ S ◁ θ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The square from a conjugate followed by the square to it is empty. -/
theorem conjBack_forward {η : F ≫ Fi ≅ 𝟙 s} {θ : A ≫ Ai ≅ 𝟙 t} {ε : Fi ≫ F ≅ 𝟙 s'}
    {ω : Ai ≫ A ≅ 𝟙 t'} (hF : IsZigzag ε η) (hA : IsZigzag θ ω) (B : V ≅ Fi ≫ S ≫ A) :
    IsNatural (comp (conjBack θ B) (conjForward η B)) (idSides V) ε.hom ω.hom := by
  simp only [IsNatural]
  simp only [IsZigzag] at hF hA
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ Fi ◁ F ◁ B.hom ⊗≫ Fi ◁ η.hom ▷ (S ≫ A) ⊗≫ Fi ◁ S ◁ θ.inv ▷ A ⊗≫
          (B.inv ▷ (Ai ≫ A) ≫ V ◁ ω.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Fi ◁ F ◁ B.hom ⊗≫ Fi ◁ η.hom ▷ (S ≫ A) ⊗≫ Fi ◁ S ◁ θ.inv ▷ A ⊗≫
          Fi ◁ S ◁ ((α_ A Ai A).hom ≫ A ◁ ω.hom ≫ (ρ_ A).hom) ⊗≫ B.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ Fi ◁ F ◁ B.hom ⊗≫ Fi ◁ η.hom ▷ (S ≫ A) ⊗≫
          Fi ◁ S ◁ (θ.inv ≫ θ.hom) ▷ A ⊗≫ B.inv ⊗≫ 𝟙 _ := by rw [← hA]; bicategory
    _ = 𝟙 _ ⊗≫ Fi ◁ F ◁ B.hom ⊗≫
          ((α_ Fi F Fi).hom ≫ Fi ◁ η.hom ≫ (ρ_ Fi).hom) ▷ (S ≫ A) ⊗≫ B.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((Fi ≫ F) ◁ B.hom ≫ ε.hom ▷ (Fi ≫ S ≫ A)) ⊗≫ B.inv ⊗≫ 𝟙 _ := by
      rw [← hF]; bicategory
    _ = 𝟙 _ ⊗≫ ε.hom ▷ V ⊗≫ (B.hom ≫ B.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {g : s ⟶ s₁} {f : s' ⟶ s₁'} {h : t ⟶ t₁} {k : t' ⟶ t₁'}
  {P : BicatSquare V V₁ f k} {N : BicatSquare S S₁ g h} {K : BicatSquare Fi Fi₁ f g}
  {K₂ : BicatSquare A A₁ h k} {B : V ≅ Fi ≫ S ≫ A} {B₁ : V₁ ≅ Fi₁ ≫ S₁ ≫ A₁}

/-- The square to a conjugate is natural. -/
theorem conjForward_natural {η : F ≫ Fi ≅ 𝟙 s} {η₁ : F₁ ≫ Fi₁ ≅ 𝟙 s₁}
    {K₀ : BicatSquare F F₁ g f} (hB : IsCompatible P (paste K (paste N K₂)) B B₁)
    (hK : IsCompatible (paste K₀ K) (id g) η η₁) :
    IsNatural (comp N (conjForward η₁ B₁)) (comp (conjForward η B) P) K₀.hom K₂.hom := by
  simp only [IsCompatible] at hB hK
  simp only [IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso] at hK ⊢
  calc
    _ = 𝟙 _ ⊗≫ K₀.hom ▷ V₁ ⊗≫ F ◁ (P.hom ≫ B.hom ▷ k) ⊗≫ η.hom ▷ (S ≫ A ≫ k) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (K₀.hom ▷ V₁ ≫ (F ≫ f) ◁ B₁.hom) ⊗≫ F ◁ (paste K (paste N K₂)).hom ⊗≫
          η.hom ▷ (S ≫ A ≫ k) ⊗≫ 𝟙 _ := by
      rw [← hB]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ F₁ ◁ B₁.hom ⊗≫ K₀.hom ▷ (Fi₁ ≫ S₁ ≫ A₁) ⊗≫ F ◁ K.hom ▷ (S₁ ≫ A₁) ⊗≫
          (F ≫ Fi) ◁ N.hom ▷ A₁ ⊗≫ ((F ≫ Fi) ◁ (S ◁ K₂.hom) ≫ η.hom ▷ (S ≫ A ≫ k)) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ F₁ ◁ B₁.hom ⊗≫ K₀.hom ▷ (Fi₁ ≫ S₁ ≫ A₁) ⊗≫ F ◁ K.hom ▷ (S₁ ≫ A₁) ⊗≫
          ((F ≫ Fi) ◁ (N.hom ▷ A₁) ≫ η.hom ▷ ((S ≫ h) ≫ A₁)) ⊗≫ S ◁ K₂.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ F₁ ◁ B₁.hom ⊗≫ (𝟙 (g ≫ F₁ ≫ Fi₁) ⊗≫ K₀.hom ▷ Fi₁ ⊗≫ F ◁ K.hom ⊗≫ η.hom ▷ g) ▷
          (S₁ ≫ A₁) ⊗≫ N.hom ▷ A₁ ⊗≫ S ◁ K₂.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ F₁ ◁ B₁.hom ⊗≫ (g ◁ η₁.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv) ▷
          (S₁ ≫ A₁) ⊗≫ N.hom ▷ A₁ ⊗≫ S ◁ K₂.hom ⊗≫ 𝟙 _ := by
      rw [hK]; bicategory
    _ = _ := by bicategory

/-- The square from a conjugate is natural. -/
theorem conjBack_natural {θ : A ≫ Ai ≅ 𝟙 t} {θ₁ : A₁ ≫ Ai₁ ≅ 𝟙 t₁}
    {K₃ : BicatSquare Ai Ai₁ k h} (hB : IsCompatible P (paste K (paste N K₂)) B B₁)
    (hK : IsCompatible (paste K₂ K₃) (id h) θ θ₁) :
    IsNatural (comp P (conjBack θ₁ B₁)) (comp (conjBack θ B) N) K.hom K₃.hom := by
  simp only [IsCompatible] at hB hK
  have hB' : f ◁ B₁.inv ≫ P.hom = (paste K (paste N K₂)).hom ≫ B.inv ▷ k := by
    rw [← cancel_epi (f ◁ B₁.hom), whiskerLeft_hom_inv_assoc, reassoc_of% hB,
      hom_inv_whiskerRight, Category.comp_id]
  have hK' : h ◁ θ₁.inv ≫ (paste K₂ K₃).hom =
      (ρ_ h).hom ≫ (λ_ h).inv ≫ θ.inv ▷ h := by
    rw [← cancel_mono (θ.hom ▷ h), Category.assoc, ← hK]
    simp
  simp only [IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso] at hK' ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (f ≫ Fi₁ ≫ S₁) ◁ θ₁.inv ⊗≫ (f ◁ B₁.inv ≫ P.hom) ▷ Ai₁ ⊗≫
          V ◁ K₃.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((f ≫ Fi₁) ◁ (S₁ ◁ θ₁.inv) ≫ K.hom ▷ (S₁ ≫ A₁ ≫ Ai₁)) ⊗≫
          Fi ◁ N.hom ▷ (A₁ ≫ Ai₁) ⊗≫ (Fi ≫ S) ◁ K₂.hom ▷ Ai₁ ⊗≫
          (B.inv ▷ (k ≫ Ai₁) ≫ V ◁ K₃.hom) ⊗≫ 𝟙 _ := by
      rw [hB']; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ K.hom ▷ S₁ ⊗≫
          ((Fi ≫ g ≫ S₁) ◁ θ₁.inv ≫ (Fi ◁ N.hom ≫ 𝟙 _) ▷ (A₁ ≫ Ai₁)) ⊗≫
          (Fi ≫ S) ◁ K₂.hom ▷ Ai₁ ⊗≫ (Fi ≫ S ≫ A) ◁ K₃.hom ⊗≫ B.inv ▷ (Ai ≫ h) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (η := B.inv)]; bicategory
    _ = 𝟙 _ ⊗≫ K.hom ▷ S₁ ⊗≫ Fi ◁ N.hom ⊗≫
          (Fi ≫ S) ◁ (h ◁ θ₁.inv ⊗≫ K₂.hom ▷ Ai₁ ⊗≫ A ◁ K₃.hom ⊗≫ 𝟙 (A ≫ Ai ≫ h)) ⊗≫
          B.inv ▷ (Ai ≫ h) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ K.hom ▷ S₁ ⊗≫ Fi ◁ N.hom ⊗≫
          (Fi ≫ S) ◁ (h ◁ θ₁.inv ≫ (α_ h A₁ Ai₁).inv ≫ K₂.hom ▷ Ai₁ ≫ (α_ A k Ai₁).hom ≫
            A ◁ K₃.hom ≫ (α_ A Ai h).inv) ⊗≫ B.inv ▷ (Ai ≫ h) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ K.hom ▷ S₁ ⊗≫ Fi ◁ N.hom ⊗≫
          (Fi ≫ S) ◁ ((ρ_ h).hom ≫ (λ_ h).inv ≫ θ.inv ▷ h) ⊗≫ B.inv ▷ (Ai ≫ h) ⊗≫ 𝟙 _ := by
      rw [hK']
    _ = _ := by bicategory

end Canon.BicatSquare

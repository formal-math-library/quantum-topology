import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Identities

/-!
# The zigzag on the second letter

The zigzag on the second letter of a pair, read in front of a list through the squares of its five
factors, is the zigzag at the head undone. So a cusp on this letter matches the move which
straightens the zigzag.

## Main definitions

* `SymmetricMonoidalComputad.PathReading.zigzagSndReading`.

## Main results

* `SymmetricMonoidalComputad.PathReading.isNatural_zigzagSnd`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- The steps of a zigzag, read through equivalences, compose to the zigzag with the inverse
equivalences inserted. -/
theorem zigzag_steps {P₀ P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ R : B} {A₁ : P₀ ⟶ P₁} {A₂ : P₁ ⟶ P₂}
    {A₃ : P₂ ⟶ P₃} {A₄ : P₃ ⟶ P₄} {A₅ : P₄ ⟶ P₀} {α₁ : P₁ ≌ Q₁} {lam : Q₁ ≌ P₀} {C : Q₁ ⟶ Q₂}
    {αA : P₂ ≌ Q₂} {αB : Q₂ ⟶ R} {αC : P₃ ⟶ Q₃} {U : Q₃ ⟶ R} {V : R ⟶ Q₃} {αD : P₄ ⟶ Q₄}
    {T : Q₃ ⟶ Q₄} {L : Q₄ ⟶ P₀} {H : R ⟶ P₀} (s : A₁ ≫ α₁.hom ≫ lam.hom ≅ 𝟙 P₀)
    (N : BicatSquare α₁.hom αA.hom A₂ C) (π : A₃ ≫ αC ≫ U ≅ αA.hom ≫ αB)
    (N₄ : A₄ ≫ αD ≅ αC ≫ T) (r : A₅ ≅ αD ≫ L) (η : 𝟙 Q₃ ≅ U ≫ V) (K : V ≫ T ≫ L ≅ H) :
    (ρ_ A₁).inv ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫ A₁ ◁ α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
        A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
        s.hom ▷ (lam.inv ≫ α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
        lam.inv ◁ N.mate.inv ▷ (A₃ ≫ A₄ ≫ A₅) ⊗≫
        (lam.inv ≫ C ≫ αA.inv ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫
          αC ◁ η.hom ▷ (T ≫ L)) ⊗≫
        (lam.inv ≫ C) ◁ (αA.inv ◁ π.hom ⊗≫ αA.counit.hom ▷ αB) ▷ (V ≫ T ≫ L) ⊗≫
        (lam.inv ≫ C ≫ αB) ◁ K.hom =
      𝟙 _ ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫ αC ◁ η.hom ▷ (T ≫ L) ⊗≫
          (αC ≫ U) ◁ K.hom) ⊗≫
        (A₁ ≫ A₂) ◁ π.hom ▷ H ⊗≫ A₁ ◁ N.hom ▷ (αB ≫ H) ⊗≫
        A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (C ≫ αB ≫ H) ⊗≫
        s.hom ▷ (lam.inv ≫ C ≫ αB ≫ H) ⊗≫ 𝟙 _ := by
  have hm := isCompatible_mate_paste N
  have hz := isZigzag_equivalence α₁
  generalize hM : N.mate = M at hm ⊢
  simp only [IsCompatible] at hm
  dsimp [whiskerLeftIso, whiskerRightIso] at hm
  simp only [IsZigzag, Iso.symm_hom] at hz
  have hm' : 𝟙 ((α₁.inv ≫ A₂) ≫ αA.hom) ⊗≫ M.inv ▷ αA.hom ⊗≫ C ◁ αA.counit.hom ⊗≫ 𝟙 C =
      𝟙 _ ⊗≫ α₁.inv ◁ N.hom ⊗≫ α₁.counit.hom ▷ C ⊗≫ 𝟙 C := by
    calc _ = 𝟙 _ ⊗≫ M.inv ▷ αA.hom ⊗≫
          (C ◁ αA.counit.hom ≫ (ρ_ C).hom ≫ (λ_ C).inv) ⊗≫ 𝟙 C := by bicategory
      _ = 𝟙 _ ⊗≫ (M.inv ≫ M.hom) ▷ αA.hom ⊗≫ α₁.inv ◁ N.hom ⊗≫ α₁.counit.hom ▷ C ⊗≫ 𝟙 C := by
        rw [hm]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hz' : 𝟙 (α₁.hom ≫ C) ⊗≫ α₁.unit.hom ▷ (α₁.hom ≫ C) ⊗≫
      α₁.hom ◁ α₁.counit.hom ▷ C ⊗≫ 𝟙 (α₁.hom ≫ C) = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ α₁.unit.hom ▷ (α₁.hom ≫ C) ⊗≫
          ((α_ α₁.hom α₁.inv α₁.hom).hom ≫ α₁.hom ◁ α₁.counit.hom ≫ (ρ_ α₁.hom).hom) ▷ C ⊗≫
            𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (α₁.unit.hom ≫ α₁.unit.inv) ▷ α₁.hom ▷ C ⊗≫ 𝟙 _ := by rw [← hz]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ A₁ ◁ α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          s.hom ▷ (lam.inv ≫ α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          lam.inv ◁ (M.inv ▷ (A₃ ≫ A₄ ≫ A₅) ≫
            (C ≫ αA.inv) ◁ A₃ ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫ αC ◁ η.hom ▷ (T ≫ L) ⊗≫
              𝟙 (αC ≫ U ≫ V ≫ T ≫ L))) ⊗≫
          lam.inv ◁ C ◁ ((αA.inv ◁ π.hom ⊗≫ αA.counit.hom ▷ αB ⊗≫ 𝟙 αB) ▷ (V ≫ T ≫ L) ≫
            αB ◁ K.hom) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          (s.hom ▷ (lam.inv ≫ α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ≫
            𝟙 P₀ ◁ lam.inv ◁ α₁.inv ◁ A₂ ◁ A₃ ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫
              αC ◁ η.hom ▷ (T ≫ L) ⊗≫
              𝟙 (αC ≫ U ≫ V ≫ T ≫ L))) ⊗≫
          lam.inv ◁ (M.inv ▷ (A₃ ≫ αC ≫ U ≫ V ≫ T ≫ L) ≫
            (C ≫ αA.inv) ◁ A₃ ◁ αC ◁ U ◁ K.hom) ⊗≫
          lam.inv ◁ C ◁ (αA.inv ◁ π.hom ⊗≫ αA.counit.hom ▷ αB) ▷ H ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (θ := K.hom), ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          A₁ ◁ α₁.hom ◁ (lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ≫
            (lam.hom ≫ lam.inv) ◁ α₁.inv ◁ A₂ ◁ A₃ ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫
              αC ◁ η.hom ▷ (T ≫ L) ⊗≫
              𝟙 (αC ≫ U ≫ V ≫ T ≫ L))) ⊗≫
          (s.hom ▷ (lam.inv ≫ α₁.inv ≫ A₂ ≫ A₃ ≫ αC ≫ U ≫ V ≫ T ≫ L) ≫
            𝟙 P₀ ◁ lam.inv ◁ α₁.inv ◁ A₂ ◁ A₃ ◁ αC ◁ U ◁ K.hom) ⊗≫
          lam.inv ◁ (M.inv ▷ ((A₃ ≫ αC ≫ U) ≫ H) ≫
            (C ≫ αA.inv) ◁ (π.hom ▷ H)) ⊗≫
          lam.inv ◁ C ◁ αA.counit.hom ▷ (αB ≫ H) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η := s.hom), ← whisker_exchange (η := M.inv)
        (θ := A₃ ◁ αC ◁ U ◁ K.hom)]
      bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ (α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ≫
            (α₁.hom ≫ α₁.inv) ◁ A₂ ◁ A₃ ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫
              αC ◁ η.hom ▷ (T ≫ L) ⊗≫
              𝟙 (αC ≫ U ≫ V ≫ T ≫ L))) ⊗≫
          A₁ ◁ α₁.hom ◁ (lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ A₃ ≫ αC ≫ U ≫ V ≫ T ≫ L) ≫
            (lam.hom ≫ lam.inv) ◁ α₁.inv ◁ A₂ ◁ A₃ ◁ αC ◁ U ◁ K.hom) ⊗≫
          (s.hom ▷ (lam.inv ≫ α₁.inv ≫ A₂ ≫ (A₃ ≫ αC ≫ U) ≫ H) ≫
            𝟙 P₀ ◁ lam.inv ◁ α₁.inv ◁ A₂ ◁ (π.hom ▷ H)) ⊗≫
          lam.inv ◁ (𝟙 ((α₁.inv ≫ A₂) ≫ αA.hom) ⊗≫ M.inv ▷ αA.hom ⊗≫ C ◁ αA.counit.hom ⊗≫
            𝟙 C) ▷ (αB ≫ H) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ (A₂ ◁ A₃ ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫ αC ◁ η.hom ▷ (T ≫ L) ⊗≫
              𝟙 (αC ≫ U ≫ V ≫ T ≫ L))) ⊗≫
          A₁ ◁ (α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ αC ≫ U ≫ V ≫ T ≫ L) ≫
            (α₁.hom ≫ α₁.inv) ◁ A₂ ◁ A₃ ◁ αC ◁ U ◁ K.hom) ⊗≫
          A₁ ◁ α₁.hom ◁ (lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ (A₃ ≫ αC ≫ U) ≫ H) ≫
            (lam.hom ≫ lam.inv) ◁ α₁.inv ◁ A₂ ◁ (π.hom ▷ H)) ⊗≫
          (s.hom ▷ (lam.inv ≫ α₁.inv ≫ (A₂ ≫ αA.hom) ≫ αB ≫ H) ≫
            𝟙 P₀ ◁ lam.inv ◁ α₁.inv ◁ (N.hom ▷ (αB ≫ H))) ⊗≫
          lam.inv ◁ α₁.counit.hom ▷ C ▷ (αB ≫ H) ⊗≫ 𝟙 _ := by
      conv_lhs => rw [← whisker_exchange, ← whisker_exchange, ← whisker_exchange, hm']
      bicategory
    _ = 𝟙 _ ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫ αC ◁ η.hom ▷ (T ≫ L) ⊗≫
            (αC ≫ U) ◁ K.hom) ⊗≫
          A₁ ◁ (α₁.unit.hom ▷ (A₂ ≫ (A₃ ≫ αC ≫ U) ≫ H) ≫
            (α₁.hom ≫ α₁.inv) ◁ A₂ ◁ (π.hom ▷ H)) ⊗≫
          A₁ ◁ α₁.hom ◁ (lam.unit.hom ▷ (α₁.inv ≫ (A₂ ≫ αA.hom) ≫ αB ≫ H) ≫
            (lam.hom ≫ lam.inv) ◁ α₁.inv ◁ (N.hom ▷ (αB ≫ H))) ⊗≫
          (s.hom ▷ (lam.inv ≫ ((α₁.inv ≫ α₁.hom) ≫ C) ≫ αB ≫ H) ≫
            𝟙 P₀ ◁ lam.inv ◁ ((α₁.counit.hom ▷ C) ▷ (αB ≫ H))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫ αC ◁ η.hom ▷ (T ≫ L) ⊗≫
            (αC ≫ U) ◁ K.hom) ⊗≫
          (A₁ ≫ A₂) ◁ π.hom ▷ H ⊗≫
          A₁ ◁ (α₁.unit.hom ▷ ((A₂ ≫ αA.hom) ≫ αB ≫ H) ≫
            (α₁.hom ≫ α₁.inv) ◁ (N.hom ▷ (αB ≫ H))) ⊗≫
          A₁ ◁ α₁.hom ◁ (lam.unit.hom ▷ (((α₁.inv ≫ α₁.hom) ≫ C) ≫ αB ≫ H) ≫
            (lam.hom ≫ lam.inv) ◁ ((α₁.counit.hom ▷ C) ▷ (αB ≫ H))) ⊗≫
          s.hom ▷ (lam.inv ≫ C ≫ αB ≫ H) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫ αC ◁ η.hom ▷ (T ≫ L) ⊗≫
            (αC ≫ U) ◁ K.hom) ⊗≫
          (A₁ ≫ A₂) ◁ π.hom ▷ H ⊗≫ A₁ ◁ N.hom ▷ (αB ≫ H) ⊗≫
          A₁ ◁ (𝟙 (α₁.hom ≫ C) ⊗≫ α₁.unit.hom ▷ (α₁.hom ≫ C) ⊗≫
            α₁.hom ◁ α₁.counit.hom ▷ C ⊗≫ 𝟙 (α₁.hom ≫ C)) ▷ (αB ≫ H) ⊗≫
          A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (C ≫ αB ≫ H) ⊗≫
          s.hom ▷ (lam.inv ≫ C ≫ αB ≫ H) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = _ := by rw [hz']; bicategory

/-- The squares of the steps of a zigzag compose to the zigzag with the inverse equivalences
inserted. -/
theorem comp_zigzag_steps {P₀ P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ R : B} {A₁ : P₀ ⟶ P₁} {A₂ : P₁ ⟶ P₂}
    {A₃ : P₂ ⟶ P₃} {A₄ : P₃ ⟶ P₄} {A₅ : P₄ ⟶ P₀} {α₁ : P₁ ≌ Q₁} {lam : Q₁ ≌ P₀} {C : Q₁ ⟶ Q₂}
    {αA : P₂ ≌ Q₂} {αB : Q₂ ⟶ R} {αC : P₃ ⟶ Q₃} {U : Q₃ ⟶ R} {V : R ⟶ Q₃} {αD : P₄ ⟶ Q₄}
    {T : Q₃ ⟶ Q₄} {L : Q₄ ⟶ P₀} {H : R ⟶ P₀} {F G W : P₀ ⟶ _}
    (C₅ : A₁ ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅ ≅ F) (s : A₁ ≫ α₁.hom ≫ lam.hom ≅ 𝟙 P₀)
    (N : BicatSquare α₁.hom αA.hom A₂ C) (π : A₃ ≫ αC ≫ U ≅ αA.hom ≫ αB)
    (N₄ : A₄ ≫ αD ≅ αC ≫ T) (r : A₅ ≅ αD ≫ L) (η : 𝟙 Q₃ ≅ U ≫ V) (K : V ≫ T ≫ L ≅ H)
    (τ : lam.inv ≫ C ≫ αB ≅ W) (E₄ : BicatSquare U L T H)
    (hE₄ : E₄.hom = 𝟙 _ ⊗≫ η.hom ▷ (T ≫ L) ⊗≫ U ◁ K.hom)
    (E : 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ (H ≫ 𝟙 P₀) ≫ 𝟙 P₀ ≅ G) :
    (changeSides C₅ E (BicatSquare.comp (s ≪≫ (λ_ _).symm)
      (BicatSquare.comp (BicatSquare.paste N
          (changeSides (Iso.refl _) τ (equivalenceSquare lam C αB)))
        (BicatSquare.comp (π ≪≫ (ρ_ _).symm)
          (BicatSquare.comp (BicatSquare.paste N₄ (changeSides (Iso.refl _) (ρ_ _).symm E₄))
            (ρ_ _ ≪≫ r ≪≫ (ρ_ _).symm)))))).hom =
      (ρ_ F).hom ≫ C₅.inv ≫
        ((ρ_ A₁).inv ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫ A₁ ◁ α₁.unit.hom ▷ (A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          s.hom ▷ (lam.inv ≫ α₁.inv ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫
          lam.inv ◁ N.mate.inv ▷ (A₃ ≫ A₄ ≫ A₅) ⊗≫
          (lam.inv ≫ C ≫ αA.inv ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫
            αC ◁ η.hom ▷ (T ≫ L)) ⊗≫
          (lam.inv ≫ C) ◁ (αA.inv ◁ π.hom ⊗≫ αA.counit.hom ▷ αB) ▷ (V ≫ T ≫ L) ⊗≫
          (lam.inv ≫ C ≫ αB) ◁ K.hom) ⊗≫ τ.hom ▷ H ⊗≫
          𝟙 (𝟙 P₀ ≫ 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ (H ≫ 𝟙 P₀) ≫ 𝟙 P₀) ≫
        𝟙 P₀ ◁ E.hom := by
  rw [zigzag_steps s N π N₄ r η K]
  dsimp [equivalenceSquare, whiskerLeftIso, whiskerRightIso]
  rw [hE₄]
  calc
    _ = 𝟙 _ ⊗≫ C₅.inv ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ (A₄ ◁ r.hom ⊗≫ N₄.hom ▷ L ⊗≫
            αC ◁ η.hom ▷ (T ≫ L) ⊗≫ (αC ≫ U) ◁ K.hom) ⊗≫
          (A₁ ≫ A₂) ◁ π.hom ▷ H ⊗≫ A₁ ◁ N.hom ▷ (αB ≫ H) ⊗≫
          A₁ ◁ α₁.hom ◁ lam.unit.hom ▷ (C ≫ αB ≫ H) ⊗≫
          ((A₁ ≫ α₁.hom ≫ lam.hom) ◁ (τ.hom ▷ H) ≫ s.hom ▷ (W ≫ H)) ⊗≫
          𝟙 (𝟙 P₀ ≫ 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ (H ≫ 𝟙 P₀) ≫ 𝟙 P₀) ≫ 𝟙 P₀ ◁ E.hom := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The inverse of a left unitor, tensored, cancels the left unit cell's other side. -/
def leftUnitorInvCounit (x y : M) :
    tensorHom (leftUnitor x).inv (𝟙 y) ≫ (associator unit x y).hom ≫
        (leftUnitor (tensorObj x y)).hom ≅ 𝟙 (tensorObj x y) :=
  whiskerLeftIso _ (leftUnit x y).symm ≪≫
    ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight y).counit

/-- The tensored inverse of a left unitor, by the units of the associator and of a left unitor. -/
theorem leftUnitorInvTensor_hom (x y : M) :
    (leftUnitorInvTensor x y).hom =
      (ρ_ (tensorHom (leftUnitor x).inv (𝟙 y))).inv ≫
        tensorHom (leftUnitor x).inv (𝟙 y) ◁ (associator unit x y).unit.hom ⊗≫
        tensorHom (leftUnitor x).inv (𝟙 y) ◁ (associator unit x y).hom ◁
          (leftUnitor (tensorObj x y)).unit.hom ▷ (associator unit x y).inv ⊗≫
        (leftUnitorInvCounit x y).hom ▷
          ((leftUnitor (tensorObj x y)).inv ≫ (associator unit x y).inv) ≫ (λ_ _).hom := by
  dsimp [leftUnitorInvCounit, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The square of the inverse associator in the first variable is the mate of that of the
associator. -/
theorem associatorInvNatFirst_eq_mate {x x' : M} (f : x ⟶ x') (y z : M) :
    associatorInvNatFirst f y z = BicatSquare.mate (associatorNatFirst f y z) := by
  have e₁ : associatorNatFirst f y z =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl _) (tensorId y z))
        (associatorNat f (𝟙 y) (𝟙 z)) := by
    ext
    simp
  rw [e₁, BicatSquare.mate_changeSides]
  ext
  simp

/-- The zigzag at the head undone, in elementary steps. -/
theorem zigzagSndHead_inv {x y : M} (e : tensorObj x y ⟶ unit) (c : unit ⟶ tensorObj y x) (z : M) :
    (zigzagSndHead e c z).inv =
      (comp₅TensorRight (leftUnitor y).inv (tensorHom c (𝟙 y)) (associator y x y).hom
        (tensorHom (𝟙 y) e) (rightUnitor y).inv z).inv ≫
      ((ρ_ (tensorHom (leftUnitor y).inv (𝟙 z))).inv ▷
          (tensorHom (tensorHom c (𝟙 y)) (𝟙 z) ≫ tensorHom (associator y x y).hom (𝟙 z) ≫
            tensorHom (tensorHom (𝟙 y) e) (𝟙 z) ≫ tensorHom (rightUnitor y).inv (𝟙 z)) ⊗≫
        tensorHom (leftUnitor y).inv (𝟙 z) ◁ (associator unit y z).unit.hom ▷
          (tensorHom (tensorHom c (𝟙 y)) (𝟙 z) ≫ tensorHom (associator y x y).hom (𝟙 z) ≫
            tensorHom (tensorHom (𝟙 y) e) (𝟙 z) ≫ tensorHom (rightUnitor y).inv (𝟙 z)) ⊗≫
        tensorHom (leftUnitor y).inv (𝟙 z) ◁ (associator unit y z).hom ◁
          (leftUnitor (tensorObj y z)).unit.hom ▷ ((associator unit y z).inv ≫
            tensorHom (tensorHom c (𝟙 y)) (𝟙 z) ≫ tensorHom (associator y x y).hom (𝟙 z) ≫
              tensorHom (tensorHom (𝟙 y) e) (𝟙 z) ≫ tensorHom (rightUnitor y).inv (𝟙 z)) ⊗≫
        (leftUnitorInvCounit y z).hom ▷ ((leftUnitor (tensorObj y z)).inv ≫
          (associator unit y z).inv ≫ tensorHom (tensorHom c (𝟙 y)) (𝟙 z) ≫
            tensorHom (associator y x y).hom (𝟙 z) ≫
              tensorHom (tensorHom (𝟙 y) e) (𝟙 z) ≫ tensorHom (rightUnitor y).inv (𝟙 z)) ⊗≫
        (leftUnitor (tensorObj y z)).inv ◁ (associatorInvNatFirst c y z).inv ▷
          (tensorHom (associator y x y).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 y) e) (𝟙 z) ≫
            tensorHom (rightUnitor y).inv (𝟙 z)) ⊗≫
        ((leftUnitor (tensorObj y z)).inv ≫ tensorHom c (𝟙 (tensorObj y z)) ≫
            (associator (tensorObj y x) y z).inv ≫ tensorHom (associator y x y).hom (𝟙 z)) ◁
          (tensorHom (tensorHom (𝟙 y) e) (𝟙 z) ◁ (rightUnitorInvTensor y z).hom ⊗≫
            (associatorNatSecond y e z).hom ▷ tensorHom (𝟙 y) (leftUnitor z).hom ⊗≫
            (associator y (tensorObj x y) z).hom ◁
              (WeakInverse.tensorLeft y (.ofEquivalence (associator x y z))).unit.hom ▷
                (tensorHom (𝟙 y) (tensorHom e (𝟙 z)) ≫
                  tensorHom (𝟙 y) (leftUnitor z).hom)) ⊗≫
        ((leftUnitor (tensorObj y z)).inv ≫ tensorHom c (𝟙 (tensorObj y z))) ◁
          ((associator (tensorObj y x) y z).inv ◁ (pentagonator y x y z).hom ⊗≫
            (associator (tensorObj y x) y z).counit.hom ▷
              (associator y x (tensorObj y z)).hom) ▷
            (tensorHom (𝟙 y) (associator x y z).inv ≫ tensorHom (𝟙 y) (tensorHom e (𝟙 z)) ≫
              tensorHom (𝟙 y) (leftUnitor z).hom) ⊗≫
        ((leftUnitor (tensorObj y z)).inv ≫ tensorHom c (𝟙 (tensorObj y z)) ≫
            (associator y x (tensorObj y z)).hom) ◁
          (comp₃TensorLeft y (associator x y z).inv (tensorHom e (𝟙 z))
            (leftUnitor z).hom).hom) ⊗≫ 𝟙 _ := by
  have hU := leftUnitorInvTensor_hom y z
  simp only [zigzagSndHead, Iso.symm_inv]
  generalize comp₅TensorRight (leftUnitor y).inv (tensorHom c (𝟙 y)) (associator y x y).hom
    (tensorHom (𝟙 y) e) (rightUnitor y).inv z = C₅
  generalize leftUnitorInvTensor y z = U at hU ⊢
  generalize rightUnitorInvTensor y z = r
  generalize associatorInvNatFirst c y z = N'
  generalize associatorNatSecond y e z = N₄
  generalize comp₃TensorLeft y (associator x y z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom = K
  dsimp [pentagonatorSplit, bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso,
    whiskerRightIso]
  rw [hU]
  bicategory

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M}
variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

variable (obj e c) in
/-- The reading of the zigzag on the second letter. -/
@[reducible]
def zigzagSndReading : PathReading obj (ElbowLayer a b) (ElbowLayer.eval obj e c) (.of b) (.of b)
    (SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b))) :=
  (leftUnitorInv (.of b)).comp ((((coev obj e c).comp (swap a b)).tensor (id (.of b))).comp
    ((assoc (.of b) (.of a) (.of b)).comp (((id (.of b)).tensor (ev obj e c)).comp
      (rightUnitorInv (.of b)))))

variable (obj) in
/-- The reading of the first step of the zigzag on the second letter, without identities. -/
def sndStep₁ (b : O) (l : List O) :
    BicatSquare (𝟙 (nest obj (b :: l)))
      ((associator unit (obj b) (nest obj l)).hom ≫
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (b :: l))).hom)
      (tensorHom (SymmetricMonoidalBicategoryData.leftUnitor (obj b)).inv (𝟙 (nest obj l)))
      (𝟙 (nest obj (b :: l))) :=
  whiskerLeftIso _ (leftUnit (obj b) (nest obj l)).symm ≪≫
    ((WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.leftUnitor (obj b))).tensorRight
      (nest obj l)).counit ≪≫ (λ_ _).symm

variable (obj e c) in
/-- The reading of the second step of the zigzag on the second letter, without identities. -/
def sndStep₂ (l : List O) :=
  BicatSquare.paste (associatorNatFirst (c ≫ braiding (obj a) (obj b)) (obj b) (nest obj l))
    (coevSwapSquare obj e c (b :: l))

variable (obj) in
/-- The reading of the third step of the zigzag on the second letter, without identities. -/
def sndStep₃ (a b : O) (l : List O) :
    BicatSquare
      ((associator (tensorObj (obj b) (obj a)) (obj b) (nest obj l)).hom ≫
        (associator (obj b) (obj a) (nest obj (b :: l))).hom)
      ((associator (obj b) (tensorObj (obj a) (obj b)) (nest obj l)).hom ≫
        tensorHom (𝟙 (obj b)) (associator (obj a) (obj b) (nest obj l)).hom)
      (tensorHom (associator (obj b) (obj a) (obj b)).hom (𝟙 (nest obj l))) (𝟙 _) :=
  pentagonator (obj b) (obj a) (obj b) (nest obj l) ≪≫ (ρ_ _).symm

variable (obj e c) in
/-- The reading of the fourth step of the zigzag on the second letter, without identities. -/
def sndStep₄ (l : List O) :=
  BicatSquare.paste (associatorNat (𝟙 (obj b)) e (𝟙 (nest obj l)))
    (BicatSquare.changeSides (Iso.refl _)
      (Layers.evalLift obj (ElbowLayer.eval obj e c) b (Layers.single (.of (.ev l)))).symm
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj b)))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
            (tensorHom e (𝟙 (nest obj l)))
            (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom))))

variable (obj) in
/-- The reading of the last step of the zigzag on the second letter, without identities. -/
def sndStep₅ (b : O) (l : List O) :
    BicatSquare ((associator (obj b) unit (nest obj l)).hom ≫
        tensorHom (𝟙 (obj b)) (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom)
      (𝟙 (nest obj (b :: l)))
      (tensorHom (SymmetricMonoidalBicategoryData.rightUnitor (obj b)).inv (𝟙 (nest obj l)))
      (𝟙 (nest obj (b :: l))) :=
  whiskerLeftIso _ (middleUnit (obj b) (nest obj l)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.rightUnitor (obj b))).tensorRight
        (nest obj l)).counit _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm

section Unitors

variable {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- The inverse left unitor of a letter reads as the first step of the zigzag on it. -/
theorem isCompatible_leftUnitorInv (x : O) (l : List O) :
    BicatSquare.IsCompatible
      ((leftUnitorInv (G := G) (layerHom := layerHom) (.of x)).square l)
      (sndStep₁ obj x l) (Iso.refl _)
      (readingBesideIso unit (obj x) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l))).hom) := by
  have hl : leftUnitorNat (𝟙 (nest obj (x :: l))) = _ :=
    isTransformation.leftUnitorNat_id' _
  simp only [BicatSquare.IsCompatible]
  dsimp [leftUnitorInv, inverseSquare, leftUnitIso, sndStep₁, readingBesideIso,
    whiskerLeftIso, whiskerRightIso]
  rw [hl]
  simp [BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]

/-- The inverse right unitor of a letter reads as the last step of the zigzag on it. -/
theorem isCompatible_rightUnitorInv (x : O) (l : List O) :
    BicatSquare.IsCompatible
      ((rightUnitorInv (G := G) (layerHom := layerHom) (.of x)).square l)
      (sndStep₅ obj x l)
      (readingAfterIso (obj x) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom) (Iso.refl _) := by
  simp only [BicatSquare.IsCompatible]
  dsimp [rightUnitorInv, inverseSquare, rightUnitIso, sndStep₅, readingAfterIso,
    whiskerLeftIso, whiskerRightIso]
  bicategory

end Unitors

/-- The square of the zigzag on the second letter is composed of its five steps. -/
theorem square_zigzagSndReading (l : List O) :
    (zigzagSndReading obj e c).square l =
      BicatSquare.changeSides (compTensorRight _ _ _)
        (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
        (BicatSquare.comp (sndStep₁ obj b l)
          (BicatSquare.changeSides (compTensorRight _ _ _)
            (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
            (BicatSquare.comp (sndStep₂ obj e c l)
              (BicatSquare.changeSides (compTensorRight _ _ _)
                (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                (BicatSquare.comp (sndStep₃ obj a b l)
                  (BicatSquare.changeSides (compTensorRight _ _ _)
                    (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                    (BicatSquare.comp (sndStep₄ obj e c l) (sndStep₅ obj b l)))))))) := by
  have h₁ := isCompatible_leftUnitorInv (G := ElbowLayer a b)
    (layerHom := ElbowLayer.eval obj e c) b l
  have h₅ := isCompatible_rightUnitorInv (G := ElbowLayer a b)
    (layerHom := ElbowLayer.eval obj e c) b l
  have h₃ : BicatSquare.IsCompatible
      ((assoc (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c)
        (.of b) (.of a) (.of b)).square l)
      (sndStep₃ obj a b l)
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj b) (obj a)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj b) (obj a) (nest obj (b :: l))))
      (whiskerLeftIso _ (ρ_ _ ≪≫
        tensorIso (Iso.refl _) (associatorReadingIso (obj a) (obj b) (nest obj l)))) := by
    exact isCompatible_assoc b a b l
  have h₄ : BicatSquare.IsCompatible
      (((id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of b)).tensor
        (ev obj e c)).square l)
      (sndStep₄ obj e c l)
      (whiskerLeftIso _ (ρ_ _ ≪≫
        tensorIso (Iso.refl _) (associatorReadingIso (obj a) (obj b) (nest obj l))))
      (readingAfterIso (obj b) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom) := by
    have h := (isCompatible_id_tensor (ev obj e c) b l).trans
      ((((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (obj b)))).tensor
        (BicatSquare.isCompatible_changeEnds _ _ _).symm).changeSides _ _).pasteLeft _)
    refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mpr h
    · ext
      simp [readingAfterIso]
    · ext
      simp [readingAfterIso, tensorIso_refl]
  have h₂ : BicatSquare.IsCompatible
      ((((coev obj e c).comp (swap a b)).tensor (id (.of b))).square l)
      (sndStep₂ obj e c l)
      (readingBesideIso unit (obj b) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (b :: l))).hom)
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj b) (obj a)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj b) (obj a) (nest obj (b :: l)))) := by
    have h := (isCompatible_tensor_id ((coev obj e c).comp (swap a b)) b l).trans
      ((isCompatible_coev_comp_swap (e := e) (c := c) (b :: l)).pasteLeft
        (associatorNatFirst (c ≫ braiding (obj a) (obj b)) (obj b) (nest obj l)))
    have ht := LayerReading.isNatural_tensorPathSquare_nil
      (((coev obj e c).comp (swap a b)).square (b :: l))
    change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
    rw [← ht.eq_of_id] at h
    refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mpr h
    · ext
      simp [readingBesideIso]
    · ext
      simp [readingBesideIso]
  suffices h : BicatSquare.IsCompatible ((zigzagSndReading obj e c).square l)
      (BicatSquare.changeSides (compTensorRight _ _ _)
        (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
        (BicatSquare.comp (sndStep₁ obj b l)
          (BicatSquare.changeSides (compTensorRight _ _ _)
            (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
            (BicatSquare.comp (sndStep₂ obj e c l)
              (BicatSquare.changeSides (compTensorRight _ _ _)
                (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                (BicatSquare.comp (sndStep₃ obj a b l)
                  (BicatSquare.changeSides (compTensorRight _ _ _)
                    (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                    (BicatSquare.comp (sndStep₄ obj e c l) (sndStep₅ obj b l)))))))))
      (Iso.refl _) (Iso.refl _) by
    simp only [BicatSquare.IsCompatible, Iso.refl_hom, Bicategory.whiskerLeft_id,
      id_whiskerRight, Category.id_comp, Category.comp_id] at h
    exact Iso.ext h.symm
  exact (h₁.comp ((h₂.comp ((h₃.comp ((h₄.comp h₅).changeSides _ _)).changeSides _ _)).changeSides
    _ _)).changeSides _ _

/-- The first step cancels the inverse of a left unitor. -/
theorem sndStep₁_eq (b : O) (l : List O) :
    sndStep₁ obj b l = leftUnitorInvCounit (obj b) (nest obj l) ≪≫ (λ_ _).symm := by
  ext
  simp [sndStep₁, leftUnitorInvCounit, whiskerLeftIso]

/-- The last step is the tensored inverse of a right unitor. -/
theorem sndStep₅_eq (b : O) (l : List O) :
    sndStep₅ obj b l =
      ρ_ _ ≪≫ rightUnitorInvTensor (obj b) (nest obj l) ≪≫ (ρ_ _).symm := by
  ext
  dsimp [sndStep₅, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The second step inserts the inverse of a left unitor, up to turning the coevaluation. -/
theorem sndStep₂_eq (l : List O) :
    sndStep₂ obj e c l =
      BicatSquare.paste (associatorNatFirst (c ≫ braiding (obj a) (obj b)) (obj b) (nest obj l))
        (BicatSquare.changeSides (Iso.refl _)
          ((coevHeadTurn c (nest obj (b :: l))).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm)
          (BicatSquare.equivalenceSquare
            (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (b :: l)))
            (tensorHom (c ≫ braiding (obj a) (obj b)) (𝟙 (nest obj (b :: l))))
            (associator (obj b) (obj a) (nest obj (b :: l))).hom)) := by
  exact congrArg _ (coevSwapSquare_eq (b :: l))

/-- The fourth step inserts the inverse of an associator behind a letter. -/
theorem sndStep₄_eq (l : List O) :
    sndStep₄ obj e c l =
      BicatSquare.paste (associatorNat (𝟙 (obj b)) e (𝟙 (nest obj l)))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj b)))
            (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
              (tensorHom e (𝟙 (nest obj l)))
              (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom))) := by
  refine congrArg _ ?_
  rw [BicatSquare.tensor_id_changeSides, BicatSquare.changeSides_changeSides, tensorIso_refl,
    Iso.refl_trans]
  congr 1
  ext
  have h := compTensorLeft_comp_id (obj b) (evHead e (nest obj l))
  have hc : tensorHom₂ (𝟙 (𝟙 (obj b))) (ρ_ (evHead e (nest obj l))).inv ≫
      tensorHom₂ (𝟙 (𝟙 (obj b))) (ρ_ (evHead e (nest obj l))).hom = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Iso.inv_hom_id, HomFunctor.tensorHom₂_id]
  change tensorHom₂ (𝟙 (𝟙 (obj b))) (ρ_ (evHead e (nest obj l))).inv ≫
    (compTensorLeft (obj b) (evHead e (nest obj l)) (𝟙 _)).inv ≫
      _ ◁ (tensorId (obj b) (nest obj l)).hom = _
  simp only [Iso.symm_hom]
  rw [← cancel_mono (ρ_ (tensorHom (𝟙 (obj b)) (evHead e (nest obj l)))).hom, Iso.inv_hom_id,
    Category.assoc, Category.assoc]
  nth_rewrite 1 [← h]
  rw [whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc, hc]

/-- The zigzag on the second letter is read as the straightened zigzag at the head, undone. -/
theorem square_zigzagSndReading_eq (l : List O) :
    (zigzagSndReading obj e c).square l =
      ρ_ _ ≪≫ (zigzagSndHead e (c ≫ braiding (obj a) (obj b)) (nest obj l)).symm ≪≫
        whiskerRightIso (coevHeadTurn c (nest obj (b :: l))).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm) ≪≫ (λ_ _).symm := by
  rw [square_zigzagSndReading, sndStep₂_eq, sndStep₄_eq]
  have h₁ := sndStep₁_eq (obj := obj) b l
  have h₅ := sndStep₅_eq (obj := obj) b l
  have hT := tensor_id_equivalenceSquare (obj b) (associator (obj a) (obj b) (nest obj l))
    (tensorHom e (𝟙 (nest obj l))) (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom
  refine (BicatSquare.changeSides_comp₅ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [h₁, h₅]
  refine Iso.ext ((BicatSquare.comp_zigzag_steps
    (comp₅TensorRight (SymmetricMonoidalBicategoryData.leftUnitor (obj b)).inv
      (tensorHom (c ≫ braiding (obj a) (obj b)) (𝟙 (obj b)))
      (associator (obj b) (obj a) (obj b)).hom (tensorHom (𝟙 (obj b)) e)
      (SymmetricMonoidalBicategoryData.rightUnitor (obj b)).inv (nest obj l))
    (leftUnitorInvCounit (obj b) (nest obj l)) _
    (pentagonator (obj b) (obj a) (obj b) (nest obj l))
    (associatorNatSecond (obj b) e (nest obj l)) (rightUnitorInvTensor (obj b) (nest obj l))
    _ _ _ _ hT _).trans ?_)
  rw [← associatorInvNatFirst_eq_mate]
  simp only [Iso.trans_hom, Iso.symm_hom, zigzagSndHead_inv]
  dsimp [bicategoricalIsoComp, bicategoricalIso, Layers.single, Layers.append, Layers.evalAppend,
    Layers.eval, Layer.eval, whiskerLeftIso, whiskerRightIso, leftUnitorInv, rightUnitorInv, assoc,
    inverseSquare, id, Word.reading, PathReading.tensor, PathReading.comp, Word.flatten,
    Word.liftLayers, Layers.lift, Word.eval, swap]
  bicategory

/-- A cusp on the second letter matches the move that straightens its zigzag. -/
theorem isNatural_zigzagSnd
    (φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))
    (l : List O) :
    BicatSquare.IsNatural ((zigzagSndReading obj e c).square l)
      ((id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of b)).square l)
      (tensorHom₂ φ.hom (𝟙 (𝟙 (nest obj l))))
      ((ElbowMove.zigzagSnd l).eval (ElbowIsos.ofCusps φ' φ)).hom := by
  have h := congrArg Iso.hom (square_zigzagSndReading_eq (e := e) (c := c) l)
  simp only [BicatSquare.IsNatural, h]
  generalize hZ : zigzagSndHead e (c ≫ braiding (obj a) (obj b)) (nest obj l) = Z
  generalize hT : coevHeadTurn c (nest obj (b :: l)) = τ
  have hm : ((ElbowMove.zigzagSnd l).eval (ElbowIsos.ofCusps φ' φ)).hom =
      (coevHead c (nest obj (b :: l)) ◁ swapHead (obj a) (obj b) (nest obj (b :: l)) ◁
          (ρ_ (tensorHom (𝟙 (obj b)) (evHead e (nest obj l)))).hom) ≫ (α_ _ _ _).inv ≫
        τ.hom ▷ tensorHom (𝟙 (obj b)) (evHead e (nest obj l)) ≫ Z.hom ≫
          tensorHom₂ φ.hom (𝟙 _) ≫ (tensorId (obj b) (nest obj l)).hom := by
    subst hZ hT
    rfl
  rw [hm]
  dsimp [id, Word.reading, Word.flatten, Word.eval, BicatSquare.idSides, Layers.eval,
    Layer.eval, Layers.single, whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = (ρ_ _).hom ⊗≫ (Z.inv ≫ (τ.inv ≫ τ.hom) ▷ tensorHom (𝟙 (obj b)) (evHead e (nest obj l)) ≫
          Z.hom) ⊗≫ (tensorHom₂ φ.hom (𝟙 _) ≫ (tensorId (obj b) (nest obj l)).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      bicategory

end SymmetricMonoidalComputad.PathReading

end Canon

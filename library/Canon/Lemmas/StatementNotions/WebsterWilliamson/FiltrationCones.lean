import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationUnique

/-!
# Uniqueness of filtrations with the same weights

Two finite filtrations of the same object of a triangulated category are compared from above. If all
maps between their steps over the next step are isomorphisms, then the filtrations are isomorphic.

## Main results

* `WebsterWilliamson.SpectralObject.nonempty_iso_of_isIso`
-/

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let two triangles have isomorphic middle terms, so that the first term of one has no map to the
last term of the other. If the maps of the first terms over the middle terms are isomorphisms, then
all terms are isomorphic. -/
theorem nonempty_iso_of_distTriang {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    {c : X₃ ⟶ X₁⟦(1 : ℤ)⟧} {a' : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ Y₃} {c' : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧}
    (hX : Triangle.mk a b c ∈ distTriang C) (hY : Triangle.mk a' b' c' ∈ distTriang C)
    (u : X₂ ≅ Y₂) (h₀ : ∀ f : X₁ ⟶ Y₃, f = 0)
    (h : ∀ (f : X₁ ⟶ Y₁) (a' : Y₁ ⟶ X₂) (b' : X₂ ⟶ Y₃), Triangle.mk a' b' c' ∈ distTriang C →
      f ≫ a' = a → IsIso f) : Nonempty (X₁ ≅ Y₁) ∧ Nonempty (X₃ ≅ Y₃) := by
  obtain ⟨f, hf⟩ : ∃ f : X₁ ⟶ Y₁, a ≫ u.hom = f ≫ a' :=
    Triangle.coyoneda_exact₂ _ hY (a ≫ u.hom) (h₀ _)
  have : IsIso f := h f (a' ≫ u.inv) (u.hom ≫ b') (isomorphic_distinguished _ hY _
    (Triangle.isoMk _ _ (.refl _) u (.refl _) (show (a' ≫ u.inv) ≫ u.hom = 𝟙 Y₁ ≫ a' by simp)
      (Category.comp_id (u.hom ≫ b')) (show c' ≫ (𝟙 Y₁)⟦(1 : ℤ)⟧' = 𝟙 Y₃ ≫ c' by simp)))
      (by rw [← Category.assoc, ← hf, Category.assoc, u.hom_inv_id, Category.comp_id])
  obtain ⟨g, hg, hg'⟩ := complete_distinguished_triangle_morphism _ _ hX hY f u.hom hf
  exact ⟨⟨asIso f⟩, ⟨@asIso _ _ _ _ g
    (isIso₃_of_isIso₁₂ ⟨f, u.hom, g, hf, hg, hg'⟩ hX hY this u.isIso_hom)⟩⟩

/-- **Uniqueness of filtrations**, by induction from above. -/
theorem nonempty_iso_of_isIso {W W' : SpectralObject C EInt}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (hW' : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W'.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W'.quotient (le_top : (i : EInt) ≤ ⊤)))
    (h₀ : ∀ i j, i < j → ∀ f : W.graded i ⟶ W'.graded j, f = 0)
    (h₁ : ∀ i j, i < j → ∀ f : (W.graded i)⟦(1 : ℤ)⟧ ⟶ W'.graded j, f = 0)
    (h : ∀ (i : ℤ) (f : W.quotient (bot_le : ⊥ ≤ ((i - 1 : ℤ) : EInt)) ⟶
        W'.quotient (bot_le : ⊥ ≤ ((i - 1 : ℤ) : EInt))) {X : C} {a : _ ⟶ X} {b : X ⟶ W.graded i}
      {c : _ ⟶ _} {a' : _ ⟶ X} {b' : X ⟶ W'.graded i} {c' : _ ⟶ _},
      Triangle.mk a b c ∈ distTriang C → Triangle.mk a' b' c' ∈ distTriang C → f ≫ a' = a → IsIso f)
    (e : W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ W'.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) :
    Nonempty (W ≅ W') := by
  let P (i : ℤ) := Nonempty
    (W.quotient (bot_le : ⊥ ≤ (i : EInt)) ≅ W'.quotient (bot_le : ⊥ ≤ (i : EInt)))
  have key (i : ℤ) : P i → P (i - 1) ∧ Nonempty (W.graded i ≅ W'.graded i) := by
    rintro ⟨u⟩
    have hi : ((i - 1 : ℤ) : EInt) ≤ i := WithBotTop.coe_le_coe.2 (sub_one_lt i).le
    have hT := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ ((i - 1 : ℤ) : EInt))) (homOfLE hi)
    exact nonempty_iso_of_distTriang hT (W'.triangle_distinguished (homOfLE bot_le) (homOfLE hi)) u
      ((isOrthogonal_of_graded hW hW' h₀ h₁).eq_zero le_rfl hi) fun f _ _ ↦ h i f hT
  obtain ⟨-, b, -, hb⟩ := id hW
  obtain ⟨-, b', -, hb'⟩ := id hW'
  have hP (i : ℤ) (hi : max b b' ≤ i) : P i := by
    have h₂ := (Triangle.isZero₃_iff_isIso₁ _ (W.triangle_distinguished
      (homOfLE (bot_le : ⊥ ≤ (i : EInt))) (homOfLE le_top))).1 (hb i (le_of_max_le_left hi))
    have h₃ := (Triangle.isZero₃_iff_isIso₁ _ (W'.triangle_distinguished
      (homOfLE (bot_le : ⊥ ≤ (i : EInt))) (homOfLE le_top))).1 (hb' i (le_of_max_le_right hi))
    exact ⟨@asIso _ _ _ _ _ h₂ ≪≫ e ≪≫ (@asIso _ _ _ _ _ h₃).symm⟩
  have hP' (i : ℤ) : P i := by
    rcases le_total (max b b') i with hi | hi
    · exact hP i hi
    · exact Int.leInductionDown (m := max b b') (motive := fun i _ ↦ P i) (hP _ le_rfl)
        (fun i _ hi ↦ (key i hi).1) i hi
  let g (i : ℤ) : W.graded i ≅ W'.graded i := (key i (hP' i)).2.some
  have h₂ {X X' Y Y' : C} (u : X ≅ X') (v : Y ≅ Y') (h : ∀ f : X' ⟶ Y', f = 0) (f : X ⟶ Y) :
      f = 0 := by
    rw [← cancel_epi u.inv, ← cancel_mono v.hom, comp_zero, zero_comp]
    exact h _
  have h₃ (i : ℤ) := (shiftFunctor C (1 : ℤ)).mapIso (g i).symm
  exact nonempty_iso
    (isOrthogonal_of_graded hW hW (fun i j hij ↦ h₂ (.refl _) (g j) (h₀ i j hij))
      fun i j hij ↦ h₂ (.refl _) (g j) (h₁ i j hij))
    (isOrthogonal_of_graded hW hW' h₀ h₁)
    (isOrthogonal_of_graded hW' hW (fun i j hij ↦ h₂ (g i).symm (g j) (h₀ i j hij))
      fun i j hij ↦ h₂ (h₃ i) (g j) (h₁ i j hij))
    (isOrthogonal_of_graded hW' hW' (fun i j hij ↦ h₂ (g i).symm (.refl _) (h₀ i j hij))
      fun i j hij ↦ h₂ (h₃ i) (.refl _) (h₁ i j hij)) e

end WebsterWilliamson.SpectralObject

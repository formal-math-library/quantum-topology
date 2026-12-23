import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# Cancelling a factor of a composite from compatibility

A square on invertible sides cancels from the compatibility of composites, in front and behind, and
a square turned over after a change of its sides is compatible with it turned over.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The first factor of a composite cancels from compatibility. -/
theorem IsCompatible.of_comp_left {a a' a'' b b' b'' : B} {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'}
    {w₀ w₁ : a'' ⟶ b''} {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u₁ v₁ f g} {t : BicatSquare v w₀ f' g'}
    {t₁ : BicatSquare v₁ w₁ f' g'} {p : u ≅ u₁} {q : v ≅ v₁} {r : w₀ ≅ w₁} {f₀ : a' ⟶ a}
    (i : f₀ ≫ f ≅ 𝟙 a') (hs : IsCompatible s s₁ p q)
    (h : IsCompatible (BicatSquare.comp s t) (BicatSquare.comp s₁ t₁) p r) :
    IsCompatible t t₁ q r := by
  simp only [IsCompatible] at h hs ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h
  refine whiskerLeft_injective_of_iso i ?_
  rw [← cancel_epi (α_ f f' w₀).hom,
    ← cancel_mono ((α_ f v₁ g').inv ≫ s₁.hom ▷ g' ≫ (α_ u₁ g g').hom)]
  calc
    _ = (f ≫ f') ◁ r.hom ≫ (α_ f f' w₁).hom ≫ f ◁ t₁.hom ≫ (α_ f v₁ g').inv ≫ s₁.hom ▷ g' ≫
          (α_ u₁ g g').hom := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ t.hom ⊗≫ (s.hom ≫ p.hom ▷ g) ▷ g' ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [← hs]; bicategory

/-- The second factor of a composite cancels from compatibility. -/
theorem IsCompatible.of_comp_right {a a' a'' b b' b'' : B} {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'}
    {w₀ w₁ : a'' ⟶ b''} {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u₁ v₁ f g} {t : BicatSquare v w₀ f' g'}
    {t₁ : BicatSquare v₁ w₁ f' g'} {p : u ≅ u₁} {q : v ≅ v₁} {r : w₀ ≅ w₁} {g₀ : b'' ⟶ b'}
    (i : g' ≫ g₀ ≅ 𝟙 b') (ht : IsCompatible t t₁ q r)
    (h : IsCompatible (BicatSquare.comp s t) (BicatSquare.comp s₁ t₁) p r) :
    IsCompatible s s₁ p q := by
  simp only [IsCompatible] at h ht ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h
  refine whiskerRight_injective_of_iso i ?_
  rw [← cancel_epi ((α_ f f' w₀).hom ≫ f ◁ t.hom ≫ (α_ f v g').inv),
    ← cancel_mono (α_ u₁ g g').hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ f ◁ t.hom ⊗≫ s.hom ▷ g' ⊗≫ p.hom ▷ (g ≫ g') ⊗≫ 𝟙 _ := by bicategory
    _ = ((α_ f f' w₀).hom ≫ f ◁ t.hom ≫ (α_ f v g').inv ≫ s.hom ▷ g' ≫ (α_ u g g').hom) ≫
          p.hom ▷ (g ≫ g') := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (f' ◁ r.hom ≫ t₁.hom) ⊗≫ s₁.hom ▷ g' ⊗≫ 𝟙 _ := by
      simp only [Category.assoc] at h ⊢
      rw [← h]
      bicategory
    _ = _ := by rw [ht]; bicategory

/-- A square turned over after a change of sides is compatible with it turned over. -/
theorem isCompatible_symm_changeSides {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (p : f ≅ f₁) (q : g ≅ g₁) (s : BicatSquare u v f g) :
    IsCompatible (u := f₁) (v := g₁) (u' := f) (v' := g) (BicatSquare.changeSides p q s).symm
      s.symm p.symm q.symm := by
  simp [IsCompatible]

end Canon.BicatSquare

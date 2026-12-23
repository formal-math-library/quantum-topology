import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square

/-!
# Mates of squares on chosen inverses

Taking the square on the chosen inverses of two equivalences respects changes of the sides,
identity squares and composition, and is natural in 2-cells between the sides.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' a'' b b' b'' : B} {e : a ≌ b} {e' : a' ≌ b'}
  {e'' : a'' ≌ b''} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}

/-- A square equals another with changed sides as soon as their 2-cells agree along the change. -/
theorem eq_changeSides {u : a ⟶ b} {v : a' ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ≅ f₁} {q : g ≅ g₁}
    (h : p.hom ▷ v ≫ t.hom = s.hom ≫ u ◁ q.hom) : t = changeSides p q s := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, ← h,
    inv_hom_whiskerRight_assoc]

/-- Mates are natural in 2-cells between the sides. -/
theorem mate_natural (s : BicatSquare e.hom e'.hom f g) (t : BicatSquare e.hom e'.hom f₁ g₁)
    (θ : g ⟶ g₁) (η : f ⟶ f₁) (H : η ▷ e'.hom ≫ t.hom = s.hom ≫ e.hom ◁ θ) :
    θ ▷ e'.inv ≫ t.mate.hom = s.mate.hom ≫ e.inv ◁ η := by
  have K : e.hom ◁ θ ≫ t.inv = s.inv ≫ η ▷ e'.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, H, Iso.inv_hom_id_assoc]
  dsimp [BicatSquare.mate, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ (𝟙 b ◁ (θ ▷ e'.inv) ≫ e.counit.inv ▷ (g₁ ≫ e'.inv)) ⊗≫
        e.inv ◁ t.inv ▷ e'.inv ⊗≫ e.inv ◁ f₁ ◁ e'.unit.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e'.inv) ⊗≫ e.inv ◁ ((e.hom ◁ θ ≫ t.inv) ▷ e'.inv) ⊗≫
        e.inv ◁ f₁ ◁ e'.unit.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e'.inv) ⊗≫ e.inv ◁ s.inv ▷ e'.inv ⊗≫
        e.inv ◁ (η ▷ (e'.hom ≫ e'.inv) ≫ f₁ ◁ e'.unit.inv) ⊗≫ 𝟙 _ := by
        rw [K]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A square on the chosen inverses which pastes with the square to an identity square along the
units is the mate. -/
theorem eq_mate_of_isCompatible {s : BicatSquare e.hom e'.hom f g}
    {t : BicatSquare e.inv e'.inv g f}
    (h : IsCompatible (paste s t) (id f) e.unit.symm e'.unit.symm) : t = s.mate := by
  have hz : leftZigzag e.counit.inv e.unit.inv = (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
    have := congrArg Iso.inv e.right_triangle
    rwa [rightZigzagIso_inv] at this
  simp only [IsCompatible, paste, id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at h
  have h' : (α_ e.hom g e'.inv).inv ≫ s.inv ▷ e'.inv ≫ (α_ f e'.hom e'.inv).hom ≫
      f ◁ e'.unit.inv ≫ (ρ_ f).hom =
      e.hom ◁ t.hom ≫ (α_ e.hom e.inv f).inv ≫ e.unit.inv ▷ f ≫ (λ_ f).hom := by
    simp [← cancel_mono (λ_ f).inv, h]
  ext
  dsimp [mate, whiskerLeftIso, whiskerRightIso]
  rw [h']
  symm
  calc _ = 𝟙 _ ⊗≫ (e.counit.inv ▷ (g ≫ e'.inv) ≫ (e.inv ≫ e.hom) ◁ t.hom) ⊗≫
        e.inv ◁ e.unit.inv ▷ f ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t.hom ⊗≫ leftZigzag e.counit.inv e.unit.inv ▷ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hz]; bicategory

/-- The mate of a square with changed sides. -/
theorem mate_changeSides (p : f ≅ f₁) (q : g ≅ g₁) (s : BicatSquare e.hom e'.hom f g) :
    (changeSides p q s).mate = changeSides q p s.mate :=
  eq_changeSides (mate_natural s _ q.hom p.hom (by simp))

/-- The mate of a square with identity sides has identity sides. -/
theorem mate_idSides : (idSides e.hom).mate = idSides e.inv := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  have h : leftZigzag e.counit.inv e.unit.inv = (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
    have := congrArg Iso.inv e.right_triangle
    rwa [rightZigzagIso_inv] at this
  calc _ = 𝟙 _ ⊗≫ leftZigzag e.counit.inv e.unit.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

/-- Mates commute with composition. -/
theorem mate_comp {f' : a' ⟶ a''} {g' : b' ⟶ b''} (s : BicatSquare e.hom e'.hom f g)
    (t : BicatSquare e'.hom e''.hom f' g') : (s.comp t).mate = s.mate.comp t.mate := by
  ext
  have h : rightZigzag e'.counit.inv e'.unit.inv = (ρ_ e'.hom).hom ≫ (λ_ e'.hom).inv := by
    have := congrArg Iso.inv e'.left_triangle
    rwa [leftZigzagIso_inv] at this
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc _ = 𝟙 _ ⊗≫ g ◁ e'.counit.inv ▷ (g' ≫ e''.inv) ⊗≫
        (𝟙 b ◁ ((g ≫ e'.inv) ◁ (t.inv ▷ e''.inv ⊗≫ f' ◁ e''.unit.inv)) ≫
          e.counit.inv ▷ ((g ≫ e'.inv) ≫ (f' ≫ 𝟙 a''))) ⊗≫
        e.inv ◁ s.inv ▷ (e'.inv ≫ f') ⊗≫ e.inv ◁ f ◁ e'.unit.inv ▷ f' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ (g ◁ e'.counit.inv ▷ (g' ≫ e''.inv)) ≫
          e.counit.inv ▷ (g ≫ (e'.inv ≫ e'.hom) ≫ g' ≫ e''.inv)) ⊗≫
        e.inv ◁ ((e.hom ≫ g) ◁ (e'.inv ◁ (t.inv ▷ e''.inv ⊗≫ f' ◁ e''.unit.inv)) ≫
          s.inv ▷ (e'.inv ≫ (f' ≫ 𝟙 a''))) ⊗≫
        e.inv ◁ f ◁ e'.unit.inv ▷ f' ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ g' ≫ e''.inv) ⊗≫
        e.inv ◁ ((e.hom ≫ g) ◁ (e'.counit.inv ▷ (g' ≫ e''.inv)) ≫
          s.inv ▷ ((e'.inv ≫ e'.hom) ≫ g' ≫ e''.inv)) ⊗≫
        e.inv ◁ f ◁ ((e'.hom ≫ e'.inv) ◁ (t.inv ▷ e''.inv ⊗≫ f' ◁ e''.unit.inv) ≫
          e'.unit.inv ▷ (f' ≫ 𝟙 a'')) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ g' ≫ e''.inv) ⊗≫ e.inv ◁ s.inv ▷ (g' ≫ e''.inv) ⊗≫
        e.inv ◁ f ◁ (rightZigzag e'.counit.inv e'.unit.inv ▷ (g' ≫ e''.inv)) ⊗≫
        e.inv ◁ f ◁ (t.inv ▷ e''.inv ⊗≫ f' ◁ e''.unit.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

end Canon.BicatSquare

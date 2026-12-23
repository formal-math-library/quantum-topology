import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# Squares completing given pastings

A square on invertible sides can be cancelled: for every square on the composite sides there is a
square pasting with it to that one. Naturality of squares also cancels a common second factor and
passes to squares with changed sides.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' a'' b b' b'' c c' : B}

/-- The image of an inverse up to invertible 2-cells. -/
abbrev WeakInverse.map {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) : WeakInverse (F.map f) (F.map g) where
  unit := (F.mapId a).symm ≪≫ F.map₂Iso i.unit ≪≫ F.mapComp f g
  counit := (F.mapComp g f).symm ≪≫ F.map₂Iso i.counit ≪≫ F.mapId b

namespace BicatSquare

variable {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}

/-- The second factor of a composition cancels from naturality along 2-cells whiskered by it. -/
theorem IsNatural.of_comp_right {w : a'' ⟶ b''} {f₂' : a' ⟶ a''} {g₂' : b' ⟶ b''}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u v f₁ g₁} {t : BicatSquare v w f₂' g₂'}
    {p : f ⟶ f₁} {q : g ⟶ g₁} {g₀ : b'' ⟶ b'} (i : g₂' ≫ g₀ ≅ 𝟙 b')
    (h : IsNatural (BicatSquare.comp s t) (BicatSquare.comp s₁ t) (p ▷ f₂') (q ▷ g₂')) :
    IsNatural s s₁ p q := by
  simp only [IsNatural] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h
  refine whiskerRight_injective_of_iso i ?_
  rw [← cancel_epi ((α_ f f₂' w).hom ≫ f ◁ t.hom ≫ (α_ f v g₂').inv),
    ← cancel_mono (α_ u g₁ g₂').hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ◁ t.hom ≫ p ▷ (v ≫ g₂')) ⊗≫ s₁.hom ▷ g₂' ⊗≫ 𝟙 _ := by bicategory
    _ = (p ▷ f₂') ▷ w ≫ (α_ f₁ f₂' w).hom ≫ f₁ ◁ t.hom ≫ (α_ f₁ v g₂').inv ≫ s₁.hom ▷ g₂' ≫
          (α_ u g₁ g₂').hom := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Naturality of squares with changed sides is naturality of the squares along the conjugated
2-cells. -/
theorem IsNatural.of_changeSides {f' f₁' : a ⟶ a'} {g' g₁' : b ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ≅ f'} {q : g ≅ g'} {p₁ : f₁ ≅ f₁'} {q₁ : g₁ ≅ g₁'}
    {η : f' ⟶ f₁'} {θ : g' ⟶ g₁'}
    (h : IsNatural (BicatSquare.changeSides p q s) (BicatSquare.changeSides p₁ q₁ t) η θ) :
    IsNatural s t (p.hom ≫ η ≫ p₁.inv) (q.hom ≫ θ ≫ q₁.inv) := by
  simp only [IsNatural, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom] at h ⊢
  rw [← cancel_mono (u ◁ q₁.hom)]
  simp only [comp_whiskerRight, Category.assoc, h, whiskerLeft_comp, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom, Category.comp_id]

/-- A square with its sides `u` and `v` changed along invertible 2-cells. -/
abbrev changeEnds {u' : a ⟶ b} {v' : a' ⟶ b'} (P : u ≅ u') (Q : v ≅ v')
    (s : BicatSquare u v f g) : BicatSquare u' v' f g :=
  whiskerLeftIso f Q.symm ≪≫ s ≪≫ whiskerRightIso P g

/-- A square is compatible with the square with changed sides along the changes. -/
theorem isCompatible_changeEnds {u' : a ⟶ b} {v' : a' ⟶ b'} (P : u ≅ u') (Q : v ≅ v')
    (s : BicatSquare u v f g) : IsCompatible s (changeEnds P Q s) P Q := by
  simp [IsCompatible]

/-- The square completing a square to a given pasting, when the first side has an inverse. -/
abbrev solveLeft {u₀ : b ⟶ a} {u' : b ⟶ c} {v' : b' ⟶ c'} {h : c ⟶ c'} (i : WeakInverse u u₀)
    (s : BicatSquare u v f g) (R : BicatSquare (u ≫ u') (v ≫ v') f h) : BicatSquare u' v' g h :=
  i.whiskerLeftPreimage
    ((α_ u g v').symm ≪≫ whiskerRightIso s.symm v' ≪≫ α_ f v v' ≪≫ R ≪≫ α_ u u' h)

/-- The completing square pastes to the given one. -/
theorem paste_solveLeft {u₀ : b ⟶ a} {u' : b ⟶ c} {v' : b' ⟶ c'} {h : c ⟶ c'}
    (i : WeakInverse u u₀) (s : BicatSquare u v f g)
    (R : BicatSquare (u ≫ u') (v ≫ v') f h) :
    BicatSquare.paste s (solveLeft i s R) = R := by
  ext
  simp [WeakInverse.whiskerLeft_whiskerLeftPreimage]

/-- The completing square of a square with changed sides makes the changes compatible. -/
theorem isCompatible_paste_solveLeft {u₀ : b ⟶ a} {u' : b ⟶ c} {v' : b' ⟶ c'} {h : c ⟶ c'}
    {w : a ⟶ c} {w' : a' ⟶ c'} (i : WeakInverse u u₀) (s : BicatSquare u v f g)
    (t : BicatSquare w w' f h) (P : w ≅ u ≫ u') (Q : w' ≅ v ≫ v') :
    IsCompatible t (BicatSquare.paste s (solveLeft i s (changeEnds P Q t))) P Q := by
  rw [paste_solveLeft]
  exact isCompatible_changeEnds P Q t

end BicatSquare

end Canon

import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural

/-!
# Transport of 2-cells along squares

A 2-cell between two sides of squares whose connecting side has an inverse up to invertible 2-cells
determines exactly one 2-cell between the opposite sides along which the squares are natural.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' c : B}

/-- An invertible 2-cell between composites with a 1-morphism that has an inverse comes from one
between the second factors. -/
def WeakInverse.whiskerLeftPreimage {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    {h k : b ⟶ c} (y : f ≫ h ≅ f ≫ k) : h ≅ k :=
  (λ_ h).symm ≪≫ whiskerRightIso i.counit.symm h ≪≫ α_ g f h ≪≫ whiskerLeftIso g y ≪≫
    (α_ g f k).symm ≪≫ whiskerRightIso i.counit k ≪≫ λ_ k

/-- Whiskering the preimage gives back the 2-cell. -/
theorem WeakInverse.whiskerLeft_whiskerLeftPreimage {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) {h k : b ⟶ c} (y : f ≫ h ≅ f ≫ k) :
    f ◁ (i.whiskerLeftPreimage y).hom = y.hom := by
  obtain ⟨x, hx⟩ := i.exists_whiskerLeft_eq y.hom
  have key : ∀ z : h ⟶ k, z = (λ_ h).inv ≫ i.counit.inv ▷ h ≫ (α_ g f h).hom ≫ g ◁ f ◁ z ≫
      (α_ g f k).inv ≫ i.counit.hom ▷ k ≫ (λ_ k).hom := fun z => by
    rw [← comp_whiskerLeft_assoc g f z, ← whisker_exchange_assoc]
    simp
  refine Eq.trans (congrArg (f ◁ ·) ?_) hx
  rw [key x, hx]
  simp [WeakInverse.whiskerLeftPreimage]

/-- Whiskering on the right by a 1-morphism with a right inverse is injective on 2-cells. -/
theorem whiskerRight_injective_of_iso {f : a ⟶ b} {g : b ⟶ a} (i : f ≫ g ≅ 𝟙 a) {h k : c ⟶ a}
    {x y : h ⟶ k} (e : x ▷ f = y ▷ f) : x = y := by
  have key : ∀ z : h ⟶ k, z = (ρ_ h).inv ≫ h ◁ i.inv ≫ (α_ h f g).inv ≫ (z ▷ f) ▷ g ≫
      (α_ k f g).hom ≫ k ◁ i.hom ≫ (ρ_ k).hom := fun z => by
    rw [whiskerRight_comp_symm z f g, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]
    simp
  rw [key x, key y, e]

namespace BicatSquare

variable {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}

/-- The 2-cell corresponding to `p` under two squares. -/
def transport {u₀ : b ⟶ a} (i : WeakInverse u u₀) (s : BicatSquare u v f g)
    (t : BicatSquare u v f₁ g₁) (p : f ≅ f₁) : g ≅ g₁ :=
  i.whiskerLeftPreimage (s.symm ≪≫ whiskerRightIso p v ≪≫ t)

/-- Two squares are natural along a 2-cell and its transport. -/
theorem isNatural_transport {u₀ : b ⟶ a} (i : WeakInverse u u₀) (s : BicatSquare u v f g)
    (t : BicatSquare u v f₁ g₁) (p : f ≅ f₁) :
    IsNatural s t p.hom (transport i s t p).hom := by
  simp [IsNatural, transport, WeakInverse.whiskerLeft_whiskerLeftPreimage]

/-- A 2-cell along which two squares are natural is the transport. -/
theorem IsNatural.eq_transport {u₀ : b ⟶ a} (i : WeakInverse u u₀) {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ≅ f₁} {q : g ⟶ g₁} (h : IsNatural s t p.hom q) :
    q = (transport i s t p).hom := by
  refine whiskerLeft_injective_of_iso i.counit ?_
  rw [← cancel_epi s.hom]
  exact h.symm.trans (isNatural_transport i s t p)

/-- The square on inverses of the two horizontal sides of a square. -/
def invert {f' : a' ⟶ a} {g' : b' ⟶ b} (s : BicatSquare u v f g) (i : WeakInverse f f')
    (j : WeakInverse g g') : BicatSquare v u f' g' :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ j.unit ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ f' u g ≪≫ whiskerLeftIso f' s.symm ≪≫ (α_ f' f v).symm ≪≫
      whiskerRightIso i.counit v ≪≫ λ_ v) g'

end BicatSquare

end Canon

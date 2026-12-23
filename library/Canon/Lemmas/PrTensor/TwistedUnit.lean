/-
A natural automorphism of a monoidal functor that commutes with its comultiplication at the
unit object, up to a family of endomorphisms on one side, forces these to be identities.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Twists of the comultiplication of a monoidal functor at the unit

* `PrTensorLemmas.leftUnitor_conj_whiskerRight_eq`: in a braided monoidal category an
  endomorphism of the unit object acts in the same way through the two unitors.
* `PrTensorLemmas.eq_id_of_comp_δ_unit`: if a natural automorphism `e` of a monoidal functor
  `T` into a braided monoidal category satisfies `e (𝟙 ⊗ z) ≫ δ = δ ≫ (e 𝟙 ▷ T z)` and
  `e (x ⊗ 𝟙) ≫ δ = δ ≫ (t x ▷ T 𝟙) ≫ (T x ◁ e 𝟙)`, then every `t x` is an identity.
* `PrTensorLemmas.eq_id_of_comp_δ_unit'`: the mirror statement, with the two sides exchanged.
-/

universe v₁ v₂ u₁ u₂

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section

variable {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] [BraidedCategory E]

/-- In a braided monoidal category the two actions of an endomorphism of the unit object on
an object, through the left and through the right unitor, coincide. -/
theorem leftUnitor_conj_whiskerRight_eq (φ : 𝟙_ E ⟶ 𝟙_ E) (Z : E) :
    (λ_ Z).inv ≫ (φ ▷ Z) ≫ (λ_ Z).hom = (ρ_ Z).inv ≫ (Z ◁ φ) ≫ (ρ_ Z).hom := by
  have h1 : (β_ (𝟙_ E) Z).hom = (λ_ Z).hom ≫ (ρ_ Z).inv := by
    rw [Iso.eq_comp_inv]
    exact braiding_rightUnitor Z
  have h2 := BraidedCategory.braiding_naturality_left φ Z
  rw [h1] at h2
  rw [Iso.inv_comp_eq]
  calc φ ▷ Z ≫ (λ_ Z).hom = (φ ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv) ≫ (ρ_ Z).hom := by simp
    _ = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ φ ≫ (ρ_ Z).hom := by
      rw [h2]
      simp

end

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {E : Type u₂} [Category.{v₂} E]
  [MonoidalCategory E] [BraidedCategory E] (T : P ⥤ E) [T.Monoidal]

/-- Let `T` be a monoidal functor into a braided monoidal category, `e` a natural
automorphism of `T` and `t` a family of endomorphisms of the values of `T`. If `e` commutes
with the comultiplication of `T` at the unit object on the left,
`e (𝟙 ⊗ z) ≫ δ = δ ≫ (e 𝟙 ▷ T z)`, and commutes with it at the unit object on the right up
to `t`, `e (x ⊗ 𝟙) ≫ δ = δ ≫ (t x ▷ T 𝟙) ≫ (T x ◁ e 𝟙)`, then every `t x` is an
identity. -/
theorem eq_id_of_comp_δ_unit (e : T ≅ T) (t : ∀ x : P, T.obj x ⟶ T.obj x)
    (hr : ∀ z : P, δ T (𝟙_ P) z ≫ (e.hom.app (𝟙_ P) ▷ T.obj z) =
      e.hom.app (𝟙_ P ⊗ z) ≫ δ T (𝟙_ P) z)
    (hl : ∀ x : P, δ T x (𝟙_ P) ≫ (t x ▷ T.obj (𝟙_ P)) ≫ (T.obj x ◁ e.hom.app (𝟙_ P)) =
      e.hom.app (x ⊗ 𝟙_ P) ≫ δ T x (𝟙_ P))
    (x : P) : t x = 𝟙 (T.obj x) := by
  let φ : 𝟙_ E ⟶ 𝟙_ E := ε T ≫ e.hom.app (𝟙_ P) ≫ η T
  have hφ : e.hom.app (𝟙_ P) ≫ η T = η T ≫ φ := by
    simp [φ]
  have hL : e.hom.app x = (λ_ (T.obj x)).inv ≫ (φ ▷ T.obj x) ≫ (λ_ (T.obj x)).hom := by
    have hn : e.hom.app x = T.map (λ_ x).inv ≫ e.hom.app (𝟙_ P ⊗ x) ≫ T.map (λ_ x).hom := by
      rw [← e.hom.naturality, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
    have hu : T.map (λ_ x).hom = δ T (𝟙_ P) x ≫ (η T ▷ T.obj x) ≫ (λ_ (T.obj x)).hom :=
      (Functor.OplaxMonoidal.left_unitality_hom T x).symm
    have h3 : e.hom.app (𝟙_ P ⊗ x) ≫ T.map (λ_ x).hom =
        T.map (λ_ x).hom ≫ (λ_ (T.obj x)).inv ≫ (φ ▷ T.obj x) ≫ (λ_ (T.obj x)).hom := by
      rw [hu, ← reassoc_of% (hr x), ← comp_whiskerRight_assoc, hφ, comp_whiskerRight_assoc]
      simp
    rw [hn, h3, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
  have hR : e.hom.app x =
      t x ≫ (ρ_ (T.obj x)).inv ≫ (T.obj x ◁ φ) ≫ (ρ_ (T.obj x)).hom := by
    have hn : e.hom.app x = T.map (ρ_ x).inv ≫ e.hom.app (x ⊗ 𝟙_ P) ≫ T.map (ρ_ x).hom := by
      rw [← e.hom.naturality, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
    have hu : T.map (ρ_ x).hom = δ T x (𝟙_ P) ≫ (T.obj x ◁ η T) ≫ (ρ_ (T.obj x)).hom :=
      (Functor.OplaxMonoidal.right_unitality_hom T x).symm
    have h3 : e.hom.app (x ⊗ 𝟙_ P) ≫ T.map (ρ_ x).hom =
        T.map (ρ_ x).hom ≫ t x ≫ (ρ_ (T.obj x)).inv ≫ (T.obj x ◁ φ) ≫ (ρ_ (T.obj x)).hom := by
      rw [hu, ← reassoc_of% (hl x), ← MonoidalCategory.whiskerLeft_comp_assoc, hφ,
        MonoidalCategory.whiskerLeft_comp_assoc]
      simp only [Category.assoc]
      congr 1
      rw [← whisker_exchange_assoc]
      simp
    rw [hn, h3, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
  have hiso : IsIso (e.hom.app x) := inferInstance
  rw [← cancel_mono (e.hom.app x), Category.id_comp]
  conv_lhs => rw [hL, leftUnitor_conj_whiskerRight_eq, ← hR]

/-- The mirror statement. Let `T` be a monoidal functor into a braided monoidal category,
`e` a natural automorphism of `T` and `t` a family of endomorphisms of the values of `T`. If
`e` commutes with the comultiplication of `T` at the unit object on the right,
`e (x ⊗ 𝟙) ≫ δ = δ ≫ (T x ◁ e 𝟙)`, and commutes with it at the unit object on the left up
to `t`, `e (𝟙 ⊗ z) ≫ δ = δ ≫ (T 𝟙 ◁ t z) ≫ (e 𝟙 ▷ T z)`, then every `t z` is an
identity. -/
theorem eq_id_of_comp_δ_unit' (e : T ≅ T) (t : ∀ z : P, T.obj z ⟶ T.obj z)
    (hl : ∀ x : P, δ T x (𝟙_ P) ≫ (T.obj x ◁ e.hom.app (𝟙_ P)) =
      e.hom.app (x ⊗ 𝟙_ P) ≫ δ T x (𝟙_ P))
    (hr : ∀ z : P, δ T (𝟙_ P) z ≫ (T.obj (𝟙_ P) ◁ t z) ≫ (e.hom.app (𝟙_ P) ▷ T.obj z) =
      e.hom.app (𝟙_ P ⊗ z) ≫ δ T (𝟙_ P) z)
    (z : P) : t z = 𝟙 (T.obj z) := by
  let φ : 𝟙_ E ⟶ 𝟙_ E := ε T ≫ e.hom.app (𝟙_ P) ≫ η T
  have hφ : e.hom.app (𝟙_ P) ≫ η T = η T ≫ φ := by
    simp [φ]
  have hR : e.hom.app z = (ρ_ (T.obj z)).inv ≫ (T.obj z ◁ φ) ≫ (ρ_ (T.obj z)).hom := by
    have hn : e.hom.app z = T.map (ρ_ z).inv ≫ e.hom.app (z ⊗ 𝟙_ P) ≫ T.map (ρ_ z).hom := by
      rw [← e.hom.naturality, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
    have hu : T.map (ρ_ z).hom = δ T z (𝟙_ P) ≫ (T.obj z ◁ η T) ≫ (ρ_ (T.obj z)).hom :=
      (Functor.OplaxMonoidal.right_unitality_hom T z).symm
    have h3 : e.hom.app (z ⊗ 𝟙_ P) ≫ T.map (ρ_ z).hom =
        T.map (ρ_ z).hom ≫ (ρ_ (T.obj z)).inv ≫ (T.obj z ◁ φ) ≫ (ρ_ (T.obj z)).hom := by
      rw [hu, ← reassoc_of% (hl z), ← MonoidalCategory.whiskerLeft_comp_assoc, hφ,
        MonoidalCategory.whiskerLeft_comp_assoc]
      simp
    rw [hn, h3, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
  have hL : e.hom.app z =
      t z ≫ (λ_ (T.obj z)).inv ≫ (φ ▷ T.obj z) ≫ (λ_ (T.obj z)).hom := by
    have hn : e.hom.app z = T.map (λ_ z).inv ≫ e.hom.app (𝟙_ P ⊗ z) ≫ T.map (λ_ z).hom := by
      rw [← e.hom.naturality, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
    have hu : T.map (λ_ z).hom = δ T (𝟙_ P) z ≫ (η T ▷ T.obj z) ≫ (λ_ (T.obj z)).hom :=
      (Functor.OplaxMonoidal.left_unitality_hom T z).symm
    have h3 : e.hom.app (𝟙_ P ⊗ z) ≫ T.map (λ_ z).hom =
        T.map (λ_ z).hom ≫ t z ≫ (λ_ (T.obj z)).inv ≫ (φ ▷ T.obj z) ≫ (λ_ (T.obj z)).hom := by
      rw [hu, ← reassoc_of% (hr z), ← comp_whiskerRight_assoc, hφ, comp_whiskerRight_assoc]
      simp only [Category.assoc]
      congr 1
      rw [whisker_exchange_assoc]
      simp
    rw [hn, h3, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]
  have hiso : IsIso (e.hom.app z) := inferInstance
  rw [← cancel_mono (e.hom.app z), Category.id_comp]
  conv_lhs => rw [hR, ← leftUnitor_conj_whiskerRight_eq, ← hL]

end PrTensorLemmas

/-
Automorphisms of the tensor products of a braided monoidal category that commute with the
associators, up to a family of endomorphisms on one side, force these to be identities.
-/
import Canon.Lemmas.PrTensor.TwistedUnit

/-!
# Twists of the associator of a braided monoidal category

* `PrTensorLemmas.eq_id_of_comp_associator`: if automorphisms `e m n` of the tensor products
  `m ⊗ n` of a braided monoidal category, natural in `m` and `n`, commute with the
  associators in the three ways `(m ⊗ d) ⊗ n`, `(m ⊗ n) ⊗ y` and, up to endomorphisms `t x` of
  the first factor, `(x ⊗ m) ⊗ n`, then every `t x` is an identity.
* `PrTensorLemmas.eq_id_of_comp_associator_right`: the mirror image, in which the
  automorphisms commute with the associators in the ways `(m ⊗ d) ⊗ n`, `(x ⊗ m) ⊗ n` and,
  up to endomorphisms `t y` of the last factor, `(m ⊗ n) ⊗ y`.
-/

universe v u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Let `e m n` be automorphisms of the tensor products `m ⊗ n` of a braided monoidal
category, natural in `m` and `n`, and `t x` endomorphisms of its objects. If `e` commutes
with the associators in the middle, `α ≫ e m (d ⊗ n) = e (m ⊗ d) n ≫ α`, and on the right,
`α⁻¹ ≫ (e m n ▷ y) = e m (n ⊗ y) ≫ α⁻¹`, and commutes with them on the left up to `t`,
`α ≫ (t x ▷ (m ⊗ n)) ≫ (x ◁ e m n) = e (x ⊗ m) n ≫ α`, then every `t x` is an identity. -/
theorem eq_id_of_comp_associator (e : ∀ m n : C, m ⊗ n ≅ m ⊗ n) (t : ∀ x : C, x ⟶ x)
    (hnat : ∀ {m m' n n' : C} (f : m ⟶ m') (g : n ⟶ n'),
      (f ▷ n ≫ m' ◁ g) ≫ (e m' n').hom = (e m n).hom ≫ f ▷ n ≫ m' ◁ g)
    (hbal : ∀ m d n : C,
      (α_ m d n).hom ≫ (e m (d ⊗ n)).hom = (e (m ⊗ d) n).hom ≫ (α_ m d n).hom)
    (hl : ∀ x m n : C, (α_ x m n).hom ≫ t x ▷ (m ⊗ n) ≫ x ◁ (e m n).hom =
      (e (x ⊗ m) n).hom ≫ (α_ x m n).hom)
    (hr : ∀ m n y : C,
      (α_ m n y).inv ≫ (e m n).hom ▷ y = (e m (n ⊗ y)).hom ≫ (α_ m n y).inv)
    (x : C) : t x = 𝟙 x := by
  let φ : ∀ m : C, m ≅ m := fun m => (ρ_ m).symm ≪≫ e m (𝟙_ C) ≪≫ ρ_ m
  have hφ : ∀ m : C, (φ m).hom = (ρ_ m).inv ≫ (e m (𝟙_ C)).hom ≫ (ρ_ m).hom := fun m => rfl
  have hφnat : ∀ {m m' : C} (f : m ⟶ m'), f ≫ (φ m').hom = (φ m).hom ≫ f := by
    intro m m' f
    have h := hnat f (𝟙 (𝟙_ C))
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    rw [hφ, hφ, rightUnitor_inv_naturality_assoc, reassoc_of% h, rightUnitor_naturality]
    simp
  have hstar : ∀ m d : C, (e m d).hom = (φ m).hom ▷ d := by
    intro m d
    have h1 := hnat (𝟙 m) (λ_ d).hom
    simp only [id_whiskerRight, Category.id_comp] at h1
    have h2 := hr m (𝟙_ C) d
    have h3 : (e m (𝟙_ C ⊗ d)).hom =
        (α_ m (𝟙_ C) d).inv ≫ (e m (𝟙_ C)).hom ▷ d ≫ (α_ m (𝟙_ C) d).hom := by
      rw [reassoc_of% h2, Iso.inv_hom_id, Category.comp_id]
    have h4 : (e m d).hom = m ◁ (λ_ d).inv ≫ (e m (𝟙_ C ⊗ d)).hom ≫ m ◁ (λ_ d).hom := by
      rw [← h1, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [h4, h3, hφ]
    simp
  have hA : ∀ d : C, (φ d).hom = (λ_ d).inv ≫ (φ (𝟙_ C)).hom ▷ d ≫ (λ_ d).hom := by
    intro d
    have h1 : (e (𝟙_ C ⊗ d) (𝟙_ C)).hom =
        (α_ (𝟙_ C) d (𝟙_ C)).hom ≫ (e (𝟙_ C) (d ⊗ 𝟙_ C)).hom ≫ (α_ (𝟙_ C) d (𝟙_ C)).inv := by
      rw [reassoc_of% (hbal (𝟙_ C) d (𝟙_ C)), Iso.hom_inv_id, Category.comp_id]
    have h2 : (φ (𝟙_ C ⊗ d)).hom = (φ (𝟙_ C)).hom ▷ d := by
      rw [hφ (𝟙_ C ⊗ d), h1, hstar (𝟙_ C) (d ⊗ 𝟙_ C)]
      simp
    have h3 := hφnat (λ_ d).hom
    rw [h2] at h3
    rw [← h3, Iso.inv_hom_id_assoc]
  have hB : ∀ x : C, (φ x).hom = t x ≫ (ρ_ x).inv ≫ x ◁ (φ (𝟙_ C)).hom ≫ (ρ_ x).hom := by
    intro x
    have h1 : (e (x ⊗ 𝟙_ C) (𝟙_ C)).hom = (α_ x (𝟙_ C) (𝟙_ C)).hom ≫
        t x ▷ (𝟙_ C ⊗ 𝟙_ C) ≫ x ◁ (e (𝟙_ C) (𝟙_ C)).hom ≫ (α_ x (𝟙_ C) (𝟙_ C)).inv := by
      have h := hl x (𝟙_ C) (𝟙_ C)
      simp only [← Category.assoc] at h ⊢
      rw [h]
      simp
    have h2 : (φ (x ⊗ 𝟙_ C)).hom = t x ▷ 𝟙_ C ≫ x ◁ (φ (𝟙_ C)).hom := by
      rw [hφ (x ⊗ 𝟙_ C), h1, hstar (𝟙_ C) (𝟙_ C)]
      simp
    have h3 := hφnat (ρ_ x).hom
    rw [h2] at h3
    have h4 : (φ x).hom = (ρ_ x).inv ≫ (t x ▷ 𝟙_ C ≫ x ◁ (φ (𝟙_ C)).hom) ≫ (ρ_ x).hom := by
      rw [← h3, Iso.inv_hom_id_assoc]
    rw [h4]
    simp
  have h5 : (φ x).hom = t x ≫ (φ x).hom := by
    conv_rhs => rw [hA x, leftUnitor_conj_whiskerRight_eq]
    exact hB x
  exact ((cancel_mono (φ x).hom).1 ((Category.id_comp _).trans h5)).symm

/-- Let `e m n` be automorphisms of the tensor products `m ⊗ n` of a braided monoidal
category, natural in `m` and `n`, and `t y` endomorphisms of its objects. If `e` commutes
with the associators in the middle, `α ≫ e m (d ⊗ n) = e (m ⊗ d) n ≫ α`, and on the left,
`α ≫ (x ◁ e m n) = e (x ⊗ m) n ≫ α`, and commutes with them on the right up to `t`,
`α⁻¹ ≫ ((m ⊗ n) ◁ t y) ≫ (e m n ▷ y) = e m (n ⊗ y) ≫ α⁻¹`, then every `t y` is an
identity. -/
theorem eq_id_of_comp_associator_right (e : ∀ m n : C, m ⊗ n ≅ m ⊗ n) (t : ∀ y : C, y ⟶ y)
    (hnat : ∀ {m m' n n' : C} (f : m ⟶ m') (g : n ⟶ n'),
      (f ▷ n ≫ m' ◁ g) ≫ (e m' n').hom = (e m n).hom ≫ f ▷ n ≫ m' ◁ g)
    (hbal : ∀ m d n : C,
      (α_ m d n).hom ≫ (e m (d ⊗ n)).hom = (e (m ⊗ d) n).hom ≫ (α_ m d n).hom)
    (hl : ∀ x m n : C,
      (α_ x m n).hom ≫ x ◁ (e m n).hom = (e (x ⊗ m) n).hom ≫ (α_ x m n).hom)
    (hr : ∀ m n y : C, (α_ m n y).inv ≫ (m ⊗ n) ◁ t y ≫ (e m n).hom ▷ y =
      (e m (n ⊗ y)).hom ≫ (α_ m n y).inv)
    (y : C) : t y = 𝟙 y := by
  let ψ : ∀ n : C, n ≅ n := fun n => (λ_ n).symm ≪≫ e (𝟙_ C) n ≪≫ λ_ n
  have hψ : ∀ n : C, (ψ n).hom = (λ_ n).inv ≫ (e (𝟙_ C) n).hom ≫ (λ_ n).hom := fun n => rfl
  have hψnat : ∀ {n n' : C} (g : n ⟶ n'), g ≫ (ψ n').hom = (ψ n).hom ≫ g := by
    intro n n' g
    have h := hnat (𝟙 (𝟙_ C)) g
    simp only [id_whiskerRight, Category.id_comp] at h
    rw [hψ, hψ, leftUnitor_inv_naturality_assoc, reassoc_of% h, leftUnitor_naturality]
    simp
  have hstar : ∀ x n : C, (e x n).hom = x ◁ (ψ n).hom := by
    intro x n
    have h1 := hnat (ρ_ x).hom (𝟙 n)
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
    have h2 := hl x (𝟙_ C) n
    have h3 : (e (x ⊗ 𝟙_ C) n).hom =
        (α_ x (𝟙_ C) n).hom ≫ x ◁ (e (𝟙_ C) n).hom ≫ (α_ x (𝟙_ C) n).inv := by
      rw [reassoc_of% h2, Iso.hom_inv_id, Category.comp_id]
    have h4 : (e x n).hom = (ρ_ x).inv ▷ n ≫ (e (x ⊗ 𝟙_ C) n).hom ≫ (ρ_ x).hom ▷ n := by
      rw [← h1, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rw [h4, h3, hψ]
    simp
  have hA : ∀ d : C, (ψ d).hom = (ρ_ d).inv ≫ d ◁ (ψ (𝟙_ C)).hom ≫ (ρ_ d).hom := by
    intro d
    have h1 : (e (𝟙_ C) (d ⊗ 𝟙_ C)).hom =
        (α_ (𝟙_ C) d (𝟙_ C)).inv ≫ (e (𝟙_ C ⊗ d) (𝟙_ C)).hom ≫ (α_ (𝟙_ C) d (𝟙_ C)).hom := by
      rw [← hbal (𝟙_ C) d (𝟙_ C), Iso.inv_hom_id_assoc]
    have h2 : (ψ (d ⊗ 𝟙_ C)).hom = d ◁ (ψ (𝟙_ C)).hom := by
      rw [hψ (d ⊗ 𝟙_ C), h1, hstar (𝟙_ C ⊗ d) (𝟙_ C)]
      simp
    have h3 := hψnat (ρ_ d).hom
    rw [h2] at h3
    rw [← h3, Iso.inv_hom_id_assoc]
  have hB : ∀ z : C, (ψ z).hom = t z ≫ (λ_ z).inv ≫ (ψ (𝟙_ C)).hom ▷ z ≫ (λ_ z).hom := by
    intro z
    have h1 : (e (𝟙_ C) (𝟙_ C ⊗ z)).hom = (α_ (𝟙_ C) (𝟙_ C) z).inv ≫
        (𝟙_ C ⊗ 𝟙_ C) ◁ t z ≫ (e (𝟙_ C) (𝟙_ C)).hom ▷ z ≫ (α_ (𝟙_ C) (𝟙_ C) z).hom := by
      have h := hr (𝟙_ C) (𝟙_ C) z
      simp only [← Category.assoc] at h ⊢
      rw [h]
      simp
    have h2 : (ψ (𝟙_ C ⊗ z)).hom = 𝟙_ C ◁ t z ≫ (ψ (𝟙_ C)).hom ▷ z := by
      rw [hψ (𝟙_ C ⊗ z), h1, hstar (𝟙_ C) (𝟙_ C)]
      simp
    have h3 := hψnat (λ_ z).hom
    rw [h2] at h3
    have h4 : (ψ z).hom =
        (λ_ z).inv ≫ (𝟙_ C ◁ t z ≫ (ψ (𝟙_ C)).hom ▷ z) ≫ (λ_ z).hom := by
      rw [← h3, Iso.inv_hom_id_assoc]
    rw [h4]
    simp
  have h5 : (ψ y).hom = t y ≫ (ψ y).hom := by
    conv_rhs => rw [hA y, ← leftUnitor_conj_whiskerRight_eq]
    exact hB y
  exact ((cancel_mono (ψ y).hom).1 ((Category.id_comp _).trans h5)).symm

end PrTensorLemmas

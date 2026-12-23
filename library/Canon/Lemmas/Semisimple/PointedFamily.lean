import Canon.Lemmas.Semisimple.TensorClass

/-!
# Families of objects that multiply like the elements of a group

Let `δ : G → C` be a family of objects of a monoidal linear category, indexed by a finite
type `G` with a multiplication and a unit, such that

* `finrank k (δ g ⟶ δ h)` is `1` for `g = h` and `0` otherwise,
* `δ g ⊗ δ h ≅ δ (g * h)` and `𝟙_ C ≅ δ 1`,

as the simple objects of the category of `G`-graded vector spaces do. The lemmas of this file
count the morphisms from the unit object to direct sums of tensor products of members of the
family.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {G : Type w} [Mul G] [One G] [Fintype G] [DecidableEq G] {δ : G → C}

omit [Fintype G] [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- The space of morphisms from the unit object to `δ g ⊗ δ h` has dimension `1` when
`g * h = 1` and `0` otherwise. -/
theorem finrank_unit_hom_tensor_of_pointed
    (hδ : ∀ g h, finrank k (δ g ⟶ δ h) = if g = h then 1 else 0)
    (μ : ∀ g h, Nonempty (δ g ⊗ δ h ≅ δ (g * h))) (u : Nonempty (𝟙_ C ≅ δ 1)) (g h : G) :
    finrank k (𝟙_ C ⟶ δ g ⊗ δ h) = if g * h = 1 then 1 else 0 := by
  obtain ⟨e⟩ := μ g h
  obtain ⟨e1⟩ := u
  rw [(Linear.homCongr k e1 e).finrank_eq, hδ]
  exact if_congr eq_comm rfl rfl

/-- The dimension of the space of morphisms from the unit object to `⨁ δ g ⊗ δ (φ g)` is the
number of `g` with `g * φ g = 1`. -/
theorem finrank_unit_hom_biproduct_tensor_of_pointed
    (hδ : ∀ g h, finrank k (δ g ⟶ δ h) = if g = h then 1 else 0)
    (μ : ∀ g h, Nonempty (δ g ⊗ δ h ≅ δ (g * h))) (u : Nonempty (𝟙_ C ≅ δ 1)) (φ : G → G)
    [HasBiproduct fun g => δ g ⊗ δ (φ g)] :
    finrank k (𝟙_ C ⟶ ⨁ fun g => δ g ⊗ δ (φ g)) =
      (Finset.univ.filter fun g => g * φ g = 1).card := by
  rw [finrank_hom_biproduct_eq_sum, Finset.card_filter]
  exact Finset.sum_congr rfl fun g _ => finrank_unit_hom_tensor_of_pointed hδ μ u g (φ g)

omit [Mul G] in
/-- The space of morphisms from the unit object to `⨁ δ g` has dimension `1`. -/
theorem finrank_unit_hom_biproduct_of_pointed
    (hδ : ∀ g h, finrank k (δ g ⟶ δ h) = if g = h then 1 else 0) (u : Nonempty (𝟙_ C ≅ δ 1))
    [HasBiproduct δ] : finrank k (𝟙_ C ⟶ ⨁ δ) = 1 := by
  obtain ⟨e1⟩ := u
  rw [finrank_hom_biproduct_eq_sum]
  have h : ∀ g, finrank k (𝟙_ C ⟶ δ g) = if 1 = g then 1 else 0 := fun g => by
    rw [(Linear.homCongr k e1 (Iso.refl (δ g))).finrank_eq, hδ]
  simp [h]

end CategoryTheory.Semisimple

import Canon.Lemmas.TensorCat.LocalModule.BosonFusion

/-!
# Local modules over `𝟙 ⊕ X` for an invertible object `X`

Let `A` be an algebra of a braided monoidal category and `x : X ⟶ A` a morphism from an object
`X` with `X ⊗ X ≅ 𝟙` whose square is a unit: `(x ⊗ x) ≫ μ = φ ≫ η` for an isomorphism
`φ : X ⊗ X ≅ 𝟙`.  Then `X` acts invertibly on every `A`-module, so that locality of a module
`N` says that the double braiding of `N` with `X` is the identity.  When `A` is the direct sum
`𝟙 ⊕ X`, with `x` the inclusion of `X`, the underlying object of every local module therefore
centralizes `A`, and the local modules over `A` in a braided fusion category form a fusion
category as soon as `A` is condensable.

## Main results

* `TensorCat.LocalMod.centralize_of_mul_eq`: the underlying object of a local module
  centralizes `X`.
* `TensorCat.LocalMod.centralize_of_binaryBicone`: for `A ≅ 𝟙 ⊕ X` it centralizes `A`.
* `TensorCat.LocalMod.isFusion_of_binaryBicone`: the local modules over a condensable algebra
  `A ≅ 𝟙 ⊕ X` of a braided fusion category form a fusion category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring with an object `X` such that `X ⊗ X ≅ 𝟙` is faithful. -/
theorem eq_of_whiskerRight_eq {X : C} (φ : X ⊗ X ≅ 𝟙_ C) {Y Z : C} {f g : Y ⟶ Z}
    (h : f ▷ X = g ▷ X) : f = g := by
  have h2 : f ▷ (X ⊗ X) = g ▷ (X ⊗ X) := by
    rw [← cancel_epi (α_ Y X X).hom, ← associator_naturality_left,
      ← associator_naturality_left, h]
  have h3 : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    rw [← cancel_epi (Y ◁ φ.hom), whisker_exchange, whisker_exchange, h2]
  rw [← cancel_epi (ρ_ Y).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h3]

namespace LocalMod

variable [BraidedCategory C] {A : C} [MonObj A]

section Invertible

variable {X : C} (x : X ⟶ A) (φ : X ⊗ X ≅ 𝟙_ C) (hx : (x ⊗ₘ x) ≫ μ[A] = φ.hom ≫ η[A])
  (N : LocalMod A)

include hx in
/-- Acting twice through `x : X ⟶ A` is the isomorphism `φ : X ⊗ X ≅ 𝟙` when the square of `x`
is `φ` followed by the unit of `A`. -/
theorem whiskerLeft_act_whiskerLeft_act :
    (N.X ◁ x ≫ N.act) ▷ X ≫ N.X ◁ x ≫ N.act =
      (α_ N.X X X).hom ≫ N.X ◁ φ.hom ≫ (ρ_ N.X).hom := by
  have h1 : N.act ▷ A ≫ N.act = (α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act := by
    rw [N.act_mul, Iso.hom_inv_id_assoc]
  rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, h1,
    ← N.act_one, ← whiskerLeft_comp_assoc, ← hx, MonoidalCategory.tensorHom_def]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_right_assoc, associator_naturality_middle_assoc]

include hx in
/-- The action of `X` through `x : X ⟶ A` on a module is a monomorphism when the square of `x`
is an isomorphism `X ⊗ X ≅ 𝟙` followed by the unit of `A`. -/
theorem mono_whiskerLeft_act : Mono (N.X ◁ x ≫ N.act) :=
  ⟨fun f g h => eq_of_whiskerRight_eq φ (by
    have hw := whiskerLeft_act_whiskerLeft_act x φ hx N
    have h2 : f ▷ X ≫ (α_ N.X X X).hom ≫ N.X ◁ φ.hom ≫ (ρ_ N.X).hom =
        g ▷ X ≫ (α_ N.X X X).hom ≫ N.X ◁ φ.hom ≫ (ρ_ N.X).hom := by
      rw [← hw, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
    exact (cancel_mono _).1 h2)⟩

include hx in
/-- The underlying object of a local `A`-module centralizes every object `X` with `X ⊗ X ≅ 𝟙`
that maps to `A` by a morphism whose square is a unit. -/
theorem centralize_of_mul_eq : Centralize N.X X := by
  have := mono_whiskerLeft_act x φ hx N
  unfold Centralize
  rw [← cancel_mono (N.X ◁ x ≫ N.act), Category.id_comp, Category.assoc,
    ← braiding_naturality_left_assoc, ← braiding_naturality_right_assoc, N.act_local]

end Invertible

section Sum

variable [Preadditive C] [MonoidalPreadditive C] {X : C} (b : BinaryBicone (𝟙_ C) X)
  (e : A ≅ b.pt) (hb : b.IsBilimit) (φ : X ⊗ X ≅ 𝟙_ C)
  (hμ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A])

include hb hμ in
/-- Let the algebra `A` be a direct sum `𝟙 ⊕ X` on which the multiplication of two copies of `X`
is an isomorphism `X ⊗ X ≅ 𝟙` followed by the unit.  Then the underlying object of every local
`A`-module centralizes `A`. -/
theorem centralize_of_binaryBicone (N : LocalMod A) : Centralize N.X A := by
  have hX : Centralize N.X X := centralize_of_mul_eq (b.inr ≫ e.inv) φ hμ N
  have hpt : Centralize b.pt N.X :=
    Centralize.of_isBilimit (b := b.toBicone) (b.toBiconeIsBilimit.symm hb) fun j => by
      rcases j with _ | _
      · exact centralize_unit_left N.X
      · exact hX.symm
  exact (hpt.of_iso_left e.symm).symm

end Sum

section Fusion

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Let `A` be a condensable algebra of a braided fusion category that is a direct sum `𝟙 ⊕ X`
on which the multiplication of two copies of `X` is an isomorphism `X ⊗ X ≅ 𝟙` followed by the
unit.  Then the local `A`-modules form a fusion category. -/
theorem isFusion_of_binaryBicone (A : C) [MonObj A] [IsCommMonObj A] (hA : IsCondensable k A)
    {X : C} (b : BinaryBicone (𝟙_ C) X) (e : A ≅ b.pt) (hb : b.IsBilimit) (φ : X ⊗ X ≅ 𝟙_ C)
    (hμ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    IsFusion k (LocalMod A) :=
  isFusion_of_isCondensable k A hA (centralize_of_binaryBicone b e hb φ hμ)

end Fusion

end LocalMod

end TensorCat

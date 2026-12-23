import Canon.Lemmas.TensorCat.CStar.Dimension
import Canon.Lemmas.TensorCat.CStar.Inner

/-!
# Contracting a strand in a unitary fusion category

Let `X` be a simple object with an exact pairing with `Y` whose loops `η ≫ η†` and `ε† ≫ ε` are
the real number `d`. Two vertices `φ : 𝟙 ⟶ W₁ ⊗ X` and `χ : 𝟙 ⟶ Y ⊗ W₂` are glued along `X` by
`η†` into one vertex `𝟙 ⟶ W₁ ⊗ W₂`, and a vertex `𝟙 ⟶ W ⊗ (X ⊗ Y)` is closed along `X` into a
vertex `𝟙 ⟶ W`. This file computes the inner products of the results.

With one such pairing for each class of simple objects, multiplying by `√d` makes the gluing,
summed over the classes, a unitary map, and it makes the closing a map whose composite with its
adjoint is the sum of the squares of the dimensions.

## Main results

* `StringNet.daggerInner_glueStrand`: glued vertices with one strand have the product of the inner
  products divided by `d`.
* `StringNet.glueStrand_orthogonal`: those with strands of different classes are orthogonal.
* `StringNet.sum_glueStrand_cutVertex`: every vertex is a sum of glued vertices.
* `StringNet.closeStrand_openStrand`: opening a strand and closing it again multiplies by `d`.
* `StringNet.daggerInner_closeStrand`: closing is adjoint to opening.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

section Defs

variable {X Y : C} (p : ExactPairing X Y)

/-- The morphism `X ⟶ W` got from a vertex `𝟙 ⟶ Y ⊗ W` by bending its strand `Y` back with
`η†`. -/
def bendVertex {W : C} (χ : 𝟙_ C ⟶ Y ⊗ W) : X ⟶ W :=
  (ρ_ X).inv ≫ X ◁ χ ≫ (α_ X Y W).inv ≫ dagger p.coevaluation' ▷ W ≫ (λ_ W).hom

/-- The vertex `𝟙 ⟶ W₁ ⊗ W₂` got by gluing two vertices along the strand `X`. -/
def glueStrand {W₁ W₂ : C} (φ : 𝟙_ C ⟶ W₁ ⊗ X) (χ : 𝟙_ C ⟶ Y ⊗ W₂) : 𝟙_ C ⟶ W₁ ⊗ W₂ :=
  φ ≫ W₁ ◁ bendVertex p χ

/-- The vertex `𝟙 ⟶ W` got by closing the adjacent strands `X` and `Y` of a vertex. -/
def closeStrand {W : C} (φ : 𝟙_ C ⟶ W ⊗ (X ⊗ Y)) : 𝟙_ C ⟶ W :=
  φ ≫ W ◁ dagger p.coevaluation' ≫ (ρ_ W).hom

/-- The vertex `𝟙 ⟶ W ⊗ (X ⊗ Y)` got by opening a strand `X` next to the strands of a
vertex. -/
def openStrand {W : C} (ψ : 𝟙_ C ⟶ W) : 𝟙_ C ⟶ W ⊗ (X ⊗ Y) :=
  ψ ≫ (ρ_ W).inv ≫ W ◁ p.coevaluation'

end Defs

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [IsCStarFusion C] {X Y : C} (p : ExactPairing X Y)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The bent vertex, with the strand bent forward again by `ε†`, is the vertex. -/
theorem dagger_evaluation_bendVertex {W : C} (χ : 𝟙_ C ⟶ Y ⊗ W) :
    dagger p.evaluation' ≫ Y ◁ bendVertex p χ = χ := by
  have hz : dagger p.evaluation' ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ dagger p.coevaluation' =
      (λ_ Y).hom ≫ (ρ_ Y).inv := by
    have h := congrArg dagger p.coevaluation_evaluation'
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator_inv,
      IsUnitaryFusion.dagger_rightUnitor, IsUnitaryFusion.dagger_leftUnitor_inv,
      Category.assoc] at h
    exact h
  calc
    dagger p.evaluation' ≫ Y ◁ bendVertex p χ =
      (ρ_ (𝟙_ C)).inv ≫ (dagger p.evaluation' ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ χ) ⊗≫
        Y ◁ dagger p.coevaluation' ▷ W ⊗≫ 𝟙 _ := by
      rw [bendVertex]; monoidal
    _ = χ ⊗≫ (dagger p.evaluation' ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ dagger p.coevaluation') ▷ W ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = χ := by rw [hz]; monoidal

variable [Simple X]

/-- The endomorphism `f ≫ f'†` of the simple object `X`, closed by `ε†` and `ε`, is the inner
product of the bent forward vertices. -/
theorem daggerInner_bendVertex (d : ℝ)
    (hd : dagger p.evaluation' ≫ p.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C)) {W : C}
    (χ χ' : 𝟙_ C ⟶ Y ⊗ W) :
    (d : ℂ) * daggerInner (bendVertex p χ) (bendVertex p χ') = daggerInner χ χ' := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  dsimp only
  conv_rhs => rw [← comp_dagger_eq_daggerInner_smul, ← dagger_evaluation_bendVertex p χ,
    ← dagger_evaluation_bendVertex p χ']
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger, Category.assoc,
    ← whiskerLeft_comp_assoc, comp_dagger_eq_daggerInner_smul (bendVertex p χ) (bendVertex p χ'),
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, hd, smul_smul, mul_comm]

/-- Vertices glued along one simple strand have as inner product the product of the inner
products, divided by the dimension of the strand. -/
theorem daggerInner_glueStrand (d : ℝ)
    (hd : dagger p.evaluation' ≫ p.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C)) {W₁ W₂ : C}
    (φ φ' : 𝟙_ C ⟶ W₁ ⊗ X) (χ χ' : 𝟙_ C ⟶ Y ⊗ W₂) :
    (d : ℂ) * daggerInner (glueStrand p φ χ) (glueStrand p φ' χ') =
      daggerInner φ φ' * daggerInner χ χ' := by
  have := IsFusion.simple_unit ℂ C
  have h : daggerInner (glueStrand p φ χ) (glueStrand p φ' χ') =
      daggerInner φ φ' * daggerInner (bendVertex p χ) (bendVertex p χ') := by
    refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
    dsimp only
    rw [← comp_dagger_eq_daggerInner_smul, glueStrand, glueStrand, dagger_comp,
      IsUnitaryFusion.dagger_whiskerLeft, Category.assoc, ← whiskerLeft_comp_assoc,
      comp_dagger_eq_daggerInner_smul (bendVertex p χ) (bendVertex p χ'),
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, comp_dagger_eq_daggerInner_smul, smul_smul, mul_comm]
  rw [h, mul_left_comm, daggerInner_bendVertex p d hd]

omit [MonoidalLinear ℂ C] in
/-- Vertices glued along strands of two different classes of simple objects are orthogonal. -/
theorem glueStrand_orthogonal {X' Y' : C} (p' : ExactPairing X' Y') [Simple X']
    (h : IsEmpty (X ≅ X')) {W₁ W₂ : C} (φ : 𝟙_ C ⟶ W₁ ⊗ X) (χ : 𝟙_ C ⟶ Y ⊗ W₂)
    (φ' : 𝟙_ C ⟶ W₁ ⊗ X') (χ' : 𝟙_ C ⟶ Y' ⊗ W₂) :
    glueStrand p φ χ ≫ dagger (glueStrand p' φ' χ') = 0 := by
  have h0 : bendVertex p χ ≫ dagger (bendVertex p' χ') = 0 := by
    by_contra hne
    have : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
    exact h.false (@asIso _ _ _ _ _ (isIso_of_hom_simple hne))
  rw [glueStrand, glueStrand, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc,
    ← whiskerLeft_comp_assoc, h0, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
    Limits.comp_zero]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Simple X] in
/-- The vertex made from `f : X ⟶ W` by bending `X` forward with `ε†` bends back to `f`. -/
theorem bendVertex_dagger_evaluation_comp {W : C} (f : X ⟶ W) :
    bendVertex p (dagger p.evaluation' ≫ Y ◁ f) = f := by
  have hz : X ◁ dagger p.evaluation' ≫ (α_ X Y X).inv ≫ dagger p.coevaluation' ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
    have h := congrArg dagger p.evaluation_coevaluation'
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_leftUnitor, IsUnitaryFusion.dagger_rightUnitor_inv,
      Category.assoc] at h
    exact h
  calc
    bendVertex p (dagger p.evaluation' ≫ Y ◁ f) =
        (ρ_ X).inv ≫ X ◁ dagger p.evaluation' ≫ (α_ X Y X).inv ≫
          ((X ⊗ Y) ◁ f ≫ dagger p.coevaluation' ▷ W) ≫ (λ_ W).hom := by
      rw [bendVertex]; monoidal
    _ = (ρ_ X).inv ≫ (X ◁ dagger p.evaluation' ≫ (α_ X Y X).inv ≫
          dagger p.coevaluation' ▷ X) ≫ (λ_ X).hom ≫ f := by
      rw [whisker_exchange]; monoidal
    _ = f := by rw [hz]; simp

omit [IsFusion ℂ C] [IsCStarFusion C] [Simple X] in
/-- Bending is linear in the vertex. -/
theorem bendVertex_sum_smul {W : C} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (χ : ι → (𝟙_ C ⟶ Y ⊗ W)) :
    bendVertex p (∑ i ∈ s, c i • χ i) = ∑ i ∈ s, c i • bendVertex p (χ i) := by
  simp only [bendVertex, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Simple X] in
/-- Gluing the two halves into which `f : X ⟶ W₂` cuts a vertex gives the component of the
vertex along `f`. -/
theorem glueStrand_cutVertex {W₁ W₂ : C} (ψ : 𝟙_ C ⟶ W₁ ⊗ W₂) (f : X ⟶ W₂) :
    glueStrand p (ψ ≫ W₁ ◁ dagger f) (dagger p.evaluation' ≫ Y ◁ f) =
      ψ ≫ W₁ ◁ (dagger f ≫ f) := by
  rw [glueStrand, bendVertex_dagger_evaluation_comp, Category.assoc, ← whiskerLeft_comp]

omit [MonoidalLinear ℂ C] [Simple X] in
/-- A vertex is the sum of the glued vertices of any resolution `∑ f† ≫ f = 𝟙` of the strands on
its right. -/
theorem sum_glueStrand_cutVertex {J : Type*} [Fintype J] {X' Y' : J → C}
    (p' : ∀ a, ExactPairing (X' a) (Y' a)) {W₁ W₂ : C} (f : ∀ a, X' a ⟶ W₂)
    (hf : ∑ a, dagger (f a) ≫ f a = 𝟙 W₂) (ψ : 𝟙_ C ⟶ W₁ ⊗ W₂) :
    ∑ a, glueStrand (p' a) (ψ ≫ W₁ ◁ dagger (f a)) (dagger (p' a).evaluation' ≫ Y' a ◁ f a) =
      ψ := by
  simp only [glueStrand_cutVertex]
  rw [← Preadditive.comp_sum, ← whiskerLeft_sum, hf, whiskerLeft_id, Category.comp_id]

omit [IsFusion ℂ C] [IsCStarFusion C] [Simple X] in
/-- Opening a strand and closing it again multiplies a vertex by the dimension of the strand. -/
theorem closeStrand_openStrand (d : ℝ)
    (hd : p.coevaluation' ≫ dagger p.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C)) {W : C}
    (ψ : 𝟙_ C ⟶ W) : closeStrand p (openStrand p ψ) = (d : ℂ) • ψ := by
  rw [closeStrand, openStrand, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, hd,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.inv_hom_id, Linear.comp_smul, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Simple X] in
/-- Closing a strand is adjoint to opening it. -/
theorem daggerInner_closeStrand {W : C} (φ : 𝟙_ C ⟶ W ⊗ (X ⊗ Y)) (ψ : 𝟙_ C ⟶ W) :
    daggerInner (closeStrand p φ) ψ = daggerInner φ (openStrand p ψ) := by
  rw [closeStrand, openStrand, daggerInner_comp_left, dagger_comp,
    IsUnitaryFusion.dagger_rightUnitor, IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger]

end StringNet

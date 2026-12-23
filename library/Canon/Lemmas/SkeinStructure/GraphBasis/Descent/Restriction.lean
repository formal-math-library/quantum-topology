/-
Restriction of the scalars of a linear braided category along a homomorphism of fields.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Homfly.YoungMorphismSum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.TensorCat.RestrictScalars
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Restriction of scalars

A category linear over a field `K₂` is linear over `K₁` along a homomorphism `φ : K₁ →+* K₂`.
The antisymmetrisers and Young morphisms of parameters in `K₁` are then those of their images
in `K₂`.

## Main definitions and results

* `SkeinStructure.GraphBasis.restrictLinear`: the restricted linear structure.
* `SkeinStructure.GraphBasis.antisymmetriser_map`,
  `SkeinStructure.GraphBasis.youngMorphism_map`: the comparisons.
-/

open CategoryTheory MonoidalCategory Homfly

universe w w' v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] (φ : K₁ →+* K₂)
  (C : Type u) [Category.{v} C] [Preadditive C]

/-- A category linear over `K₂` as a category linear over `K₁`. -/
@[instance_reducible]
def restrictLinear [Linear K₂ C] : Linear K₁ C :=
  letI := φ.toAlgebra
  Linear.restrictScalars K₁ K₂ C

/-- The tensor product stays bilinear over the smaller field. -/
theorem monoidalLinear_restrictLinear [Linear K₂ C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear K₂ C] :
    letI := restrictLinear φ C
    MonoidalLinear K₁ C :=
  letI := restrictLinear φ C
  { whiskerLeft_smul := fun X _ _ r f => MonoidalLinear.whiskerLeft_smul X (φ r) f
    smul_whiskerRight := fun r _ _ f X => MonoidalLinear.smul_whiskerRight (φ r) f X }

variable {C} [Linear K₁ C] [Linear K₂ C] [MonoidalCategory C] [BraidedCategory C]
  (hφ : ∀ (X Y : C) (r : K₁) (f : X ⟶ Y), r • f = φ r • f)

include hφ

/-- A combination of braids acts as the combination with the coefficients mapped. -/
theorem braidSumEnd_map (X : C) (n : ℕ) (a : MonoidAlgebra K₁ (Braid.BraidGroup n)) :
    braidSumEnd K₁ X n a = braidSumEnd K₂ X n (MonoidAlgebra.mapRingHom _ φ a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b r =>
    rw [MonoidAlgebra.mapRingHom_single, braidSumEnd, braidSumEnd, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single]
    exact hφ _ _ r _

/-- The antisymmetriser of parameters in `K₁` is that of their images. -/
theorem antisymmetriser_map (x s : K₁ˣ) (X : C) (n : ℕ) :
    antisymmetriser x s X n =
      antisymmetriser (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) X n := by
  rw [antisymmetriser, antisymmetriser, braidSumEnd_map φ hφ]
  refine (hφ _ _ _ _).trans ?_
  simp [map_sum, QuantumGroup.map_qFactorial]

/-- The Young morphism of parameters in `K₁` is that of their images. -/
theorem youngMorphism_map (x s : K₁ˣ) (X : C) (μ : YoungDiagram) :
    youngMorphism x s X μ =
      youngMorphism (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) X μ := by
  rw [youngMorphism_eq_braidSum, youngMorphism_eq_braidSum, braidSumEnd_map φ hφ]
  refine (hφ _ _ _ _).trans ?_
  simp [aistonMortonSum, rowSum, hookProduct, map_sum, map_prod, QuantumGroup.map_qInt,
    map_zpow₀]

end SkeinStructure.GraphBasis

end

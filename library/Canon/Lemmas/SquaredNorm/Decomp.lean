/-
Decompositions of an object into copies of a family of split, pairwise disjoint objects.
-/
import Canon.Lemmas.SquaredNorm.Scalar
import Mathlib.Algebra.BigOperators.Fin

/-!
# Isotypic decompositions

Let `X : I → C` be a finite family of objects of a `k`-linear category that are split
(`SquaredNorm.IsSplit`) and pairwise disjoint (no nonzero morphisms between distinct members):
the situation of representatives of the simple objects of a semisimple category over an
algebraically closed field. A `SquaredNorm.Decomp X V` presents `V` as a direct sum of copies
of the `X i`: for each `i` finitely many inclusions `ι i a : X i ⟶ V` and projections
`π i a : V ⟶ X i` with `ι i a ≫ π i b = δ_{ab}` and `∑ π i a ≫ ι i a = 𝟙 V`.

The inclusions `ι i a` then form a basis of `X i ⟶ V` with coordinates
`f ↦ coeff (f ≫ π i a)`, and dually for the projections.
-/

open CategoryTheory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type*} [Fintype I]

/-- A decomposition of `V` into copies of the objects `X i`: inclusions and projections, which
are orthonormal within each index `i` and whose idempotents sum to the identity of `V`. -/
structure Decomp (X : I → C) (V : C) where
  /-- The number of copies of `X i`. -/
  m : I → ℕ
  /-- The inclusions. -/
  ι : ∀ i, Fin (m i) → (X i ⟶ V)
  /-- The projections. -/
  π : ∀ i, Fin (m i) → (V ⟶ X i)
  ι_π : ∀ i (a b : Fin (m i)), ι i a ≫ π i b = if a = b then 𝟙 (X i) else 0
  total : ∑ i, ∑ a, π i a ≫ ι i a = 𝟙 V

/-- The hypotheses on a family of objects used for decompositions: each member is split and
there are no nonzero morphisms between distinct members. -/
structure IsFrame (k : Type*) [Field k] [Linear k C] (X : I → C) : Prop where
  split : ∀ i, IsSplit k (X i)
  disjoint : ∀ i j, i ≠ j → ∀ f : X i ⟶ X j, f = 0

namespace Decomp

variable {X : I → C} {V : C} (D : Decomp X V) (hX : IsFrame k X)

include hX

/-- A morphism from `X i` to `V` is the combination of the inclusions `ι i a` with
coefficients `coeff (f ≫ π i a)`. -/
theorem hom_eq_sum [DecidableEq I] {i : I} (f : X i ⟶ V) :
    f = ∑ a, coeff k (f ≫ D.π i a) • D.ι i a := by
  have h1 : f = ∑ j, ∑ b, (f ≫ D.π j b) ≫ D.ι j b := by
    conv_lhs => rw [← Category.comp_id f, ← D.total]
    simp [Preadditive.comp_sum]
  have h2 : ∀ j ∈ Finset.univ, j ≠ i → ∑ b, (f ≫ D.π j b) ≫ D.ι j b = 0 := by
    intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hX.disjoint i j (Ne.symm hj) (f ≫ D.π j b), Limits.zero_comp]
  conv_lhs => rw [h1, Finset.sum_eq_single i h2 (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [(hX.split i).eq_smul (f ≫ D.π i a)]
  rw [Linear.smul_comp, Category.id_comp]

/-- A morphism from `V` to `X i` is the combination of the projections `π i a` with
coefficients `coeff (ι i a ≫ g)`. -/
theorem hom_eq_sum' [DecidableEq I] {i : I} (g : V ⟶ X i) :
    g = ∑ a, coeff k (D.ι i a ≫ g) • D.π i a := by
  have h1 : g = ∑ j, ∑ b, D.π j b ≫ D.ι j b ≫ g := by
    conv_lhs => rw [← Category.id_comp g, ← D.total]
    simp [Preadditive.sum_comp]
  have h2 : ∀ j ∈ Finset.univ, j ≠ i → ∑ b, D.π j b ≫ D.ι j b ≫ g = 0 := by
    intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hX.disjoint j i hj (D.ι j b ≫ g), Limits.comp_zero]
  conv_lhs => rw [h1, Finset.sum_eq_single i h2 (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [(hX.split i).eq_smul (D.ι i a ≫ g)]
  rw [Linear.comp_smul, Category.comp_id]

/-- Inserting the decomposition between a morphism out of `X i` and a morphism into `X i`:
only the copies of `X i` contribute. -/
theorem comp_eq_sum [DecidableEq I] {i : I} (f : X i ⟶ V) (g : V ⟶ X i) :
    coeff k (f ≫ g) = ∑ a, coeff k (f ≫ D.π i a) * coeff k (D.ι i a ≫ g) := by
  conv_lhs => rw [D.hom_eq_sum hX f]
  rw [Preadditive.sum_comp, (hX.split i).coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Linear.smul_comp, (hX.split i).coeff_smul]

end Decomp

end SquaredNorm

/-
Families of cycles that generate the homology of a covering over the fractions.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Chains
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Generating families of cycles

For a PTFA group `Γ` the group ring `R[Γ]` has a skew field of fractions `K`.  Cycles of a covering
with group `Γ` generate `H_n(V; K)` over `K` if every cycle has a multiple by a nonzero element of
`R[Γ]` which is a combination of them, up to a boundary.

## Main definitions

* `TopManifold.EquivariantHomology.IsGenerating R a x`: the cycles `x i` generate the homology.
* `TopManifold.EquivariantHomology.complexChain`: integral chains as complex ones.
-/

open CategoryTheory Simplicial AlgebraicTopology

noncomputable section

namespace TopManifold.EquivariantHomology

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {n k : ℕ}

/-- The chains `x i` of the covering that `a` defines are cycles, and they generate the homology of
the covering up to nonzero factors: some nonzero multiple of every cycle is a combination of them
up to a boundary.  Over the skew field of fractions `K` of `R[Γ]` they generate `H_{n+1}(V; K)`. -/
def IsGenerating (R : Type) [CommRing R] (a : singularCochain V Γ 1)
    (x : Fin k → CoverChain R V Γ (n + 1)) : Prop :=
  (∀ i, coverBoundary R a n (x i) = 0) ∧
    ∀ y, coverBoundary R a n y = 0 → ∃ r ≠ (0 : MonoidAlgebra R Γ), ∃ d : Fin k → MonoidAlgebra R Γ,
      ∃ w, r • y - ∑ i, d i • x i = coverBoundary R a (n + 1) w

/-- An integral chain of the covering as a complex one. -/
def complexChain : CoverChain ℤ V Γ n →+ CoverChain ℂ V Γ n :=
  Finsupp.mapRange.addMonoidHom (MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℂ)).toAddMonoidHom

/-- On one simplex the coefficients are read as complex numbers. -/
@[simp] theorem complexChain_single (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌)
    (r : MonoidAlgebra ℤ Γ) : complexChain (Finsupp.single σ r) =
      Finsupp.single σ (MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℂ) r) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Reading chains as complex ones is linear over the integral group ring. -/
theorem complexChain_smul (r : MonoidAlgebra ℤ Γ) (c : CoverChain ℤ V Γ n) :
    complexChain (r • c) =
      MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℂ) r • complexChain c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [smul_add, map_add, map_add, smul_add, h, h']
  | single σ s => simp [map_mul]

/-- Reading chains as complex ones commutes with the boundary. -/
theorem coverBoundary_complexChain (a : singularCochain V Γ 1) (c : CoverChain ℤ V Γ (n + 1)) :
    coverBoundary ℂ a n (complexChain c) = complexChain (coverBoundary ℤ a n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | single σ s =>
    rw [complexChain_single, coverBoundary, coverBoundary, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, complexChain_smul]
    refine congrArg _ ?_
    simp only [simplexBoundary, map_add, map_sum, map_zsmul, complexChain_single, map_one]
    simp

end TopManifold.EquivariantHomology

end

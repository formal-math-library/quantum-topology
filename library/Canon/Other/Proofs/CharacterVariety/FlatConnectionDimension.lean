import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Irreducible
import Mathlib.Analysis.Complex.Basic

/-!
# Flat SU(2) connections and the predicted growth exponent

A flat `SU(2)` connection `A` on a connected manifold is a representation `ρ` of the fundamental
group, and for it `h⁰_A` and `h¹_A` are the dimensions of the cohomology in degrees zero and one
of the group with coefficients in the adjoint representation. The growth exponent that is predicted
from them for the quantum invariant is half the largest generic value of `h¹_A - h⁰_A`.
-/

noncomputable section

open Matrix Module

namespace Canon

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real Lie algebra `su(2)` of traceless skew-Hermitian complex `2 × 2` matrices, under the
commutator.
-/
def suTwoAlgebra : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | star X = -X ∧ X.trace = 0}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    exact ⟨by simp [hX, hY, add_comm], by simp [hX', hY']⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    exact ⟨by simp [hX], by simp [hX']⟩
  lie_mem' := by
    rintro X Y ⟨hX, -⟩ ⟨hY, -⟩
    refine ⟨?_, ?_⟩
    · simp [Ring.lie_def, hX, hY]
    · simp [Ring.lie_def, Matrix.trace_mul_comm X Y]

theorem conj_mem_suTwoAlgebra (g : specialUnitaryGroup (Fin 2) ℂ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ suTwoAlgebra) : (g : Matrix (Fin 2) (Fin 2) ℂ) * X * star (g : Matrix _ _ ℂ) ∈
      suTwoAlgebra := by
  obtain ⟨h1, h2⟩ := hX
  refine ⟨by simp [mul_assoc, h1], ?_⟩
  rw [trace_mul_cycle, (mem_unitaryGroup_iff').1 g.2.1, one_mul, h2]

variable {π : Type} [Group π]

/-- The adjoint representation `X ↦ ρ(g) X ρ(g)⁻¹` on `su(2)` of a homomorphism to `SU(2)`.
-/
def adjointSUTwo (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) : Representation ℝ π suTwoAlgebra where
  toFun g :=
    { toFun := fun X => ⟨(ρ g : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
          star (ρ g : Matrix (Fin 2) (Fin 2) ℂ),
        conj_mem_suTwoAlgebra _ X.2⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  map_one' := by ext X : 2; simp
  map_mul' g h := by ext X : 2; simp [mul_assoc]

/-- The number `h¹_A - h⁰_A` of a flat `SU(2)` connection, given by its holonomy `ρ`: the
dimension of the first cohomology of the group with coefficients in the adjoint representation
minus that of the space of invariant vectors.

-/
def flatConnectionExcess (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) : ℤ :=
  (finrank ℝ (groupCohomology.H1 (Rep.of (adjointSUTwo ρ))) : ℤ) -
    finrank ℝ (adjointSUTwo ρ).invariants

/-- The real coordinates of a homomorphism to `SU(2)`: real (`true`) and imaginary (`false`)
parts of the entries of its values. -/
def representationCoord (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    π × Fin 2 × Fin 2 × Bool → ℝ
  | (g, i, j, true) => ((ρ g : Matrix (Fin 2) (Fin 2) ℂ) i j).re
  | (g, i, j, false) => ((ρ g : Matrix (Fin 2) (Fin 2) ℂ) i j).im

/-- The Zariski topology on the homomorphisms to `SU(2)`, whose basic open sets are the non-zero
loci of the real polynomials in the real coordinates of the values. -/
@[instance_reducible] def suTwoZariskiTopology (π : Type) [Group π] :
    TopologicalSpace (π →* specialUnitaryGroup (Fin 2) ℂ) :=
  .generateFrom (Set.range fun p : MvPolynomial (π × Fin 2 × Fin 2 × Bool) ℝ =>
    {σ | MvPolynomial.eval (representationCoord σ) p ≠ 0})

/-- `n` is a generic value of `h¹ - h⁰`: on some irreducible component of the real algebraic set of
homomorphisms to `SU(2)` it is the value on a non-empty Zariski open set. -/
def IsGenericExcess (π : Type) [Group π] (n : ℤ) : Prop :=
  ∃ C ∈ @irreducibleComponents _ (suTwoZariskiTopology π),
    ∃ p : MvPolynomial (π × Fin 2 × Fin 2 × Bool) ℝ,
      (∃ σ ∈ C, MvPolynomial.eval (representationCoord σ) p ≠ 0) ∧
        ∀ σ ∈ C, MvPolynomial.eval (representationCoord σ) p ≠ 0 → flatConnectionExcess σ = n

/-- `d` is the exponent `max {d_0, …, d_m}` of the growth rate conjecture, with every `d_j` given
by its topological interpretation: half the largest value that `h¹ - h⁰` takes generically on the
flat `SU(2)` connections of a manifold with fundamental group `π`.

-/
def IsPredictedGrowthExponent (π : Type) [Group π] (d : ℚ) : Prop :=
  ∃ n : ℤ, IsGreatest {m | IsGenericExcess π m} n ∧ d = n / 2

end Canon

end

import Canon.Other.Proofs.FiniteType.FreeSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.LowDegree
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra

/-!
# Lie series, the Campbell–Hausdorff series and cyclic words

Inside the non-commutative power series in finitely many variables we single out the completed
free Lie algebra, define the series `log (exp x * exp y)` and form the quotient by commutators,
whose elements are series of cyclic words.
-/

namespace Canon

noncomputable section

open GradedCompletion

namespace FreeSeries

section Deriv

variable {R : Type*} [CommSemiring R] {X : Type*} [Fintype X]

/-- The part `∂ₖ a` of a series `a` lying to the left of a final letter `k`: every series is
`a₀ + ∑ₖ (∂ₖ a) * xₖ` in exactly one way.

-/
def rightDeriv (k : X) (a : FreeSeries R X) : FreeSeries R X :=
  ofCoeff fun w => coeff (w ++ [k]) a

end Deriv

section Lie

attribute [local instance] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (X : Type*)

/-- The free Lie algebra on the variables, read as its Lie words: the Lie subalgebra that the
generators span inside the free associative algebra under the commutator bracket.


-/
def lieWords : LieSubalgebra R (FreeAlgebra R X) :=
  LieSubalgebra.lieSpan R (FreeAlgebra R X) (Set.range (FreeAlgebra.ι R))

/-- The completed free Lie algebra `lie_n` inside the completed free associative algebra: the
series each of whose homogeneous components is a linear combination of Lie words.

-/
def lieSeries : Submodule R (FreeSeries R X) :=
  ⨅ k : ℕ, (lieWords R X).toSubmodule.comap (component k)

variable {R X}

theorem mem_lieSeries {a : FreeSeries R X} :
    a ∈ lieSeries R X ↔ ∀ k, component k a ∈ lieWords R X := by
  simp [lieSeries]

theorem var_mem_lieSeries (i : X) : (var i : FreeSeries R X) ∈ lieSeries R X := by
  refine mem_lieSeries.mpr fun k => ?_
  rw [var, component_of]
  split
  · exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  · exact zero_mem _

end Lie

section Hausdorff

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The Campbell–Hausdorff series `ch(x, y) = log (exp x * exp y)` in two variables.

-/
def bch : FreeSeries R (Fin 2) :=
  log (exp (var 0) (component_zero_var 0) * exp (var 1) (component_zero_var 1))
    (by simp [component_mul, component_zero_exp])

theorem component_zero_bch : component 0 (bch R) = 0 := by
  simp [bch, log, component_evalSeries]

end Hausdorff

end FreeSeries

section Cyclic

variable (R : Type*) [CommRing R] (X : Type*)

/-- The linear combinations of commutators `a * b - b * a` in the free algebra. -/
def commutatorSpan : Submodule R (FreeAlgebra R X) :=
  Submodule.span R (Set.range fun p : FreeAlgebra R X × FreeAlgebra R X => p.1 * p.2 - p.2 * p.1)

/-- The series whose components of positive degree are combinations of commutators. The constant
term is arbitrary, so that only words of positive length survive in the quotient. -/
def cyclicRelations : Submodule R (FreeSeries R X) :=
  ⨅ k : ℕ, (commutatorSpan R X).comap (component (k + 1))

/-- The space `tr_n` of series of cyclic words of positive length: the series in the variables
modulo constants and commutators, in each degree.

-/
abbrev CyclicWords : Type _ :=
  FreeSeries R X ⧸ cyclicRelations R X

/-- The projection of a series to its class among cyclic words.


-/
def CyclicWords.tr : FreeSeries R X →ₗ[R] CyclicWords R X :=
  (cyclicRelations R X).mkQ

end Cyclic

end

end Canon

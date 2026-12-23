/-
Vassiliev invariants that do not come from Lie algebras or Lie superalgebras.
-/
import Canon.LieSuper.WeightSystem
import Canon.LieSuper.DirectSum
import Canon.Vassiliev.Symbol

/-!
# Vassiliev invariants that do not come from Lie superalgebras

A finite-dimensional metrized Lie superalgebra `g` and a linear functional on the supercentre of
its universal enveloping superalgebra give a complex function on chord diagrams, the composition
of the functional with the universal weight system of `g`. The statement of this file says that
the symbols of the Vassiliev invariants of knots are not all linear combinations of such
functions, when `g` runs over the simple complex Lie superalgebras and their direct sums.
-/

open scoped Manifold

universe u

namespace LieSuper

open Knot

/-- **Vassiliev invariants that do not come from Lie superalgebras** (Vogel, Lieberum). There are
a natural number `n` and a complex Vassiliev invariant `v` of knots in `ℝ³`, of order at most `n`
and with symbol `f` in order `n`, such that `f` is not a complex linear combination of functions
of the following kind on the chord diagrams with `n` chords: `D ↦ ξ (φ_g D)`, where `g` is a
finite-dimensional complex Lie superalgebra (possibly with zero odd part, that is, a Lie algebra)
that is simple or a direct sum of simple ones, metrized by a form `B`, where `φ_g` is the universal
weight system of `(g, B)`, with values in the supercentre of the universal enveloping superalgebra
`U(g)`, and where `ξ` is any linear functional on this supercentre.

Catalogue: qt-cor-existence-of-vassiliev-invariants-not-coming-from-any-lie-su
First proved or stated (we believe): Vogel (1995), Algebraic structures on modules of diagrams. -/
theorem exists_isSymbol_notMem_span_universalWeightSystem :
    ∃ (n : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
      (f : {D : ChordDiagram.OnCircles 1 // D.order = n} → ℂ),
      Link.IsVassilievOfOrderLE n v ∧ Vassiliev.IsSymbol n v f ∧
      f ∉ Submodule.span ℂ {w | ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module ℂ L)
        (_ : FiniteDimensional ℂ L) (g : LieSuperalgebraB ℂ L) (B : LinearMap.BilinForm ℂ L)
        (h : g.IsMetrized B) (ξ : superCenter (UniversalEnveloping.part g) →ₗ[ℂ] ℂ),
        g.IsDirectSumOfSimple ∧ w = fun D => ξ (universalWeightSystem g B h D.1)} :=
  sorry

end LieSuper

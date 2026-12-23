/-
A closed Jacobi diagram that no weight system of a Lie superalgebra detects.
-/
import Canon.LieSuper.ClosedWeightSystem
import Canon.LieSuper.DiagramTensor
import Canon.LieSuper.Classical
import Canon.Jacobi.KnotSeries
import Canon.Jacobi.TangleInsertion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A closed diagram on which the weight systems of Lie superalgebras vanish

Vogel's algebra `Λ` acts on the closed Jacobi diagrams by insertion at a trivalent vertex, and a
metrized Lie superalgebra `g` gives a character `χ_g` of `Λ`. The statement of this file is
Vogel's construction of an element `λ` of `Λ` whose character is nonzero for some `D(2,1;α)` and
zero for all other basic simple Lie superalgebras, and for which the closed diagram `λ · t₁`,
where `t₁` is the Mercedes-Benz diagram, is nonzero while the universal weight system of every
direct sum of basic simple Lie superalgebras vanishes on it, and with it the weight system of
every representation.

A representation is given by matrices on a super vector space with a homogeneous basis.
-/

universe u

namespace LieSuperalgebraB

/-- **Vogel's closed diagram not detected by Lie superalgebras.** There is an element `λ` of
Vogel's algebra `Λ` with the following four properties.

* The character of `λ` is nonzero for some Lie superalgebra `D(2,1;α)`: there are a complex
  number `α`, a basic simple complex Lie superalgebra `g` isomorphic to `D(2,1;α)` and a form `B`
  that metrizes `g` with `χ_g(λ) ≠ 0`.
* The character of `λ` is zero for every basic simple complex Lie superalgebra `g` that is not
  isomorphic to `D(2,1;α)` for any `α`, and for every form `B` that metrizes `g`.
* The closed diagram `λ · t₁`, obtained from the Mercedes-Benz diagram `t₁` by inserting `λ` at
  its trivalent vertex, is not zero in the rational vector space of closed Jacobi diagrams.
* For every finite-dimensional complex Lie superalgebra `g` that is a finite direct sum of basic
  simple ones, the zero Lie superalgebra (the direct sum of the empty family) included, and every
  form `B` that metrizes `g`, the universal weight system `φ_g` with values in `U(g)` vanishes on
  `λ · t₁`: whenever `λ · t₁` is a combination of closed diagrams with rational coefficients, `φ_g`
  is zero on this combination, read with complex coefficients. So the weight system of `g`, `B`
  and `ρ`, for every representation `ρ` of `g` by matrices on a finite-dimensional super vector
  space, vanishes on `λ · t₁` too.

Catalogue: qt-thm-vogel-s-construction-of-a-weight-system-not-coming-from-a-li
First proved or stated (we believe): Vogel (1995), Algebraic structures on modules of diagrams. -/
theorem exists_vogelAlgebra_vertexAct_mercedes_ne_zero_and_weightSystem_eq_zero :
    ∃ u : Jacobi.Lambda,
      (∃ (L : Type u) (_ : AddCommGroup L) (_ : Module ℂ L) (g : LieSuperalgebraB ℂ L)
          (B : LinearMap.BilinForm ℂ L) (α : ℂ),
          g.IsBasicSimple ∧ g.IsDTwoOneAlpha α ∧ g.IsMetrized B ∧ g.vogelCharacter B u ≠ 0) ∧
      (∀ (L : Type u) [AddCommGroup L] [Module ℂ L] (g : LieSuperalgebraB ℂ L)
          (B : LinearMap.BilinForm ℂ L),
          g.IsBasicSimple → (¬∃ α : ℂ, g.IsDTwoOneAlpha α) → g.IsMetrized B →
            g.vogelCharacter B u = 0) ∧
      Jacobi.mercedesAct u ≠ 0 ∧
      ∀ (L : Type u) [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
        (g : LieSuperalgebraB ℂ L) (B : LinearMap.BilinForm ℂ L),
        Subsingleton L ∨ g.IsBasicSemisimple → g.IsMetrized B →
          (∀ (n : ℕ) (t s : Fin n → ℕ) (D : ∀ i, Jacobi.Diagram (Fin (t i)) (Fin (s i)))
              (a : Fin n → ℚ), Jacobi.mercedesAct u = ∑ i, a i • (D i).closedClass ℚ →
            g.closedUniversalWeightSystem B (∑ i, (a i : ℂ) • (D i).closedClass ℂ) = 0) ∧
          ∀ (r : ℕ) (ε : Fin r → ZMod 2) (ρ : L →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ),
            g.IsRepresentation ε ρ → g.weightSystem ℚ B ε ρ (Jacobi.mercedesAct u) = 0 :=
  sorry

end LieSuperalgebraB

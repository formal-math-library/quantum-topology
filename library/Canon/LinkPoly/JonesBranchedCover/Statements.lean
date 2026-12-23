/-
The Jones polynomial at `t = -1` and at a primitive sixth root of unity, and the double branched
cover: statements.
-/
import Canon.LinkPoly.Jones
import Canon.Diagram.Presents
import Canon.Manifold3.BranchedCover
import Canon.Knot.Complement
import Canon.Alexander.NormalizedPolynomial
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Jones polynomial and the double branched cover

Values of the Jones polynomial of a link in the 3-sphere that are read off the first homology of
the double cover of the sphere branched along the link: the value at `t = -1` (Lickorish and
Millett), its form for knots through the Alexander polynomial, and the value at `t = exp (π i / 3)`.

The Jones polynomial is a Laurent polynomial in `t ^ (1 / 2)`, attached to every oriented diagram
of the link; the statements are made for all oriented diagrams of a link in the 3-sphere.  Each
of them says that the sphere has a double covering branched along the link, and makes its claim
for all such coverings.  Homology is singular homology.
-/

namespace LinkPoly

open scoped Manifold LaurentPolynomial

universe u

/-- Let `K` be a knot in the 3-sphere and `V` its Jones polynomial, computed from any oriented
diagram `(P, o)` of `K`.  The knot `K` has exactly one Alexander polynomial `Δ` in the Conway
normalisation `Δ (t⁻¹) = Δ (t)`, `Δ (1) = 1`, and the value of `V` at `t = -1`, where
`t ^ (1 / 2)` is either square root `x` of `-1`, is the integer `Δ (-1)`.  The sphere has a
double covering branched along `K`, and for every such covering `p : M → S³` the torsion
subgroup of the first homology group of `M` with integer coefficients is finite, and its order
is the absolute value of `V (-1)`.

Catalogue: qt-thm-lickorish-millett-theorem-on-v-l-1
First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras. -/
theorem eval_jones_neg_one_of_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      (∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o) =
          ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) Δ : ℤ) : ℂ)) ∧
      (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        Finite (AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) ∧
        (Nat.card (AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) : ℝ) =
            ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ :=
  sorry

/-- Let `K` be an oriented link in the 3-sphere with `n ≥ 0` components and `V` its Jones
polynomial, computed from any oriented diagram `(P, o)` of `K`.  Write `V (-1)` for the value of
`V` where `t ^ (1 / 2)` is either square root `x` of `-1`.  The sphere has a double covering
branched along `K`, and for every such covering `p : M → S³`: if the first homology group of `M`
with integer coefficients is finite, its order is the absolute value of `V (-1)`; if it is
infinite, `V (-1) = 0`.  For the empty link `V = 1` and `M` is two copies of the sphere.

Catalogue: qt-thm-lickorish-millett-theorem-on-v-l-1-2
First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras. -/
theorem norm_eval_jones_neg_one {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        (Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ =
            Nat.card (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) ∧
        (Infinite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o) = 0) :=
  sorry

/-- Let `K` be an oriented link in the 3-sphere with `n ≥ 1` components and `V` its Jones
polynomial, computed from any oriented diagram `(P, o)` of `K`.  The sphere has a double covering
branched along `K`.  For every such covering `p : M → S³` let `d` be the dimension over the
field `ℤ/3` of the first homology group of `M` with coefficients in `ℤ/3`; then the value of `V`
at `t = exp (π i / 3)`, where `t ^ (1 / 2) = exp (π i / 6)`, is `ε * i ^ (n - 1) * (i * √3) ^ d`
for a sign `ε = ± 1`.

Catalogue: qt-thm-jones-polynomial-at-a-primitive-6th-root-of-unity-and-mod-3
First proved or stated (we believe): Lickorish, Millett (1986), Some evaluations of link polynomials. -/
theorem eval_jones_sixthRoot {n : ℕ} (hn : 1 ≤ n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _))
              (jones P o) =
            ε * Complex.I ^ (n - 1) * (Complex.I * (Real.sqrt 3 : ℂ)) ^
              Module.finrank (ZMod 3) (((AlgebraicTopology.singularHomologyFunctor
                (ModuleCat.{u} (ZMod 3)) 1).obj (ModuleCat.of (ZMod 3) (ULift.{u} (ZMod 3)))).obj
                  (TopCat.of M)) :=
  sorry

end LinkPoly

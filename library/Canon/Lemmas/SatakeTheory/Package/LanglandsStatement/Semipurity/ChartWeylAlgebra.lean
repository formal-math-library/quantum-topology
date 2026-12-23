import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsStatement.FrameWeylAlgebra
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeRhamCount

/-!
# Differential operators on a chart isomorphic to affine space

On an affine open with coordinates the Weyl algebra maps to the differential operators by the
coordinates and their derivatives, bijectively when the coordinates identify the functions with
polynomials.

## Main results

* `Semipurity.chartWeylHom`, `Semipurity.chartWeylHom_bijective`: the case of a chart.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry MvPolynomial Monodromic

noncomputable section

namespace SatakePackage.Semipurity

section Endomorphisms

variable {k : Type u} [Field k] {R : Type u} [CommRing R] {ι : Type u} {N : ι → Type u}
  [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] {S : Subalgebra k (∀ i, Module.End k (N i))}
  {n : ℕ} (Φ : DifferentialFrame R S n) (x : Fin n → R)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)

/-- The Weyl algebra to operators with a frame, for an algebra of families of endomorphisms. -/
def endWeylHom : WeylAlgebra k (Fin n) →ₐ[k] S :=
  Φ.weylHom x hx

theorem endWeylHom_X (i : Fin n) : endWeylHom Φ x hx (WeylAlgebra.X i) = Φ.coeff (x i) :=
  Φ.weylHom_X x hx i

theorem endWeylHom_D (i : Fin n) : endWeylHom Φ x hx (WeylAlgebra.D i) = Φ.op i :=
  Φ.weylHom_D x hx i

theorem endWeylHom_bijective [Algebra k R]
    (hk : ∀ a : k, Φ.coeff (algebraMap k R a) = algebraMap k S a)
    (hpoly : Function.Bijective (aeval x : MvPolynomial (Fin n) k →ₐ[k] R)) :
    Function.Bijective (endWeylHom Φ x hx) :=
  Φ.weylHom_bijective hk x hx hpoly

end Endomorphisms

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The derivations of the frame of a chart are dual to the coordinates. -/
theorem differentialFrameOn_der_coord (i j : Fin n) :
    (differentialFrameOn X hU c).der i (c.coord j) = if i = j then 1 else 0 := by
  refine (c.deriv_coord i j).trans ?_
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl]
  · rw [if_neg h]

/-- The Weyl algebra to the differential operators on a chart, by its coordinates. -/
def chartWeylHom : WeylAlgebra k (Fin n) →ₐ[k] differentialOperatorsOn X U :=
  endWeylHom (differentialFrameOn X hU c) c.coord (differentialFrameOn_der_coord X hU c)

/-- On a chart isomorphic to affine space the differential operators are the Weyl algebra. -/
theorem chartWeylHom_bijective
    (hpoly : Function.Bijective (aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U))) :
    Function.Bijective (chartWeylHom X hU c) :=
  endWeylHom_bijective (differentialFrameOn X hU c) c.coord _
    (fun a => (coe_differentialFrameOn_coeff X hU c _).trans (functionOperators_algebraMap a)) hpoly

/-- The image of a coordinate. -/
theorem chartWeylHom_X (i : Fin n) :
    chartWeylHom X hU c (WeylAlgebra.X i) = mulOn X U (c.coord i) :=
  (endWeylHom_X (differentialFrameOn X hU c) c.coord _ i).trans
    (coe_differentialFrameOn_coeff X hU c _)

/-- The image of a derivation. -/
theorem chartWeylHom_D (i : Fin n) :
    chartWeylHom X hU c (WeylAlgebra.D i) = (differentialFrameOn X hU c).op i :=
  endWeylHom_D (differentialFrameOn X hU c) c.coord _ i

end SatakePackage.Semipurity

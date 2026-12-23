import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowObjectSlices

/-!
# The family of a product on the lattices of a level times the line

On the lattices of level `b` times the line, the multiplication of the family reaches the family of
a product from the window times the line and the window of level zero; its slices are along the
projection followed by the inverse of the lattice of a graph of level zero, and along the
projection.  These form the family of a product over the slices of the family of its first factor.

## Main definitions

* `LanglandsSatake.familyMultiplication`, `LanglandsSatake.latticeRetraction`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian MonoidalCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open scoped Polynomial TensorProduct

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_graphAmbient
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]] {H : Type u}
  [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ)

/-- The multiplication of the family, on the products of the system. -/
abbrev familyMultiplication :
    ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a) ⟶
      latticeLine ρ b :=
  ⟨familyMult ρ a b (X : k[X]), smooth_familyMult ρ a b (X : k[X])⟩

end SatakePackage.LanglandsSatake

end

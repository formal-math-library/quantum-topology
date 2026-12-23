import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyRetraction

/-!
# The slices of the family of an object on a window

On the window from `a` to `b` times the line, with the retractions of the translation, the family
of an object has slices at the origin and at a point `t`; with the cuts of their products with the
window of level zero these form the slices of the family of an object.

## Main definitions

* `LanglandsSatake.familyLine`, `LanglandsSatake.latticeLine`, `LanglandsSatake.latticeSpace`
* `LanglandsSatake.windowRetraction`, `LanglandsSatake.windowParameter`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

open scoped Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_graphAmbient
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [Algebra.Smooth k k[X]] {H : Type u}
  [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ) (c : k) (r : k[X])

/-- The window times the line. -/
abbrev familyLine : SmoothSpace k :=
  ⟨graphAmbient ρ a b ⨯ baseOver k k[X], smooth_graphAmbient_baseOver ρ a b⟩

/-- The lattices of a level times the line. -/
abbrev latticeLine : SmoothSpace k :=
  ⟨ρ.latticeAmbient b k ⨯ baseOver k k[X], smooth_latticeAmbient_baseOver ρ b⟩

/-- The lattices of a level. -/
abbrev latticeSpace : SmoothSpace k :=
  ⟨ρ.latticeAmbient b k, MatrixRealisation.smooth_latticeAmbient ρ b k⟩

/-- The retraction of the translation onto the slice at `c`. -/
abbrev windowRetraction : (familyLine ρ a b).toOver ⟶ (windowSpace ρ a b).toOver :=
  sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
    graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
      (Polynomial.aeval c)

/-- A function of the line on the window times the line. -/
abbrev windowParameter : Γ((familyLine (k := k) ρ a b).toOver.left, ⊤) :=
  parameterFunction (graphAmbient ρ a b) r

end SatakePackage.LanglandsSatake

end

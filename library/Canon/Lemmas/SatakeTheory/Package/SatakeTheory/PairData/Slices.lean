import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceChartConstant

/-!
# The slices of windows and levels times the line

The images of modules on a window or a level as modules supported at a point of the line, along the
retraction of the translation, along the projection and along the projection followed by the
inverse of the lattice of a graph, are exact and linear.

## Main results
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped Polynomial

open Polynomial (X)

namespace SatakePackage.SatakeTheory

attribute [local instance] smooth_graphAmbient smooth_graphAmbient_baseOver smooth_line
  smooth_baseOver smooth_prod smooth_smoothVariety smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (b : ℕ) (r : k[X])

/-- The slices of the lattices of a level times the line, along the inverse of the lattice of a
graph. -/
abbrev latticeSlice : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X])) :=
  sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
    inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) r)

/-- The slices of the lattices of a level times the line, along the projection. -/
abbrev levelSlice : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X])) :=
  sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) r)

/-- Slices along the inverse of the lattice of a graph are exact and linear. -/
theorem exact_latticeSlice : PreservesFiniteLimits (latticeSlice ρ b r) ∧
    PreservesFiniteColimits (latticeSlice ρ b r) ∧ (latticeSlice ρ b r).Additive ∧
      (latticeSlice ρ b r).Linear k := by
  have := isIso_inverseLattice ρ b
  exact exact_sliceImage_fst_comp (ambientVariety ρ b) (V := graphVariety ρ 0 b)
    (ObjectProperty.homMk (inverseLattice ρ b) : ambientVariety ρ b ⟶ graphVariety ρ 0 b) r

/-- Slices along the projection are exact and linear. -/
theorem exact_levelSlice : PreservesFiniteLimits (levelSlice ρ b r) ∧
    PreservesFiniteColimits (levelSlice ρ b r) ∧ (levelSlice ρ b r).Additive ∧
      (levelSlice ρ b r).Linear k :=
  exact_sliceImage_parameterFunction (ambientVariety ρ b) r

/-- Slices along the inverse of the lattice of a graph are left exact. -/
theorem preservesFiniteLimits_latticeSlice : PreservesFiniteLimits (latticeSlice ρ b r) :=
  (exact_latticeSlice ρ b r).1

/-- Slices along the inverse of the lattice of a graph are right exact. -/
theorem preservesFiniteColimits_latticeSlice : PreservesFiniteColimits (latticeSlice ρ b r) :=
  (exact_latticeSlice ρ b r).2.1

/-- Slices along the inverse of the lattice of a graph are additive. -/
theorem additive_latticeSlice : (latticeSlice ρ b r).Additive :=
  (exact_latticeSlice ρ b r).2.2.1

/-- Slices along the inverse of the lattice of a graph are linear. -/
theorem linear_latticeSlice : (latticeSlice ρ b r).Linear k :=
  (exact_latticeSlice ρ b r).2.2.2

/-- Slices along the projection are left exact. -/
theorem preservesFiniteLimits_levelSlice : PreservesFiniteLimits (levelSlice ρ b r) :=
  (exact_levelSlice ρ b r).1

/-- Slices along the projection are right exact. -/
theorem preservesFiniteColimits_levelSlice : PreservesFiniteColimits (levelSlice ρ b r) :=
  (exact_levelSlice ρ b r).2.1

/-- Slices along the projection are additive. -/
theorem additive_levelSlice : (levelSlice ρ b r).Additive :=
  (exact_levelSlice ρ b r).2.2.1

/-- Slices along the projection are linear. -/
theorem linear_levelSlice : (levelSlice ρ b r).Linear k :=
  (exact_levelSlice ρ b r).2.2.2

end SatakePackage.SatakeTheory

end

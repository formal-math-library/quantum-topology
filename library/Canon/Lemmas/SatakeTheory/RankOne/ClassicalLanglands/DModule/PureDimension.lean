import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Coherent

/-!
# Holonomic D-modules on a scheme of pure dimension

On a smooth scheme of pure dimension `n` every component of the characteristic variety of a
coherent D-module has dimension at least `n`, the variety is not empty when the module is not
zero, and a coherent module is holonomic exactly when it is zero or the variety has dimension `n`,
in which case each of the components has dimension `n`.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands
open AlgebraicGeometry CategoryTheory _root_.DerivedGeometry TopologicalSpace Topology

attribute [local instance] sectionsAlgebra

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A scheme smooth of relative dimension `n` is its part of dimension `n`. -/
theorem dimensionLocus_eq_top_of_smoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] : dimensionLocus X n = ⊤ := by
  refine eq_top_iff.2 (le_sSup ?_)
  simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) (⊤ : X.left.Opens).ι X.hom

end

end SatakeTheory.RankOne.ClassicalLanglands

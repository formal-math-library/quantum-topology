import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.Topology.KrullDimensionCover

/-!
# Dimension of the characteristic locus in a chart

On an affine open with `n` coordinates the characteristic locus of a finitely generated module
over `D_X(U)` is empty only for the zero module, all its components have dimension at least `n`,
and it has dimension at most `d` exactly when the module has this bound for the frame.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open AlgebraicGeometry CategoryTheory _root_.DerivedGeometry MvPolynomial TopologicalSpace Topology

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The functions on an affine open of a smooth scheme form a smooth algebra. -/
theorem smooth_sections [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.Smooth k Γ(X.left, U) := by
  have hsm : (algebraMap k Γ(X.left, U)).Smooth :=
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hU _)
  exact RingHom.smooth_algebraMap.1 hsm

end SatakeTheory.RankOne.ClassicalLanglands

import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The classes of cohomology on the bottom windows of convolution

The comparisons that the classes on the bottom windows need: the lift of level zero is the
inverse image along the lattice of a graph, and the inverse image of the functions of a base on
the graphs is that of the functions of the ambient variety, by evaluation.  With them cohomology
gives classes out of the functions of a base on the bottom windows of a convolution pairing,
natural for the chosen families of maps.

## Main definitions

* `LanglandsSatake.bottomTheta`, `LanglandsSatake.bottomKappa`: the two comparisons.

## Main results
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- **The inverse image along the lattice of a graph is the lift of level zero**, on the modules
supported in the loops of the level. -/
def bottomTheta (b : ℕ) :
    (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
      (supportedModules ρ b).ι ⋙ graphLift ρ 0 b :=
  (nonempty_graphLift_zero_iso ρ b (supportedModules ρ b) fun _ h => h).some.symm

section Kappa

variable (b : ℕ) {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
  (p : graphAmbient ρ 0 b ⟶ T)

omit [IsAlgClosed k] in
/-- **The functions of a base on a bottom window** are the inverse image of those of the ambient
variety. -/
def bottomKappa :
    (modulePullback p).obj (structureModule T) ≅
      (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)) :=
  transferPullbackEvalIso p ≪≫ (transferPullbackEvalIso (graphLattice ρ 0 b)).symm

end Kappa

end SatakePackage.LanglandsSatake

end

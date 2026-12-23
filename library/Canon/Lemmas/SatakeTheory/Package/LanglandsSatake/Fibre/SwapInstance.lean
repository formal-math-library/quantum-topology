import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapUnits
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# The exchange of readings on the windows

Two families on one space have a fibre on the bottom window and one on a space moved by an
automorphism.  When every map of the moved fibres comes with a map of the fibres on the window
that exchanges the classes of the families, and the bottom classes of the products are the
restrictions to the window, some morphism of the products exchanges the readings of the
transports at the moved fibres.

## Main results
-/

noncomputable section

universe u t v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Source

attribute [local instance] SheafOfModules.hasExt

/-- Classes out of the functions moved along an automorphism and preceded by an isomorphism. -/
theorem bijective_comp_mapExactFunctor_source {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] (t : X ⟶ X) [IsIso t.left]
    [PreservesFiniteLimits (modulePullback t)] [PreservesFiniteColimits (modulePullback t)]
    (v : structureModule X ≅ (modulePullback t).obj (structureModule X))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (n : ℕ) :
    Function.Bijective fun y : Ext (structureModule X) M n =>
      (Ext.mk₀ v.hom).comp (y.mapExactFunctor (modulePullback t)) (zero_add n) := by
  let f := v ≪≫ transferPullbackEvalIso t
  have hf : Function.Bijective fun z : Ext (structureModule X) ((modulePullback t).obj M) n =>
      (Ext.mk₀ f.hom).comp z (zero_add n) := Function.bijective_iff_has_inverse.2
    ⟨fun z => (Ext.mk₀ f.inv).comp z (zero_add n), fun z => by simp, fun z => by simp⟩
  convert hf.comp (bijective_comp_mapExactFunctor_iso t M n) using 1
  funext y
  simp [f]

end Source

end SatakePackage.LanglandsSatake

end

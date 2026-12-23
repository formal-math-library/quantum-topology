import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.SubspaceLine
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MinorFrames
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.ChernNaturality

/-!
# The determinant class on a sum of lattices

The direct sum of lattices is split in each factor, so the determinant class pulls back
along it to the sum of the classes pulled back along the two projections.  The pulled lines map to
the direct images of further pull-backs, frames to frames, so their classes are natural for the
inverse image.

## Main definitions

* `LanglandsSatake.determinantLineMap`, `LanglandsSatake.pulledDeterminantLineMap`: the maps of
  lines.

## Main results
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  TopologicalSpace ClassicalLanglands DerivedGeometry LanglandsStatement DerivedCategory

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {a b c N : ℕ} {X X' : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- The line of the subspaces maps to the direct image of the line pulled back. -/
def determinantLineMap (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k) :
    ρ.subspaceLine j N ⟶ (Scheme.Modules.pushforward f.left).obj (pulledDeterminantLine j f) :=
  cocyclePullbackMap f.left (ρ.determinantCocycle j N)

/-- The map of the line of the subspaces takes frames to frames. -/
theorem isFrame_determinantLineMap (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k)
    (V : (ρ.latticeAmbient N k).left.Opens) (e : Γ(ρ.subspaceLine j N, V))
    (he : IsFrame (ρ.subspaceLine j N) e) :
    IsFrame (pulledDeterminantLine j f) (V := f.left ⁻¹ᵁ V) ((determinantLineMap j f).app V e) :=
  isFrame_cocyclePullbackMap f (ρ.iSup_ambientChart j N) (ρ.determinantCocycle_self j N)
    (ρ.determinantCocycle_mul j N) he

/-- A pulled line maps to the direct image of a further pull-back. -/
def pulledDeterminantLineMap (j : Fin ρ.count) (g : X' ⟶ X) (f : X ⟶ ρ.latticeAmbient N k) :
    pulledDeterminantLine j f ⟶
      (Scheme.Modules.pushforward g.left).obj (pulledDeterminantLine j (g ≫ f)) :=
  cocyclePullbackMap g.left (preimageCocycle f.left (ρ.determinantCocycle j N))

/-- The map of a pulled line takes frames to frames. -/
theorem isFrame_pulledDeterminantLineMap (j : Fin ρ.count) (g : X' ⟶ X)
    (f : X ⟶ ρ.latticeAmbient N k) (V : X.left.Opens) (e : Γ(pulledDeterminantLine j f, V))
    (he : IsFrame (pulledDeterminantLine j f) e) :
    IsFrame (pulledDeterminantLine j (g ≫ f)) (V := g.left ⁻¹ᵁ V)
      ((pulledDeterminantLineMap j g f).app V e) :=
  isFrame_cocyclePullbackMap g (iSup_preimage f.left (ρ.iSup_ambientChart j N))
    (preimageCocycle_self f.left (ρ.determinantCocycle_self j N))
    (preimageCocycle_mul f.left (ρ.determinantCocycle_mul j N)) he

variable [CharZero k]

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient

set_option synthInstance.maxHeartbeats 400000

/-- **The determinant class under an exact inverse image.** -/
theorem mapExactFunctor_determinantClass_comp (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k)
    [Smooth X.hom] [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves] :
    ((ρ.determinantClass j N).mapExactFunctor (transferBimodule f).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp
        (chernClass X (pulledDeterminantLine j f) (hasFrames_pulledDeterminantLine j f))
        (zero_add 2) := by
  rw [ρ.determinantClass_eq]
  exact mapExactFunctor_chernClass_comp f _ _ (determinantLineMap j f)
    (isFrame_determinantLineMap j f)

/-- **The class of a pulled line under an exact inverse image.** -/
theorem mapExactFunctor_chernClass_pulledDeterminantLine_comp (j : Fin ρ.count) (g : X' ⟶ X)
    (f : X ⟶ ρ.latticeAmbient N k) [Smooth X.hom] [Smooth X'.hom]
    [PreservesFiniteLimits (transferBimodule g).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule g).sheafTensorOnSheaves] :
    ((chernClass X (pulledDeterminantLine j f)
        (hasFrames_pulledDeterminantLine j f)).mapExactFunctor
          (transferBimodule g).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso g).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso g).hom).comp
        (chernClass X' (pulledDeterminantLine j (g ≫ f)) (hasFrames_pulledDeterminantLine j _))
        (zero_add 2) :=
  mapExactFunctor_chernClass_comp g _ _ (pulledDeterminantLineMap j g f)
    (isFrame_pulledDeterminantLineMap j g f)

end SatakePackage.LanglandsSatake

end

import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.CentreIso
import Canon.Lemmas.Hopf.DoubleCenter.RightCenter

/-!
# The two braidings of modules over a central Hopf monad and over a Drinfeld double agree

The modules over the central Hopf monad of a rigid category are braided by
`CategoryTheory.Centralizer.Structure.modulesBraidingIso`, and the representations of a
quasitriangular Hopf algebra by `Hopf.FDRep.braidedCategory`. Both describe the centre of the
category of representations of a finite-dimensional Hopf algebra `H`: as modules over the central
Hopf monad, and as representations of the Drinfeld double of `H`. There the two braidings are the
same.

## Main results

* `SharedLemmasB.CentralModules.modulesBraidingIso_toModules`: the braiding of the modules of two
  objects of the centre is the half-braiding of the first one at the second.
* `SharedLemmasB.CentralModules.braiding_eq_modulesBraidingIso`: for the modules of two
  representations of the Drinfeld double it is the braiding of the representations.
* `SharedLemmasB.CentralModules.exists_toModules_eq`: every module is that of a representation.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite CentralMonad Hopf Hopf.DoubleCenter

universe v u

namespace SharedLemmasB.CentralModules

attribute [local instance] Monad.Algebra.monoidalCategory

/-- The braiding of the modules of two objects of the centre is the half-braiding of the first one
at the second. -/
theorem modulesBraidingIso_toModules {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {Z : Centralizer C} (s : Z.Structure) [s.toMonad.IsBimonad]
    (X Y : Center C) :
    (s.modulesBraidingIso (s.toModules.obj X) (s.toModules.obj Y)).hom.f = (X.2.β Y.1).hom := by
  rw [s.modulesBraidingIso_hom_f']
  exact (braiding_hom_f_eq_tauHom Z.conjCoend X Y).symm

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The braiding of two representations of the Drinfeld double of `H` is the braiding of the
corresponding modules over the central Hopf monad of the representations of `H`. The tensor product
is reversed, as the half-braidings of the double are on the right. -/
theorem braiding_eq_modulesBraidingIso [RigidCategory (FDRep k H)ᴹᵒᵖ]
    {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure) [s.toMonad.IsBimonad]
    (hR : IsUniversalRMatrix k (DrinfeldDouble.rMatrix k H))
    (M N : FDRep k (DrinfeldDouble k H)) :
    (restrictTensorIso M N).hom ≫ restrictMap ((FDRep.braidedCategory hR).braiding M N).hom =
      (s.modulesBraidingIso (s.toModules.obj ((toRightCenter k H).obj N).unmop)
        (s.toModules.obj ((toRightCenter k H).obj M).unmop)).hom.f.unmop ≫
          (restrictTensorIso N M).hom := by
  rw [modulesBraidingIso_toModules]
  exact braiding_eq_rightHalfBraiding hR M N

/-- Every module over the central Hopf monad of the representations of `H` is that of a
representation of the Drinfeld double. -/
theorem exists_toModules_eq [RigidCategory (FDRep k H)ᴹᵒᵖ] {Z : Centralizer (FDRep k H)ᴹᵒᵖ}
    (s : Z.Structure) (A : s.toMonad.Algebra) :
    ∃ M, s.toModules.obj ((toRightCenter k H).obj M).unmop = A :=
  ⟨(ofRightCenter k H).obj (mop (s.toCenter.obj A)),
    (congrArg (fun X => s.toModules.obj (unmop X))
      (Functor.congr_obj ofRightCenter_toRightCenter (mop (s.toCenter.obj A)))).trans
        (Functor.congr_obj s.toCenter_comp_toModules A)⟩

end SharedLemmasB.CentralModules

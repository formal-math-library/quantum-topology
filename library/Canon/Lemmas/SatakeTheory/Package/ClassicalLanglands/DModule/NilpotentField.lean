import Canon.ClassicalLanglands.DModule.TopForm
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ModuleLocalization

/-!
# Vector fields nilpotent on a module

A vector field is nilpotent on a module over the differential operators if each section over its
open is killed by a power of it. This passes to submodules and, over an affine open, to quotients.

## Main definitions

* `ClassicalLanglands.IsNilpotentOn`
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  {E : vectorFields X U} {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Each section of the module is killed by a power of the vector field. -/
def IsNilpotentOn (E : vectorFields X U) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Prop :=
  ∀ m : sectionsModule X M U, ∃ i : ℕ, E.1 ^ i • m = 0

/-- A field nilpotent on a module is nilpotent on its submodules. -/
theorem IsNilpotentOn.of_mono (h : IsNilpotentOn E N) (s : M ⟶ N) [Mono s] :
    IsNilpotentOn E M := fun m =>
  (h (s.val.app (op U) m)).imp fun i hi => app_injective_of_mono s U
    (((s.val.app (op U)).hom.map_smul (E.1 ^ i) m).trans (hi.trans (map_zero _).symm))

/-- A field nilpotent on a quasi-coherent module over an affine open is nilpotent on its
quotients. -/
theorem IsNilpotentOn.of_epi (h : IsNilpotentOn E M) (hU : IsAffineOpen U)
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N) (p : M ⟶ N) [Epi p] :
    IsNilpotentOn E N := fun m => by
  obtain ⟨a, rfl⟩ := app_surjective_of_epi hU p hM hN m
  exact (h a).imp fun i hi => ((p.val.app (op U)).hom.map_smul (E.1 ^ i) a).symm.trans
    ((congrArg (p.val.app (op U)) hi).trans (map_zero _))

end SatakePackage.ClassicalLanglands

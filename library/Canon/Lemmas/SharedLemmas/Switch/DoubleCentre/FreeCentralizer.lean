/-
The representations of a finite-dimensional Hopf algebra are centralizable on the right.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.SharedLemmas.Switch.DoubleCentre.FreeCoend

/-!
# The centralizer of the monoidal opposite of `H`-mod

The representations `D(H) ⊗_H X` with their universal families give a coend of every
`(Y, Z) ↦ Z ⊗ X ⊗ Y^∨`: the monoidal opposite of the representations of `H` is centralizable.
-/

noncomputable section

universe u

namespace SharedLemmas.DoubleCentre

open CategoryTheory MonoidalCategory Hopf

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The monoidal opposite of the representations of `H` is centralizable. -/
theorem nonempty_centralizer :
    letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
    letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
    Nonempty (Centralizer (FDRep k H)ᴹᵒᵖ) :=
  letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
  letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
  ⟨CentralMonad.centralizerOfConjCoend fun V => freeConjCoend V.unmop⟩

end SharedLemmas.DoubleCentre

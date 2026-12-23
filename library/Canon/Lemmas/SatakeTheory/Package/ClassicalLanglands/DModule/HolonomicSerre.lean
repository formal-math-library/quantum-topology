import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components

/-!
# Submodules, quotients and extensions of holonomic D-modules

On a smooth scheme over a field of characteristic zero the middle term of a short exact sequence
of quasi-coherent D-modules is holonomic exactly when both ends are; on a quasi-compact one
holonomic modules have finite length.

## Main results

* `ClassicalLanglands.IsHolonomicDModule.hasFiniteLengthDModule`.
-/

universe u

noncomputable section

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- On a quasi-compact smooth scheme a holonomic module has finite length. -/
theorem IsHolonomicDModule.hasFiniteLengthDModule [CompactSpace X.left]
    (hM : IsHolonomicDModule M) : HasFiniteLengthDModule M := by
  rw [isHolonomicDModule_iff] at hM
  exact hasFiniteLengthDModule_of_hasCharDimLE hM.1.isQuasicoherent fun U hU n c => hM.2 ⟨U, hU⟩ n c

end SatakePackage.ClassicalLanglands

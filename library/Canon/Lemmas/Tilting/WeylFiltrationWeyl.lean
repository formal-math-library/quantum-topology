/-
The Weyl filtration of a Weyl module.
-/
import Canon.Tilting.Basic

/-!
# The Weyl filtration of a Weyl module
-/

namespace Tilting

open QuantumGroup

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A Weyl module of dominant highest weight has a Weyl filtration, with one step. -/
theorem hasWeylFiltration_weylModule {x : I → ℤ} (hx : C.IsDominant x) :
    HasWeylFiltration C B ζ (WeylModule C B ζ x) :=
  hasFiltration_apply (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C B ζ y.1) ⟨x, hx⟩

end General

end Tilting

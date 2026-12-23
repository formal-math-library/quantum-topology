/-
The two modules of coefficients of the obstructions of extensions are isomorphic.
-/
import Canon.TensorCat.GradedExtension.UnitsModule
import Canon.TensorCat.Picard.LiftRealisation

/-!
# The coefficients of the obstructions of extensions

The obstructions of graded extensions and those of lifts into the braided autoequivalences lie in
the cohomology of the group with coefficients in the units of the field, on which it acts
trivially.  The second module is the first one, lifted to the universe of the group.

## Main results

* `SharedLemmasB.UnitsCoefficients.exists_iso`: the two modules are isomorphic through `ULift.down`.
-/

namespace SharedLemmasB.UnitsCoefficients

open CategoryTheory TensorCat

universe w

/-- The coefficients of the two kinds of obstructions are isomorphic: forgetting the lift carries
`TensorCat.trivialUnitsModule k G` to `TensorCat.unitsModule k G`. -/
theorem exists_iso (k : Type w) [Field k] (G : Type w) [Group G] :
    ∃ e : trivialUnitsModule.{w, w} k G ≅ unitsModule k G,
      ∀ x : ULift.{w} (Additive kˣ), e.hom.hom x = x.down :=
  ⟨Rep.mkIso (Representation.Equiv.mk ULift.moduleEquiv fun _ => rfl), fun _ => rfl⟩

end SharedLemmasB.UnitsCoefficients

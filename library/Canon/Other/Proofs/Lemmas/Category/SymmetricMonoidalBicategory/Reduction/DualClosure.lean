import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse

/-!
# Duals of tensor products

An object has a dual exactly when its class has one in the category of isomorphism classes of
1-morphisms, so objects with duals contain the unit and are closed under tensor products.
-/

namespace Canon

open CategoryTheory MonoidalCategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- An exact pairing with the class of an object gives a dual of that object. -/
theorem nonempty_dualData_of_exactPairing {a a' : B}
    (p : ExactPairing (⟨a'⟩ : ClassCategory B) ⟨a⟩) : Nonempty (DualData a) := by
  obtain ⟨e, he⟩ := Quotient.exists_rep p.evaluation'
  exact ⟨DualData.ofExactPairing e p he.symm⟩

variable (B) in
/-- The unit has a dual. -/
theorem nonempty_dualData_unit : Nonempty (DualData (SymmetricMonoidalBicategoryData.unit : B)) :=
  nonempty_dualData_of_exactPairing (exactPairingUnit (C := ClassCategory B))

/-- A tensor product of objects with duals has a dual. -/
theorem nonempty_dualData_tensorObj {a b : B} (ha : Nonempty (DualData a))
    (hb : Nonempty (DualData b)) :
    Nonempty (DualData (SymmetricMonoidalBicategoryData.tensorObj a b)) := by
  obtain ⟨d⟩ := ha
  obtain ⟨e⟩ := hb
  let := d.exactPairing
  let := e.exactPairing
  exact nonempty_dualData_of_exactPairing
    (a' := SymmetricMonoidalBicategoryData.tensorObj e.dual d.dual)
    (ExactPairing.tensor (X₁ := (⟨e.dual⟩ : ClassCategory B)) (X₂ := ⟨d.dual⟩))

end Canon

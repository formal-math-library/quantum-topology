import Canon.Other.Proofs.DiagramAlgebra.HeckeAlgebra
import Mathlib.RingTheory.Congruence.Basic

/-!
# Traces on Hecke algebras from the free algebra

A linear functional on the free algebra that is invariant under cyclic permutation and does not
tell apart the two sides of a defining relation gives a functional on the Hecke algebra.
-/

noncomputable section

namespace Canon.HeckeAlgebra

variable {R : Type*} [CommRing R] {a b : R} {n : ℕ}
  (f : FreeAlgebra R (Fin (n - 1)) →ₗ[R] R)
  (hcyc : ∀ x y, f (x * y) = f (y * x))

/-- Elements that the functional cannot tell apart under multiplication. -/
def descentCon : RingCon (FreeAlgebra R (Fin (n - 1))) where
  r x x' := ∀ y, f (x * y) = f (x' * y)
  iseqv := ⟨fun _ _ => rfl, fun h y => (h y).symm, fun h h' y => (h y).trans (h' y)⟩
  mul' {u u' w w'} hu hw y := by
    rw [mul_assoc u, hu, ← mul_assoc, hcyc, ← mul_assoc, hcyc, hw, hcyc, mul_assoc y, hcyc]
  add' {u u' w w'} hu hw y := by rw [add_mul, add_mul, map_add, map_add, hu, hw]

variable (hrel : ∀ x x', Rel a b n x x' → ∀ y, f (x * y) = f (x' * y))

/-- The map to the quotient by what the functional cannot tell apart. -/
def toDescentQuot : HeckeAlgebra a b n →ₐ[R] (descentCon f hcyc).Quotient :=
  RingQuot.liftAlgHom R
    ⟨RingCon.mkₐ (α := R) (descentCon f hcyc), fun x x' h => (RingCon.eq _).2 (hrel x x' h)⟩

/-- The map to the quotient sends the image of a free element to its class. -/
theorem toDescentQuot_mk (x : FreeAlgebra R (Fin (n - 1))) :
    toDescentQuot f hcyc hrel (RingQuot.mkAlgHom R (Rel a b n) x) =
      RingCon.mkₐ (α := R) (descentCon f hcyc) x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The induced functional on the Hecke algebra. -/
def descend : HeckeAlgebra a b n →ₗ[R] R where
  toFun x := Quotient.liftOn' (toDescentQuot f hcyc hrel x) f fun u u' h => by simpa using h 1
  map_add' x y := by
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel a b n) x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel a b n) y
    simp only [← map_add, toDescentQuot_mk]
    exact map_add f x y
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel a b n) x
    simp only [← map_smul, toDescentQuot_mk]
    exact map_smul f r x

/-- The induced functional has the given values. -/
theorem descend_mk (x : FreeAlgebra R (Fin (n - 1))) :
    descend f hcyc hrel (mk a b n x) = f x := by
  show Quotient.liftOn' (toDescentQuot f hcyc hrel (RingQuot.mkAlgHom R (Rel a b n) x)) _ _ = _
  rw [toDescentQuot_mk]
  rfl

include hcyc in
/-- The induced functional is symmetric. -/
theorem descend_mul_comm (x y : HeckeAlgebra a b n) :
    descend f hcyc hrel (x * y) = descend f hcyc hrel (y * x) := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel a b n) x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel a b n) y
  rw [← map_mul, ← map_mul]
  exact (descend_mk f hcyc hrel _).trans ((hcyc x y).trans (descend_mk f hcyc hrel _).symm)

end Canon.HeckeAlgebra

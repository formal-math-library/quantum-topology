import Canon.Lemmas.QHolonomic.TorusEvaluation
import Canon.Published3.QHolonomic.TorusSpecialization

/-!
# The classical specialisation of the quantum torus

The proofs on characteristic varieties evaluate the quantum torus at a parameter `t` that goes to a
square root of one.  This is the official evaluation at `q = t² = 1`.

## Main results

* `Published3.Links.TorusSpecialization.classicalTorus_e`: the value on a basis vector.
* `Published3.Links.TorusSpecialization.torusSpecialization_eq`: the two maps are equal.
-/

open Skein Skein.QuantumTorus

namespace Published3.Links.TorusSpecialization

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : Rˣ) (ht : φ t * φ t = 1)

/-- The value of the official evaluation on the generator with exponent `(a, b)`. -/
theorem classicalTorus_e (a b : ℤ) :
    Published3.QHolonomic.classicalTorus φ t ht (e t detForm (a, b)) =
      AddMonoidAlgebra.single (a, b) (φ ((t ^ (-(a * b)) : Rˣ) : R)) := by
  let _ := ((algebraMap S (AddMonoidAlgebra S (ℤ × ℤ))).comp φ).toAlgebra
  have hs : Units.map (φ : R →* S) t ^ (2 : ℤ) = 1 := Units.ext ((pow_two _).trans ht)
  have h : Units.map (φ : R →* S) t ^ (a * b) = Units.map (φ : R →* S) (t ^ (-(a * b))) := by
    rw [map_zpow, ← mul_one (_ ^ (-(a * b))), ← one_zpow (a * b), ← hs, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  exact (lift_e _ _ _ (a, b)).trans (congrArg (AddMonoidAlgebra.single (a, b)) (congrArg _ h))

/-- The value of the official evaluation on a scalar. -/
theorem classicalTorus_algebraMap (r : R) :
    Published3.QHolonomic.classicalTorus φ t ht (algebraMap R (QuantumTorus R t detForm) r) =
      AddMonoidAlgebra.single 0 (φ r) := by
  let _ := ((algebraMap S (AddMonoidAlgebra S (ℤ × ℤ))).comp φ).toAlgebra
  exact AlgHom.commutes _ r

/-- **The evaluations agree**, for every homomorphism of the scalars. -/
theorem torusSpecialization_eq :
    QHolonomic.torusSpecialization φ t ht = Published3.QHolonomic.classicalTorus φ t ht := by
  let _ := (AddMonoidAlgebra.singleZeroRingHom.comp φ :
    R →+* AddMonoidAlgebra S (ℤ × ℤ)).toAlgebra
  refine RingHom.ext fun P => ?_
  have hP : P ∈ Submodule.span R (Set.range (e t detForm)) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, rfl⟩ := h
    rw [classicalTorus_e]
    exact lift_e _ _ _ p
  | zero => rw [map_zero, map_zero]
  | add P Q _ _ hP hQ => rw [map_add, map_add, hP, hQ]
  | smul r P _ hP =>
    rw [Algebra.smul_def, map_mul, map_mul, hP, classicalTorus_algebraMap]
    exact congrArg (· * _) (AlgHom.commutes _ r)

end Published3.Links.TorusSpecialization

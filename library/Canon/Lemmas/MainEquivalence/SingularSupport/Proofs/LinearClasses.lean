import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LinearModules
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ShiftedClasses

/-!
# Linearity of the classes of maps of modules

## Main results

* `DerivedGeometry.shiftedClass_add`, `DerivedGeometry.shiftedClass_smul`: the map to a shift in the
  stable category, of a class of maps of modules, is linear in the class.
-/

universe u

open CategoryTheory SatakeTheory

namespace DerivedGeometry

open DGModule

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q : SemifreeModule R.1.obj}

/-- The map of a sum of classes. -/
theorem stableClass_add (z z' : homHomology P.toDGModule Q.toDGModule 0) :
    stableClass (z + z') = stableClass z + stableClass z' :=
  @hoClass_add k _ _ R P Q
    (inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_moduleCategory R))))
    (inferInstanceAs (Limits.HasBinaryBiproducts
      (StableHomotopy (isStableCategory_moduleCategory R)))) z z'

/-- The map of a multiple of a class. -/
theorem stableClass_smul (r : CommDGAlgCat.zeroHomology R.1)
    (z : homHomology P.toDGModule Q.toDGModule 0) : stableClass (r • z) = r • stableClass z :=
  (@smul_hoHomEquiv k _ _ R P Q
    (inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_moduleCategory R))))
    (inferInstanceAs (Limits.HasBinaryBiproducts
      (StableHomotopy (isStableCategory_moduleCategory R)))) r z).symm

/-- The shifted map of a sum of classes. -/
theorem shiftedClass_add (n : ℕ) (z z' : homHomology P.toDGModule Q.toDGModule (-n)) :
    shiftedClass n (z + z') = shiftedClass n z + shiftedClass n z' := by
  induction n generalizing Q with
  | zero =>
    refine (congrArg (ShiftedHom.mk₀ (0 : ℤ) rfl) (stableClass_add z z')).trans ?_
    exact Preadditive.add_comp _ _ _ _ _ _
  | succ n ih =>
    have h₁ : -((n + 1 : ℕ) : ℤ) + 1 = -n := by simp
    have h₂ : (1 : ℤ) + n = (n + 1 : ℕ) := by simp [add_comm]
    rw [shiftedClass_succ _ h₁ h₂, map_add, ih, ShiftedHom.add_comp]
    rfl

/-- The shifted map of a multiple of a class. -/
theorem shiftedClass_smul (n : ℕ) (r : CommDGAlgCat.zeroHomology R.1)
    (z : homHomology P.toDGModule Q.toDGModule (-n)) :
    shiftedClass n (r • z) = r • shiftedClass n z := by
  induction n generalizing Q with
  | zero =>
    refine (congrArg (ShiftedHom.mk₀ (0 : ℤ) rfl) (stableClass_smul r z)).trans ?_
    exact Linear.smul_comp _ _ _ _ _ _
  | succ n ih =>
    have h₁ : -((n + 1 : ℕ) : ℤ) + 1 = -n := by simp
    have h₂ : (1 : ℤ) + n = (n + 1 : ℕ) := by simp [add_comm]
    have h₃ : homComp h₁ (shiftClass Q) (r • z) = r • homComp h₁ (shiftClass Q) z := by
      rw [← homComp_smul_homId_right r z, ← homComp_smul_homId_right r (homComp h₁ _ z)]
      exact homComp_assoc _ _ _ _ _ _ _
    rw [shiftedClass_succ _ h₁ h₂, h₃, ih, ShiftedHom.smul_comp]
    rfl

end DerivedGeometry

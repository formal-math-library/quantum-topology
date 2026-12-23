/-
The cross product of two classes.
-/
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Basic

/-!
# The cross product of two classes

## Main definitions

* `StableMappingClass.Recon.pairClass a b`: the cross product of two classes.
-/

open AlgebraicTopology

noncomputable section

namespace StableMappingClass.Recon

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cross product of two classes. -/
def pairClass (a : ComplexCohomology X) (b : ComplexCohomology Y) : ComplexCohomology (X × Y) :=
  ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) a *
    ComplexCohomology.pullback (ContinuousMap.snd : C(X × Y, Y)) b

/-- A sum in the first factor. -/
theorem pairClass_add_left (a a' : ComplexCohomology X) (b : ComplexCohomology Y) :
    pairClass (a + a') b = pairClass a b + pairClass a' b := by
  rw [pairClass, map_add, add_mul]; rfl

/-- A sum in the second factor. -/
theorem pairClass_add_right (a : ComplexCohomology X) (b b' : ComplexCohomology Y) :
    pairClass a (b + b') = pairClass a b + pairClass a b' := by
  rw [pairClass, map_add, mul_add]; rfl

/-- A multiple in the first factor. -/
theorem pairClass_smul_left (t : ℂ) (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    pairClass (t • a) b = t • pairClass a b := by
  rw [pairClass, map_smul, smul_mul_assoc]; rfl

/-- A multiple in the second factor. -/
theorem pairClass_smul_right (t : ℂ) (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    pairClass a (t • b) = t • pairClass a b := by
  rw [pairClass, map_smul, mul_smul_comm]; rfl

/-- Pulling back a cross product along a product of maps. -/
theorem pullback_prodMap_pairClass {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X', X)) (f' : C(Y', Y)) (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    ComplexCohomology.pullback (f.prodMap f') (pairClass a b) =
      pairClass (ComplexCohomology.pullback f a) (ComplexCohomology.pullback f' b) := by
  simp only [pairClass, map_mul, singularCohomologyRingMap_map]
  rfl

end StableMappingClass.Recon

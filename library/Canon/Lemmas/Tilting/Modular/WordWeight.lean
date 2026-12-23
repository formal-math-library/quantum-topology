/-
The weights of a module of a quantum group are stable under the words in the simple reflections.
-/
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.Tilting.Modular.UnitObject

/-!
# Weights and words in the simple reflections

The weights of a finite-dimensional module of type 1 of a quantum group of finite type are stable
under each simple reflection, so they are stable under every word in the simple reflections.

* `QuantumGroup.RestrictedUq.weightSpace_weightWord_ne_bot`: the statement.
-/

universe u

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

/-- The weights of a finite-dimensional module of type 1 of the restricted quantum group of
finite type are stable under the Weyl group: with a weight `y`, the image of `y` under the
simple reflections of any word is a weight. -/
theorem weightSpace_weightWord_ne_bot [Module.Finite k U] (hC : C.IsFiniteType)
    (hρ : IsTypeOne ρ) (w : List I) {y : I → ℤ} (hy : weightSpace ρ y ≠ ⊥) :
    weightSpace ρ (C.weightWord w y) ≠ ⊥ := by
  induction w with
  | nil => exact hy
  | cons i w ih => exact weightSpace_simpleReflection_ne_bot hC hρ i ih

end QuantumGroup.RestrictedUq

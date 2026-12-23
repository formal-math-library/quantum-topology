/-
Membership in ℓ-weight spaces and their description on finite-dimensional modules.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# ℓ-weight spaces

A vector is in the ℓ-weight space of a monomial when one power kills it for all operators at
once. On a finite-dimensional module the power `dim V` always does, so the space is the
intersection of the generalised eigenspaces.

## Main statements

* `QuantumAffine.mem_lWeightSpace`
* `QuantumAffine.lWeightSpace_eq_iInf_maxGenEigenspace`
-/

open Module

namespace QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] {m : I × ℂˣ →₀ ℤ}

/-- A vector is in the ℓ-weight space when one power of all the shifted operators kills it. -/
theorem mem_lWeightSpace {v : V} :
    v ∈ lWeightSpace C q V m ↔ ∃ p : ℕ, ∀ (s : ℤˣ) (i : I) (n : ℕ),
      ((Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n)) -
        lWeightEigenvalue C q m s i n • 1) ^ p) v = 0 := by
  have hmono : Monotone fun p : ℕ => (⨅ (s : ℤˣ) (i : I) (n : ℕ), End.genEigenspace
      (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))) (lWeightEigenvalue C q m s i n) p :
      Submodule ℂ V) := fun a b hab =>
    iInf_mono fun s => iInf_mono fun i => iInf_mono fun n =>
      (End.genEigenspace _ _).monotone (Nat.cast_le.2 hab)
  refine (Submodule.mem_iSup_of_directed _ hmono.directed_le).trans ?_
  simp only [Submodule.mem_iInf, End.mem_genEigenspace_nat, LinearMap.mem_ker]

/-- An ℓ-weight space is contained in each generalised eigenspace. -/
theorem lWeightSpace_le_maxGenEigenspace (s : ℤˣ) (i : I) (n : ℕ) :
    lWeightSpace C q V m ≤ End.maxGenEigenspace
      (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))) (lWeightEigenvalue C q m s i n) :=
  iSup_le fun _ => (iInf_le_of_le s (iInf_le_of_le i (iInf_le _ n))).trans
    ((End.genEigenspace _ _).monotone le_top)

/-- On a finite-dimensional module an ℓ-weight space is the intersection of the generalised
eigenspaces. -/
theorem lWeightSpace_eq_iInf_maxGenEigenspace [FiniteDimensional ℂ V] :
    lWeightSpace C q V m = ⨅ (s : ℤˣ) (i : I) (n : ℕ), End.maxGenEigenspace
      (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))) (lWeightEigenvalue C q m s i n) :=
  le_antisymm (le_iInf fun s => le_iInf fun i => le_iInf fun n =>
      lWeightSpace_le_maxGenEigenspace s i n)
    (le_iSup_of_le (finrank ℂ V) (iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
      End.genEigenspace_le_genEigenspace_finrank _ _ ⊤))

end QuantumGroup.QuantumAffine

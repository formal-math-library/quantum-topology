import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotValue

/-!
# The slot configuration of a matching

A matching of the slots gives the configuration with no other components in which the meridians
link as the matching: the generators of the graded pieces of the Y-graph filtration.

## Main definitions

* `Canon.matchingMatrix`
* `Canon.BraidGroup.matchingBracket`: the configuration as a formal sum of homology spheres.
-/

noncomputable section

namespace Canon

open Matrix

variable {σ : Type*} [DecidableEq σ]

/-- The matrix of a matching. -/
def matchingMatrix (τ : Equiv.Perm σ) : Matrix σ σ ℤ :=
  Matrix.of fun x y => if τ x = y then 1 else 0

theorem isSymm_matchingMatrix {τ : Equiv.Perm σ} (hτ : Function.Involutive τ) :
    (matchingMatrix τ).IsSymm := by
  refine IsSymm.ext fun x y => ?_
  simp only [matchingMatrix, Matrix.of_apply]
  congr 1
  exact propext ⟨fun h => by rw [← h, hτ], fun h => by rw [← h, hτ]⟩

theorem matchingMatrix_mul_self [Fintype σ] {τ : Equiv.Perm σ} (hτ : Function.Involutive τ) :
    matchingMatrix τ * matchingMatrix τ = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_single (τ x) (fun z _ hz => by simp [matchingMatrix, hz.symm])
    (by simp)]
  simp [matchingMatrix, one_apply, hτ x]

namespace BraidGroup

variable {n : ℕ}

/-- The configuration in which the meridians link as the matching and nothing else is present, as
a formal sum of homology spheres. -/
def matchingBracket (τ : Equiv.Perm (Fin n × Fin 3)) : HomologySphereClass →₀ ℚ :=
  slotBracket (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (matchingMatrix τ))

/-- The value of the configuration of a matching. -/
def matchingValue (τ : Equiv.Perm (Fin n × Fin 3)) : YGraphQuotient n :=
  Submodule.Quotient.mk (matchingBracket τ)

theorem matchingValue_eq_slotValue (τ : Equiv.Perm (Fin n × Fin 3)) :
    matchingValue τ = slotValue
        (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (matchingMatrix τ)) :=
  rfl

end BraidGroup

end Canon

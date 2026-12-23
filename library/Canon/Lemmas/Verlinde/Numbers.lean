/-
The trace of the complexified Verlinde ring and the Verlinde numbers as sums over the weights.
-/
import Canon.Lemmas.Frobenius.Diagonal
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.Verlinde.LevelWeights

/-!
# The trace and the Verlinde numbers as sums over the weights of level `k`

## Main results

* `Verlinde.LevelWeights.coe_eq`: the finite set of the weights of level `k` is the set `P_k`.
* `Verlinde.LevelWeights.counit_eq_sum`: the trace is `f ↦ ∑ σ, θ σ * f σ`.
* `Verlinde.LevelWeights.number_eq_sum`: the number is `∑ σ, θ σ * (θ σ)⁻¹ ^ g`.
-/

namespace Verlinde

namespace LevelWeights

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) (k : ℕ)

/-- The finite set of the weights of level at most `k` is the set `P_k`. -/
theorem coe_eq : (levelWeights C k : Set (I → ℤ)) = C.levelWeights k := by
  have hf : (C.levelWeights k).Finite := by
    by_cases h : C.IsFiniteType ∧ C.IsIndecomposable
    · exact C.finite_levelWeights (h.1.exists_isGreatest_roots h.2) k
    · exact Set.finite_empty.subset fun x hx => (h ⟨hx.1, hx.2.1⟩).elim
  rw [levelWeights, dif_pos hf, Set.Finite.coe_toFinset]

variable [DecidableEq I]

/-- The Frobenius trace of the complexified Verlinde ring is `f ↦ ∑ σ, θ σ * f σ`. -/
theorem counit_eq_sum (f : CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) :
    Coalgebra.counit (R := ℂ) f =
      ∑ σ : {σ // σ ∈ levelWeights C k}, (projectorTrace C k σ : ℂ) * f σ := by
  refine (Frobenius.Diagonal.counit_apply _ f).trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [dif_neg (Complex.ofReal_ne_zero.2 (projectorTrace_pos C k σ.2).ne')]
  rfl

/-- Verlinde's formula: the number of genus `g` is `∑ σ, θ σ * (θ σ)⁻¹ ^ g`. -/
theorem number_eq_sum (g : ℕ) :
    number C k g = ∑ σ : {σ // σ ∈ levelWeights C k},
      (projectorTrace C k σ : ℂ) * ((projectorTrace C k σ : ℂ)⁻¹) ^ g := by
  rw [number, counit_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => congrArg _
    ((Pi.pow_apply _ g σ).trans (congrArg (· ^ g) ?_))
  refine (congrFun (Frobenius.Diagonal.mul'_comul_one _) σ).trans ?_
  rw [dif_neg (Complex.ofReal_ne_zero.2 (projectorTrace_pos C k σ.2).ne')]
  rfl

end LevelWeights

end Verlinde

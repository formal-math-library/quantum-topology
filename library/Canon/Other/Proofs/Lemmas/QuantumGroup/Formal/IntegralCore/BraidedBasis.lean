import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Independence

/-!
# Independence of the basis of the braided core

The tails of the transmuted tensors are `1` modulo `ℏ`, so the transmuted tensors of the even
monomials are as independent as the plain ones, whatever weights are used for the tails.

## Main results

* `Canon.FormalQuantumGroup.linearIndependent_braidedBasis_evenMonomial`: independence.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Modulo `ℏ` every `K γ` is `1`. -/
theorem classicalHom_K {k : Type*} [Field k] [Algebra ℚ k] (a : I → I → ℤ) (d : I → kˣ)
    (γ : I →₀ ℤ) : classicalHom a d (K a d γ) = 1 := by
  rw [K, classicalHom_mk, expSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk]
  simp

variable {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The basis of the braided core of the even monomials is independent. -/
theorem linearIndependent_braidedBasis_evenMonomial (h : IsStandardData D d w) {n : ℕ}
    (wt : PBWIndex w → I →₀ ℤ) :
    LinearIndependent (PowerSeries ℂ) (braidedBasis (evenMonomial D d w) wt (n := n)) := by
  refine Eq.mp ?_ (linearIndependent_prod_evenMonomial h
    (fun (J : Fin n → PBWIndex w) i ↦ K D.a d (∑ j ∈ Finset.Ioi i, wt (J j)))
    fun _ _ ↦ classicalHom_K _ _ _)
  congr 1
  funext J
  simp [braidedBasis, transmutedTensor_apply, legTensor_apply, weightTail, ← map_mul,
    rootPlace_rootLeg]

end Canon.FormalQuantumGroup

end

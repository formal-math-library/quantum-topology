/-
The elements `K_γ` of the h-adic quantum group are group-like.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.UhHopf

/-!
# The coproduct of the elements `K_γ` of `U_h(𝔤)`

The Cartan element `H_γ` of an element `γ` of the root lattice is primitive, so that its
exponential `K_γ = e^{t h H_γ}` is group-like.

## Main results

* `QuantumGroup.UhB.comul_rootH`: `Δ(H_γ) = H_γ ⊗̂ 1 + 1 ⊗̂ H_γ`.
* `QuantumGroup.UhB.comul_rootK`: `Δ(K_γ) = K_γ ⊗̂ K_γ`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The Cartan element `H_γ` of an element `γ` of the root lattice is primitive. -/
theorem comul_rootH (γ : I →₀ ℤ) :
    comul k C t (rootH k C t γ) =
      Hadic.inl k (UhB k C t) (UhB k C t) (rootH k C t γ) +
        Hadic.inr k (UhB k C t) (UhB k C t) (rootH k C t γ) := by
  rw [rootH_eq_sum_zsmul_H]
  unfold Finsupp.sum
  simp only [map_sum, map_zsmul, comul_H, ← Hadic.inl_apply, ← Hadic.inr_apply, smul_add,
    Finset.sum_add_distrib]

/-- The elements `K_γ` of the root lattice are group-like: `Δ(K_γ) = K_γ ⊗̂ K_γ`. -/
theorem comul_rootK (γ : I →₀ ℤ) :
    comul k C t (rootK k C t γ : UhB k C t) =
      Hadic.tmul k (rootK k C t γ : UhB k C t) (rootK k C t γ : UhB k C t) := by
  have hc : Commute (Hadic.inl k (UhB k C t) (UhB k C t) (rootH k C t γ))
      (Hadic.inr k (UhB k C t) (UhB k C t) (rootH k C t γ)) := by
    rw [commute_iff_eq, Hadic.inl_mul_inr, Hadic.inr_mul_inl]
  rw [rootK_eq_cartanEval, map_cartanEval, comul_rootH, cartanEval_add_exp t hc,
    ← map_cartanEval, ← map_cartanEval, Hadic.inl_mul_inr]

end UhB

end QuantumGroup

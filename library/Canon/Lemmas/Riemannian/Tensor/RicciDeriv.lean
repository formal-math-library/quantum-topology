/-
The covariant derivatives of the Ricci tensor are bounded by those of the curvature tensor.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Tensor.FlowBridge

/-!
# The derivatives of the Ricci tensor against those of the curvature tensor

* `TensorCalc.LeviCivita.ricIterDeriv`: the iterated covariant derivatives of the Ricci tensor, a
  linear expression in those of the curvature tensor.
* `Riemannian.Coord.exists_compSq_covIter_ricComp_le`: for every order `k` there is a constant,
  the same for all flows of one dimension, with `|∇ᵏ Ric|² ≤ C |∇ᵏ Rm|²`.
-/

open scoped ContDiff Topology
open Finset

namespace TensorCalc

namespace LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  (C : LeviCivita ι A)

/-- The iterated covariant derivatives of the Ricci tensor. -/
def ricIterDeriv : (k : ℕ) → (Fin (2 + k) → ι) → A
  | 0 => reindex finTwoEquiv.symm C.ricTensor
  | k + 1 => reindex (finSuccEquiv (2 + k)).symm (C.nabla (ricIterDeriv k))

/-- The derivatives of the Ricci tensor are linear in those of the curvature tensor. -/
theorem isLin_ricIterDeriv : ∀ k, C.IsLin k (C.ricIterDeriv k)
  | 0 => isLin_ricTensor.reindex _
  | k + 1 => (isLin_ricIterDeriv k).nabla.reindex _

end LeviCivita

end TensorCalc

namespace Riemannian

namespace Coord

open TensorCalc

variable {n : ℕ}

/-- The derivatives of the Ricci tensor on a flow, as iterated covariant derivatives. -/
theorem flowEval_ricIterDeriv (α : FlowData n) : ∀ (k : ℕ) (p : α.dom) (a : Fin (2 + k) → Fin n),
    flowEval α p ((flowLeviCivita n).ricIterDeriv k a) =
      covIter (α.G p.1.1) k (ricComp (α.G p.1.1)) a p.1.2
  | 0, p, a => by
    simp only [LeviCivita.ricIterDeriv, TensorCalc.reindex, LeviCivita.ricTensor, flowEval_ric]
    rfl
  | k + 1, p, a => by
    have ih := fun (q : α.dom) b => flowEval_ricIterDeriv α k q b
    simp only [LeviCivita.ricIterDeriv, TensorCalc.reindex, LeviCivita.nabla, TensorCalc.cov,
      map_sub, map_sum, map_mul, ih, flowEval_Γ, finSuccEquiv_symm_none, finSuccEquiv_symm_some]
    rw [flowEval_d
      (F := fun t => covIter (α.G t) k (ricComp (α.G t)) fun s => a s.succ) fun q => ih q _]
    rfl

/-- For every order `k` there is a constant, the same for all Ricci flows of this dimension, with
`|∇ᵏ Ric|² ≤ C |∇ᵏ Rm|²`. -/
theorem exists_compSq_covIter_ricComp_le (n k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
      (U : Set (Space n)), IsFlowOn G I U → I.OrdConnected → I.Nontrivial →
      ∀ t ∈ I, ∀ y ∈ U,
        compSq (G t) (covIter (G t) k (ricComp (G t))) y ≤ C * derivSq (G t) k y := by
  obtain ⟨c, hc, hb⟩ := ((flowLeviCivita n).isLin_ricIterDeriv k).norm_le
  refine ⟨c ^ 2, sq_nonneg c, fun G I U h hI hI' t ht y hy => ?_⟩
  let α : FlowData n := ⟨G, I, U, hI, hI', h⟩
  let p : α.dom := ⟨(t, y), ht, hy⟩
  have h0 := hb (flowEval α p) (isGram_flowGinv α p)
  rw [LeviCivita.curvNorm_eq_sqrt, flowEval_curvSq] at h0
  have e : tensorNorm (fun a b => flowEval α p ((flowLeviCivita n).G a b))
      (evalT (flowEval α p) ((flowLeviCivita n).ricIterDeriv k)) =
      √(compSq (G t) (covIter (G t) k (ricComp (G t))) y) := by
    rw [compSq_eq, tensorNorm]
    refine congrArg Real.sqrt ?_
    have e1 : evalT (flowEval α p) ((flowLeviCivita n).ricIterDeriv k) =
        fun a => covIter (G t) k (ricComp (G t)) a y := funext fun a => flowEval_ricIterDeriv α k p a
    rw [e1]
    rfl
  rw [e] at h0
  have hD : 0 ≤ derivSq (G t) k y := compSq_nonneg (h.isMetricOn t) hy _
  have hR : 0 ≤ compSq (G t) (covIter (G t) k (ricComp (G t))) y :=
    compSq_nonneg (h.isMetricOn t) hy _
  calc compSq (G t) (covIter (G t) k (ricComp (G t))) y
      = √(compSq (G t) (covIter (G t) k (ricComp (G t))) y) ^ 2 := (Real.sq_sqrt hR).symm
    _ ≤ (c * √(derivSq (G t) k y)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
    _ = c ^ 2 * derivSq (G t) k y := by rw [mul_pow, Real.sq_sqrt hD]

end Coord

end Riemannian

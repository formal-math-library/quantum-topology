/-
A Ricci flow in coordinates as Levi-Civita data with a time.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Tensor.FlowBridge
import Canon.Lemmas.Riemannian.Surgery.Harnack.Comparison

/-!
# One flow in coordinates as Levi-Civita data

* `Riemannian.Coord.FlowData.leviCivita`: the data in the algebra of the smooth functions of one
  flow, with the time derivation `FlowData.timeDeriv` and the time `FlowData.time`.
* `Riemannian.Coord.FlowData.scal_eq`: the evolution equation of the scalar curvature there.
-/

open scoped ContDiff Topology
open Set Function TensorCalc Finset

namespace Riemannian

namespace Coord

namespace FlowData

variable {n : ℕ} (α : FlowData n)

/-- The derivation in time. -/
noncomputable def timeDeriv : Derivation ℝ (smoothAlgebra α.dom) (smoothAlgebra α.dom) :=
  dirDeriv α.uniqueDiffOn ((1 : ℝ), (0 : Space n))

/-- The time. -/
noncomputable def time : smoothAlgebra α.dom := smoothFun (fun p => p.1) contDiff_fst.contDiffOn

/-- The Levi-Civita data of one flow. -/
noncomputable def leviCivita : LeviCivita (Fin n) (smoothAlgebra α.dom) where
  d i := dirDeriv α.uniqueDiffOn ((0 : ℝ), vec i)
  g a b := flowGram a b α
  G a b := flowGinv a b α
  Γ i j l := flowGamma i j l α
  d_comm i j f := dirDeriv_comm α.uniqueDiffOn α.subset_closure _ _ f
  g_symm a b := congrFun ((flowLeviCivita n).g_symm a b) α
  g_mul_G a c := by
    have h := congrFun ((flowLeviCivita n).g_mul_G a c) α
    simp only [flowLeviCivita, Finset.sum_apply, Pi.mul_apply, apply_ite (fun f : FlowFun n => f α),
      Pi.one_apply, Pi.zero_apply] at h
    exact h
  Γ_symm i j l := congrFun ((flowLeviCivita n).Γ_symm i j l) α
  compat i a b := by
    have h := congrFun ((flowLeviCivita n).compat i a b) α
    simp only [flowLeviCivita, Finset.sum_apply, Pi.add_apply, Pi.mul_apply] at h
    exact h

variable {α}

theorem leviCivita_R (i j k l : Fin n) :
    α.leviCivita.R i j k l = (flowLeviCivita n).R i j k l α := by
  simp only [LeviCivita.R, leviCivita, flowLeviCivita, Finset.sum_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply]
  rfl

theorem leviCivita_ric (j k : Fin n) : α.leviCivita.ric j k = (flowLeviCivita n).ric j k α := by
  simp only [LeviCivita.ric, leviCivita_R, Finset.sum_apply]

theorem evalAt_g (p : α.dom) (a b : Fin n) :
    evalAt p (α.leviCivita.g a b) = gram (α.G p.1.1) p.1.2 a b := rfl

theorem evalAt_G (p : α.dom) (a b : Fin n) :
    evalAt p (α.leviCivita.G a b) = ginv (α.G p.1.1) a b p.1.2 := rfl

theorem evalAt_Γ (p : α.dom) (i j l : Fin n) :
    evalAt p (α.leviCivita.Γ i j l) = gamma (α.G p.1.1) l i j p.1.2 := rfl

theorem evalAt_R (p : α.dom) (i j k l : Fin n) :
    evalAt p (α.leviCivita.R i j k l) = riem (α.G p.1.1) i j k l p.1.2 := by
  rw [leviCivita_R]
  exact flowEval_R α p i j k l

theorem evalAt_rmLow (p : α.dom) (a : Fin 4 → Fin n) :
    evalAt p (α.leviCivita.rmLow (a 0) (a 1) (a 2) (a 3)) = rmComp (α.G p.1.1) a p.1.2 := by
  simp only [LeviCivita.rmLow, rmComp, map_sum, map_mul, evalAt_R, evalAt_g]

theorem evalAt_ric (p : α.dom) (j k : Fin n) :
    evalAt p (α.leviCivita.ric j k) = ric (α.G p.1.1) j k p.1.2 := by
  rw [leviCivita_ric]
  exact flowEval_ric α p j k

section Values

variable {f : smoothAlgebra α.dom} {F : ℝ → Space n → ℝ}

/-- The space derivations are the partial derivatives. -/
theorem evalAt_d (hF : ∀ q : α.dom, evalAt q f = F q.1.1 q.1.2) (i : Fin n) (p : α.dom) :
    evalAt p (α.leviCivita.d i f) = pd i (F p.1.1) p.1.2 := by
  classical
  have h := flowEval_space (α := α) (f := Pi.single α f) (F := F)
    (fun q => ((congrArg (evalAt q) (Pi.single_eq_same (M := fun β : FlowData n => smoothAlgebra β.dom) α f)) :
      flowEval α q (Pi.single α f) = evalAt q f).trans (hF q)) i p
  rw [← h]
  exact congrArg (fun u => evalAt p (dirDeriv α.uniqueDiffOn ((0 : ℝ), vec i) u))
    (Pi.single_eq_same (M := fun β : FlowData n => smoothAlgebra β.dom) α f).symm

/-- The time derivation is the derivative in time. -/
theorem hasDerivWithinAt_evalAt (hF : ∀ q : α.dom, evalAt q f = F q.1.1 q.1.2) (p : α.dom) :
    HasDerivWithinAt (fun s => F s p.1.2) (evalAt p (α.timeDeriv f)) α.I p.1.1 := by
  classical
  have h := hasDerivWithinAt_flowEval (α := α) (f := Pi.single α f) (F := F)
    (fun q => ((congrArg (evalAt q) (Pi.single_eq_same (M := fun β : FlowData n => smoothAlgebra β.dom) α f)) :
      flowEval α q (Pi.single α f) = evalAt q f).trans (hF q)) p
  have e : flowEval α p (flowDeriv ((1 : ℝ), (0 : Space n)) (Pi.single α f)) =
      evalAt p (α.timeDeriv f) :=
    congrArg (fun u => evalAt p (dirDeriv α.uniqueDiffOn ((1 : ℝ), (0 : Space n)) u))
      (Pi.single_eq_same (M := fun β : FlowData n => smoothAlgebra β.dom) α f)
  rwa [e] at h

end Values

theorem evalAt_scalar (p : α.dom) :
    evalAt p α.leviCivita.scalar = scal (α.G p.1.1) p.1.2 := by
  simp only [LeviCivita.scalar, scal, map_sum, map_mul, evalAt_G, evalAt_ric]

theorem evalAt_lapFun {f : smoothAlgebra α.dom} {F : ℝ → Space n → ℝ}
    (hF : ∀ q : α.dom, evalAt q f = F q.1.1 q.1.2) (p : α.dom) :
    evalAt p (α.leviCivita.lapFun f) = lap (α.G p.1.1) (F p.1.1) p.1.2 := by
  have h1 : ∀ (b : Fin n) (q : α.dom),
      evalAt q (α.leviCivita.d b f) = pd b (F q.1.1) q.1.2 := fun b q => evalAt_d hF b q
  simp only [LeviCivita.lapFun, map_sum, map_mul, map_sub, evalAt_G, evalAt_Γ, h1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [evalAt_d (F := fun t => pd b (F t)) (h1 b)]
  rfl

/-- The data evolve by the flow of Ricci. -/
theorem isFlow : α.leviCivita.IsFlow α.timeDeriv where
  comm _ f := dirDeriv_comm α.uniqueDiffOn α.subset_closure _ _ f
  metric a b := by
    rw [leviCivita_ric]
    exact congrFun ((flowLeviCivita_isFlow n).metric a b) α

theorem evalAt_time (p : α.dom) : evalAt p α.time = p.1.1 := rfl

theorem d_time (i : Fin n) : α.leviCivita.d i α.time = 0 := smoothAlgebra_ext fun p => by
  rw [evalAt_d (F := fun t _ => t) (fun q => rfl), map_zero, pd]
  simp

theorem timeDeriv_time : α.timeDeriv α.time = 1 := smoothAlgebra_ext fun p => by
  rw [map_one]
  exact (α.family.uniqueDiffWithinAt p.2.1).eq_deriv _
    (hasDerivWithinAt_evalAt (F := fun t _ => t) (fun q => rfl) p)
    (hasDerivWithinAt_id _ _)

/-- A flow at positive times has an inverse time. -/
theorem exists_inverse_time (h : ∀ t ∈ α.I, 0 < t) :
    ∃ σ : smoothAlgebra α.dom, α.time * σ = 1 := by
  refine ⟨smoothFun (fun p => p.1⁻¹)
    (contDiff_fst.contDiffOn.inv fun p hp => (h p.1 hp.1).ne'), smoothAlgebra_ext fun p => ?_⟩
  rw [map_mul, map_one]
  exact mul_inv_cancel₀ (h p.1.1 p.2.1).ne'

/-- The square of the norm of the Ricci tensor. -/
theorem evalAt_sum_ricUp (p : α.dom) :
    evalAt p (∑ a, ∑ b, α.leviCivita.ricUp a b * α.leviCivita.ricUp b a) =
      tensorInner (α.G p.1.1) (ric (α.G p.1.1)) (ric (α.G p.1.1)) p.1.2 := by
  symm
  simp only [LeviCivita.ricUp, tensorInner, map_sum, map_mul, evalAt_G, evalAt_ric, sum_mul_sum]
  refine sum_congr rfl fun i _ => ((sum_congr rfl fun j _ => sum_comm).trans sum_comm).trans
    (sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
  rw [ginv_symm (α.isFlowOn.isMetricOn p.1.1) p.1.2 i k,
    ric_symm (α.isFlowOn.isMetricOn p.1.1) p.2.2 k l]
  ring

/-- The evolution equation of the scalar curvature. -/
theorem scal_eq : α.timeDeriv α.leviCivita.scalar = α.leviCivita.lapFun α.leviCivita.scalar +
    2 * ∑ a, ∑ b, α.leviCivita.ricUp a b * α.leviCivita.ricUp b a := smoothAlgebra_ext fun p => by
  have h1 := hasDerivWithinAt_evalAt (F := fun t => scal (α.G t))
    (fun q => evalAt_scalar q) p
  have h2 := α.isFlowOn.hasDerivWithinAt_scal α.ordConnected α.nontrivial p.2.1 p.2.2
  rw [(α.family.uniqueDiffWithinAt p.2.1).eq_deriv _ h1 h2, map_add,
    evalAt_lapFun (F := fun t => scal (α.G t)) fun q => evalAt_scalar q, map_mul, map_ofNat]
  rw [evalAt_sum_ricUp]

end FlowData

end Coord

end Riemannian

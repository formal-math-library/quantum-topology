/-
The inequality of Bernstein for Ricci flows in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.Riemannian.Tensor.Evolution
import Canon.Lemmas.Riemannian.Tensor.SmoothAlgebra

/-!
# Derivatives of the curvature of a Ricci flow in coordinates

All Ricci flows in coordinates of one dimension are read at once in the product of their algebras
of functions smooth in time and space, where they form Levi-Civita data evolving by the flow of
Ricci in the sense of `TensorCalc.LeviCivita.IsFlow`.  So the constants of the abstract
inequalities depend on the dimension and the order alone.

* `Riemannian.Coord.IsFlowOn.contDiffOn_derivSq`: `|∇ᵏRm|²` is smooth in time and space.
* `Riemannian.Coord.exists_heat_derivSq_le`: at every time of a flow, its ends included,
  `(∂ₜ - Δ)|∇ᵏRm|² ≤ -2|∇ᵏ⁺¹Rm|² + c ∑ |∇ⁱRm| |∇ᵏ⁻ⁱRm| |∇ᵏRm|`.
-/

open scoped ContDiff Topology
open Set Function TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- A Ricci flow in coordinates over an interval of times, bundled. -/
structure FlowData (n : ℕ) where
  /-- The metrics. -/
  G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ
  /-- The times. -/
  I : Set ℝ
  /-- The positions. -/
  U : Set (Space n)
  ordConnected : I.OrdConnected
  nontrivial : I.Nontrivial
  isFlowOn : IsFlowOn G I U

namespace FlowData

variable (α : FlowData n)

/-- The times and positions. -/
abbrev dom : Set (ℝ × Space n) := α.I ×ˢ α.U

theorem family : IsMetricFamilyOn α.G α.I α.U :=
  α.isFlowOn.isMetricFamilyOn α.ordConnected α.nontrivial

theorem uniqueDiffOn : UniqueDiffOn ℝ α.dom :=
  uniqueDiffOn_interval_prod α.ordConnected α.nontrivial α.family.isOpen

theorem subset_closure : α.dom ⊆ closure (interior α.dom) :=
  interval_prod_subset_closure_interior α.ordConnected α.nontrivial α.family.isOpen

end FlowData

/-- Functions on all flows at once. -/
abbrev FlowFun (n : ℕ) : Type := ∀ α : FlowData n, smoothAlgebra α.dom

/-- The evaluation at a time and position of one flow. -/
noncomputable def flowEval (α : FlowData n) (p : α.dom) : FlowFun n →ₐ[ℝ] ℝ :=
  (evalAt p).comp (Pi.evalAlgHom ℝ (fun α : FlowData n => smoothAlgebra α.dom) α)

theorem flowFun_ext {f f' : FlowFun n}
    (h : ∀ (α : FlowData n) (p : α.dom), flowEval α p f = flowEval α p f') : f = f' :=
  funext fun α => smoothAlgebra_ext fun p => h α p

/-- A derivation in a direction of time and space, on all flows at once. -/
noncomputable def flowDeriv (v : ℝ × Space n) : Derivation ℝ (FlowFun n) (FlowFun n) :=
  Derivation.mk'
    { toFun := fun f α => dirDeriv α.uniqueDiffOn v (f α)
      map_add' := fun f f' => funext fun α => map_add (dirDeriv α.uniqueDiffOn v) (f α) (f' α)
      map_smul' := fun c f => funext fun α => (dirDeriv α.uniqueDiffOn v).map_smul c (f α) }
    fun f f' => funext fun α => (dirDeriv α.uniqueDiffOn v).leibniz (f α) (f' α)

theorem flowDeriv_comm (v w : ℝ × Space n) (f : FlowFun n) :
    flowDeriv v (flowDeriv w f) = flowDeriv w (flowDeriv v f) :=
  funext fun α => dirDeriv_comm α.uniqueDiffOn α.subset_closure v w (f α)

section Values

variable {α : FlowData n} {f : FlowFun n} {F : ℝ → Space n → ℝ}

/-- A function that agrees on the flow with an element of the algebra is smooth. -/
theorem contDiffOn_of_flowEval (hF : ∀ q : α.dom, flowEval α q f = F q.1.1 q.1.2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) α.dom :=
  (contDiffOn_extendZero (f α)).congr fun p hp => by
    rw [extendZero_of_mem _ hp]
    exact (hF ⟨p, hp⟩).symm

/-- The derivative in a direction of such a function. -/
theorem flowEval_flowDeriv (hF : ∀ q : α.dom, flowEval α q f = F q.1.1 q.1.2) (v : ℝ × Space n)
    (p : α.dom) : flowEval α p (flowDeriv v f) =
      fderivWithin ℝ (fun q : ℝ × Space n => F q.1 q.2) α.dom p v := by
  refine (evalAt_dirDeriv α.uniqueDiffOn v (f α) p).trans ?_
  exact congrArg (fun L : ℝ × Space n →L[ℝ] ℝ => L v) (fderivWithin_congr'
    (fun q hq => (extendZero_of_mem (f α).1 hq).trans (hF ⟨q, hq⟩)) p.2)

/-- The space derivations are the partial derivatives. -/
theorem flowEval_space (hF : ∀ q : α.dom, flowEval α q f = F q.1.1 q.1.2) (i : Fin n)
    (p : α.dom) : flowEval α p (flowDeriv (0, vec i) f) = pd i (F p.1.1) p.1.2 := by
  rw [flowEval_flowDeriv hF]
  exact (pd_eq_fderivWithin α.family.isOpen (contDiffOn_of_flowEval hF) p.2.1 p.2.2 i).symm

/-- The time derivation is the derivative in time. -/
theorem hasDerivWithinAt_flowEval (hF : ∀ q : α.dom, flowEval α q f = F q.1.1 q.1.2)
    (p : α.dom) : HasDerivWithinAt (fun s => F s p.1.2)
      (flowEval α p (flowDeriv (1, 0) f)) α.I p.1.1 := by
  rw [flowEval_flowDeriv hF]
  exact ((contDiffOn_of_flowEval hF).differentiableOn (by simp) _ p.2).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt (f := fun s : ℝ => (s, p.1.2)) p.1.1
      ((hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)) fun _ hs => ⟨hs, p.2.2⟩

end Values

/-- The components of the metric on all flows. -/
noncomputable def flowGram (a b : Fin n) : FlowFun n := fun α =>
  smoothFun (fun p => gram (α.G p.1) p.2 a b) (α.family.contDiffOn_gram a b)

/-- The components of the inverse metric on all flows. -/
noncomputable def flowGinv (a b : Fin n) : FlowFun n := fun α =>
  smoothFun (fun p => ginv (α.G p.1) a b p.2) (α.family.contDiffOn_ginv a b)

/-- The Christoffel symbols on all flows. -/
noncomputable def flowGamma (i j l : Fin n) : FlowFun n := fun α =>
  smoothFun (fun p => gamma (α.G p.1) l i j p.2) (α.family.contDiffOn_gamma l i j)

theorem flowEval_flowGram (α : FlowData n) (p : α.dom) (a b : Fin n) :
    flowEval α p (flowGram a b) = gram (α.G p.1.1) p.1.2 a b := rfl

theorem flowEval_flowGinv (α : FlowData n) (p : α.dom) (a b : Fin n) :
    flowEval α p (flowGinv a b) = ginv (α.G p.1.1) a b p.1.2 := rfl

theorem flowEval_flowGamma (α : FlowData n) (p : α.dom) (i j l : Fin n) :
    flowEval α p (flowGamma i j l) = gamma (α.G p.1.1) l i j p.1.2 := rfl

/-- The Levi-Civita data of all flows at once. -/
noncomputable def flowLeviCivita (n : ℕ) : LeviCivita (Fin n) (FlowFun n) where
  d i := flowDeriv (0, vec i)
  g := flowGram
  G := flowGinv
  Γ := flowGamma
  d_comm i j f := flowDeriv_comm (0, vec i) (0, vec j) f
  g_symm a b := flowFun_ext fun α p => by
    rw [flowEval_flowGram, flowEval_flowGram, gram_symm (α.isFlowOn.isMetricOn _)]
  g_mul_G a c := flowFun_ext fun α p => by
    rw [map_sum, apply_ite (flowEval α p), map_one, map_zero]
    simp only [map_mul, flowEval_flowGram, flowEval_flowGinv]
    exact sum_gram_mul_ginv (α.isFlowOn.isMetricOn _) p.2.2 a c
  Γ_symm i j l := flowFun_ext fun α p => by
    rw [flowEval_flowGamma, flowEval_flowGamma, gamma_symm (α.isFlowOn.isMetricOn _)]
  compat i a b := flowFun_ext fun α p => by
    rw [flowEval_space (F := fun t z => gram (α.G t) z a b) fun q => flowEval_flowGram α q a b]
    simp only [map_sum, map_add, map_mul, flowEval_flowGram, flowEval_flowGamma,
      Finset.sum_add_distrib]
    exact pd_gram (α.isFlowOn.isMetricOn _) p.2.2 i a b

theorem flowEval_Γ (α : FlowData n) (p : α.dom) (i j l : Fin n) :
    flowEval α p ((flowLeviCivita n).Γ i j l) = gamma (α.G p.1.1) l i j p.1.2 := rfl

theorem flowEval_d {α : FlowData n} {f : FlowFun n} {F : ℝ → Space n → ℝ}
    (hF : ∀ q : α.dom, flowEval α q f = F q.1.1 q.1.2) (i : Fin n) (p : α.dom) :
    flowEval α p ((flowLeviCivita n).d i f) = pd i (F p.1.1) p.1.2 := flowEval_space hF i p

theorem flowEval_R (α : FlowData n) (p : α.dom) (i j k l : Fin n) :
    flowEval α p ((flowLeviCivita n).R i j k l) = riem (α.G p.1.1) i j k l p.1.2 := by
  rw [riem_eq (α.isFlowOn.isMetricOn _) p.2.2]
  simp only [LeviCivita.R, flowLeviCivita, map_add, map_sub, map_sum, map_mul,
    flowEval_flowGamma, Finset.sum_sub_distrib]
  rw [flowEval_space (F := fun t => gamma (α.G t) l j k) fun q => flowEval_flowGamma α q j k l,
    flowEval_space (F := fun t => gamma (α.G t) l i k) fun q => flowEval_flowGamma α q i k l]
  ring

theorem flowEval_ric (α : FlowData n) (p : α.dom) (j k : Fin n) :
    flowEval α p ((flowLeviCivita n).ric j k) = ric (α.G p.1.1) j k p.1.2 := by
  simp only [LeviCivita.ric, ric, map_sum, flowEval_R]

/-- The data evolve by the flow of Ricci. -/
theorem flowLeviCivita_isFlow (n : ℕ) :
    (flowLeviCivita n).IsFlow (flowDeriv ((1 : ℝ), (0 : Space n))) where
  comm _ f := flowDeriv_comm _ _ f
  metric a b := flowFun_ext fun α p => by
    have h1 := hasDerivWithinAt_flowEval (F := fun t z => gram (α.G t) z a b)
      (fun q => flowEval_flowGram α q a b) p
    rw [map_neg, map_mul, map_ofNat, flowEval_ric, ← neg_mul]
    exact (α.family.uniqueDiffWithinAt p.2.1).eq_deriv _ h1
      (α.isFlowOn.hasDerivWithinAt _ p.2.1 _ p.2.2 a b)

theorem flowEval_curvDeriv (α : FlowData n) : ∀ (k : ℕ) (p : α.dom) (a : Fin (4 + k) → Fin n),
    flowEval α p ((flowLeviCivita n).curvDeriv k a) =
      covIter (α.G p.1.1) k (rmComp (α.G p.1.1)) a p.1.2
  | 0, p, a => by
    simp only [LeviCivita.curvDeriv, TensorCalc.reindex, LeviCivita.rm, LeviCivita.rmLow, map_sum,
      map_mul, flowEval_R]
    rfl
  | k + 1, p, a => by
    have ih := fun (q : α.dom) b => flowEval_curvDeriv α k q b
    simp only [LeviCivita.curvDeriv, TensorCalc.reindex, LeviCivita.nabla, TensorCalc.cov,
      map_sub, map_sum, map_mul, ih, flowEval_Γ, finSuccEquiv_symm_none, finSuccEquiv_symm_some]
    rw [flowEval_d
      (F := fun t => covIter (α.G t) k (rmComp (α.G t)) fun s => a s.succ) fun q => ih q _]
    rfl

theorem flowEval_curvSq (α : FlowData n) (k : ℕ) (p : α.dom) :
    flowEval α p ((flowLeviCivita n).curvSq k) = derivSq (α.G p.1.1) k p.1.2 := by
  rw [LeviCivita.curvSq, map_inner (flowEval α p)]
  simp only [flowEval_curvDeriv]
  rfl

theorem flowEval_lapFun (α : FlowData n) (p : α.dom) {f : FlowFun n} {F : ℝ → Space n → ℝ}
    (hF : ∀ q : α.dom, flowEval α q f = F q.1.1 q.1.2) :
    flowEval α p ((flowLeviCivita n).lapFun f) = lap (α.G p.1.1) (F p.1.1) p.1.2 := by
  have h1 : ∀ (b : Fin n) (q : α.dom),
      flowEval α q (flowDeriv (0, vec b) f) = pd b (F q.1.1) q.1.2 := fun b q =>
    flowEval_space hF b q
  simp only [LeviCivita.lapFun, flowLeviCivita, map_sum, map_mul, map_sub, flowEval_flowGinv,
    flowEval_flowGamma, h1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [flowEval_space (F := fun t => pd b (F t)) (h1 b)]
  rfl

/-- `|∇ᵏRm|²` of a flow is smooth in time and space together. -/
theorem IsFlowOn.contDiffOn_derivSq {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    {U : Set (Space n)} (h : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => derivSq (G p.1) k p.2) (I ×ˢ U) :=
  contDiffOn_of_flowEval (α := ⟨G, I, U, hI, hI', h⟩) (F := fun t => derivSq (G t) k)
    fun q => flowEval_curvSq ⟨G, I, U, hI, hI', h⟩ k q

/-- The inverse metric at a point is a positive semidefinite matrix. -/
theorem isGram_flowGinv (α : FlowData n) (p : α.dom) :
    IsGram fun a b => flowEval α p ((flowLeviCivita n).G a b) :=
  isGram_of_posSemidef (posDef_gram (α.isFlowOn.isMetricOn _) p.2.2).inv.posSemidef

/-- The inequality of Bernstein: for every order `k` there is a constant, the same for all Ricci
flows of this dimension, such that at every time and position
`(∂ₜ - Δ)|∇ᵏRm|² ≤ -2|∇ᵏ⁺¹Rm|² + c ∑ |∇ⁱRm| |∇ᵏ⁻ⁱRm| |∇ᵏRm|`. -/
theorem exists_heat_derivSq_le (n k : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
      (U : Set (Space n)), IsFlowOn G I U → I.OrdConnected → I.Nontrivial →
      ∀ t ∈ I, ∀ y ∈ U, ∃ f', HasDerivWithinAt (fun s => derivSq (G s) k y) f' I t ∧
        f' - lap (G t) (derivSq (G t) k) y ≤ -2 * derivSq (G t) (k + 1) y +
          c * (∑ i ∈ Finset.range (k + 1), √(derivSq (G t) i y) * √(derivSq (G t) (k - i) y)) *
            √(derivSq (G t) k y) := by
  obtain ⟨c, hc, hb⟩ := (flowLeviCivita_isFlow n).heat_curvSq_le k
  refine ⟨c, hc, fun G I U h hI hI' t ht y hy => ?_⟩
  let α : FlowData n := ⟨G, I, U, hI, hI', h⟩
  let p : α.dom := ⟨(t, y), ht, hy⟩
  refine ⟨_, hasDerivWithinAt_flowEval (F := fun s => derivSq (G s) k)
    (fun q => flowEval_curvSq α k q) p, ?_⟩
  have h0 := hb (flowEval α p) (isGram_flowGinv α p)
  rw [flowEval_lapFun α p (F := fun s => derivSq (G s) k) fun q => flowEval_curvSq α k q] at h0
  simp only [LeviCivita.quadNorm, LeviCivita.curvNorm_eq_sqrt, flowEval_curvSq] at h0
  exact h0

end Coord

end Riemannian

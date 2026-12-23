/-
Graphs of closed one-forms as complex Lagrangians with spin structures.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Cotangent
import Canon.Lemmas.FurtherTheory.SkeinFloer.EmbeddedPair

/-!
# Graphs of closed one-forms

The graph of a closed holomorphic one-form over an open subset of `ℂⁿ` is a complex Lagrangian in
the cotangent bundle.

## Main definitions

* `FurtherTheory.LagrangianFloer.graphOver U α`: the graph of a one-form over an open set.

## Main results

* `FurtherTheory.LagrangianFloer.exists_graphLagrangian`
-/

open Bundle Topology Set Filter Function FurtherTheory.SkeinFloer
open FarTopology.SkeinFloer (IsParametrisation IsLagrangianAt pullbackCoeff)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {U : Set (Coord n)} {α : Coord n → Coord n}

/-- The graph of a one-form over a set, in the cotangent bundle. -/
def graphOver (U : Set (Coord n)) (α : Coord n → Coord n) : Set (Coord n × Coord n) :=
  {x | x.1 ∈ U ∧ x.2 = α x.1}

/-- The parametrisation of a graph, from a point of it. -/
def graphParam (α : Coord n → Coord n) (q u : Coord n) : Coord n × Coord n :=
  (q + u, α (q + u))

/-- The derivative of the parametrisation. -/
theorem fderiv_graphParam {q : Coord n} (hα : AnalyticAt ℂ α q) (u : Coord n) :
    fderiv ℂ (graphParam α q) 0 u = (u, fderiv ℂ α q u) := by
  have h1 : HasFDerivAt (fun u : Coord n => q + u) (ContinuousLinearMap.id ℂ (Coord n)) 0 :=
    (hasFDerivAt_id _).const_add q
  have h2 : HasFDerivAt α (fderiv ℂ α q) (q + 0) := by
    simpa using hα.differentiableAt.hasFDerivAt
  have h := h1.prodMk (h2.comp (0 : Coord n) h1)
  exact congrArg (fun f : Coord n →L[ℂ] Coord n × Coord n => f u) h.fderiv

/-- The graph of a holomorphic one-form over an open set is a submanifold. -/
theorem isParametrisation_graph (hU : IsOpen U) (hα : AnalyticOnNhd ℂ α U) {x : Coord n × Coord n}
    (hx : x ∈ graphOver U α) : IsParametrisation (graphOver U α) x (graphParam α x.1) := by
  have h0 : AnalyticAt ℂ (fun u : Coord n => x.1 + u) 0 := analyticAt_const.add analyticAt_id
  refine ⟨h0.prod (AnalyticAt.comp (f := fun u : Coord n => x.1 + u)
    (by simpa using hα _ hx.1) h0), ?_, fun u v h => ?_, ?_, fun A hA => ?_⟩
  · exact Prod.ext (add_zero _) ((congrArg α (add_zero _)).trans hx.2.symm)
  · rw [fderiv_graphParam (hα _ hx.1), fderiv_graphParam (hα _ hx.1)] at h
    exact congrArg Prod.fst h
  · filter_upwards [(hU.preimage (f := fun u => x.1 + u) (by fun_prop)).mem_nhds
      (by simpa using hx.1)] with u hu using ⟨hu, rfl⟩
  · have h1 : Tendsto (fun y : Coord n × Coord n => y.1 - x.1) (𝓝 x) (𝓝 0) :=
      (continuous_fst.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [nhdsWithin_le_nhds (h1 hA), self_mem_nhdsWithin] with y hy hy'
    have : graphParam α x.1 (y.1 - x.1) = y :=
      Prod.ext (add_sub_cancel _ _) ((congrArg α (add_sub_cancel _ _)).trans hy'.2.symm)
    exact this ▸ hy

/-- The canonical symplectic form vanishes on the graph of a closed one-form. -/
theorem pullbackCoeff_graph_eq_zero {q : Coord n} (hα : AnalyticAt ℂ α q)
    (h : ∀ i j, fderiv ℂ α q (Pi.single i 1) j = fderiv ℂ α q (Pi.single j 1) i)
    (u v : Coord n) : pullbackCoeff (fun _ => Cotangent.bilin n) (graphParam α q) u v 0 = 0 := by
  rw [pullbackCoeff, fderiv_graphParam hα, fderiv_graphParam hα]
  show ∑ i, (fderiv ℂ α q u i * v i - fderiv ℂ α q v i * u i) = 0
  let M : Fin n → Fin n → ℂ := fun i => fderiv ℂ α q (Pi.single i 1)
  have e : ∀ (u : Coord n) j, fderiv ℂ α q u j = ∑ i, u i * M i j := fun u j => by
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    simp [M]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hM : M i k = M k i := h i k
  rw [hM]
  ring

/-- **Lagrangian graphs**: the graph of a closed one-form over an open set is a Lagrangian, with a
spin structure. -/
theorem exists_graphLagrangian (hU : IsOpen U) (hα : AnalyticOnNhd ℂ α U)
    (h : ∀ q ∈ U, ∀ i j, fderiv ℂ α q (Pi.single i 1) j = fderiv ℂ α q (Pi.single j 1) i) :
    ∃ L : SpinLagrangian (Cotangent.isHolomorphicSymplecticForm_form (n := n)),
      L.carrier = graphOver U α := by
  let η : Coord n × Coord n → (Coord n × Coord n) [⋀^Fin n]→ₗ[ℂ] ℂ := fun _ =>
    (coordVolume n).toAlternatingMap.compLinearMap (LinearMap.fst ℂ (Coord n) (Coord n))
  have hη : Continuous fun p : (Coord n × Coord n) × (Fin n → Coord n × Coord n) => η p.1 p.2 :=
    (coordVolume n).cont.comp (f := fun p : (Coord n × Coord n) × (Fin n → Coord n × Coord n) =>
      fun i => (p.2 i).1) (by fun_prop)
  obtain ⟨L, -, hL, -⟩ := exists_spinLagrangian Cotangent.isHolomorphicSymplecticForm_form
    (j := id) .id (β := fun _ => Cotangent.bilin n) (fun x v w => by rw [mfderiv_id]; rfl)
    hη.continuousOn (by simp) fun x hx => ⟨graphParam α x.1, isParametrisation_graph hU hα hx,
      pullbackCoeff_graph_eq_zero (hα _ hx.1) (h _ hx.1), by
        show (Matrix.of fun j => (fderiv ℂ (graphParam α x.1) 0 (Pi.single j 1)).1).det ≠ 0
        simp only [fderiv_graphParam (hα _ hx.1), det_coordVectors]
        exact one_ne_zero⟩
  exact ⟨L, hL⟩

end FurtherTheory.LagrangianFloer

end

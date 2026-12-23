/-
The spectrum of the shifted Hessians.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ShiftedModel
import Canon.Lemmas.InstantonFloer.Closed.HessianGraph

/-!
# The spectrum of the shifted Hessians

The square-integrable pairs of a 0-form and a 1-form are the completion of the smooth ones for the
`L²` product.  The operator `L_A - δ` on smooth pairs has an orthonormal basis of eigenvectors
there, and its adjoint has no further eigenvectors.

## Main results

* `FarTopology.InstantonClosed.exists_eigenBasis_shiftedHessian`: the basis.
* `FarTopology.InstantonClosed.mem_eigenspace_shiftedHessian_of_adjoint`: the eigenvectors of the
  adjoint.
-/

open Set Module UniformSpace Filter InstantonFloer.Closed SpectralFlow
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A : Form M} (δ : ℝ)

/-- **The spectrum of the shifted Hessian**: its eigenvectors, which are smooth, contain an
orthonormal basis of the square-integrable pairs, and a bounded set contains finitely many of the
eigenvalues of the basis. -/
theorem exists_eigenBasis_shiftedHessian (hA : IsConnection A) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (PairFields e))) (u : ι → PairFields e)
      (lam : ι → ℝ), (∀ k, (u k : Completion (PairFields e)) = b k) ∧
        (∀ k, toPair (u k) ∈ eigenspace (shiftedHessian P π δ A) (lam k)) ∧
          ∀ r, {k | |lam k| < r}.Finite := by
  obtain ⟨ι, b, u, lam, hb, hu, hr⟩ :=
    Cylinder.exists_eigenBasis (regularOperator_shiftedEnd P π δ hA)
  refine ⟨ι, b, u, lam, hb, fun k => ?_, fun r => ?_⟩
  · rw [eigenspace_shiftedHessian P π δ hA]
    exact ⟨u k, mem_eigenspace_toPMap_iff.2 (hu k), rfl⟩
  · obtain ⟨F, hF⟩ := hr r
    exact F.finite_toSet.subset fun k hk => by
      by_contra h
      exact (hF k h).not_gt hk

/-- **The adjoint of the shifted Hessian has no further eigenvectors**: every square-integrable
eigenvector of it is a smooth pair and an eigenvector of the shifted Hessian. -/
theorem mem_eigenspace_shiftedHessian_of_adjoint (hA : IsConnection A) {μ : ℝ}
    {x : Completion (PairFields e)}
    (hx : ∀ v w : PairFields e, (toPair v, toPair w) ∈ (shiftedHessian P π δ A).graph →
      ⟪x, (w : Completion (PairFields e))⟫ = μ * ⟪x, (v : Completion (PairFields e))⟫) :
    ∃ v : PairFields e, (v : Completion (PairFields e)) = x ∧
      toPair v ∈ eigenspace (shiftedHessian P π δ A) μ := by
  have hT := regularOperator_shiftedEnd P π δ hA
  set T := shiftedEnd P π δ hA
  have h₁ (v : PairFields e) :
      ⟪x, ((T v - μ • v : PairFields e) : Completion (PairFields e))⟫ = 0 := by
    rw [Completion.coe_sub, Completion.coe_smul, inner_sub_right, inner_smul_right, sub_eq_zero]
    exact hx v (T v) ((mem_graph_shiftedHessian_iff P π δ hA _ _).2
      ⟨isSmoothPair_toPair v, toPair_shiftedEnd P π δ hA v⟩)
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (Completion.denseRange_coe x)
  choose u hu using hy
  obtain rfl : (fun n => (u n : Completion (PairFields e))) = y := funext hu
  have hc : CauchySeq u := (Completion.isUniformInducing_coe (PairFields e)).cauchy_map_iff.1 (by
    rw [Filter.map_map]
    exact hyx.cauchySeq)
  obtain ⟨v, hv⟩ := hT.exists_tendsto μ u hc fun w => by
    have h := hyx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ((T w - μ • w : PairFields e) :
      Completion (PairFields e))))
    simpa only [h₁ w, Completion.inner_coe] using h
  obtain rfl : (v : Completion (PairFields e)) = x :=
    tendsto_nhds_unique ((Completion.continuous_coe _).continuousAt.tendsto.comp hv) hyx
  refine ⟨v, rfl, ?_⟩
  rw [eigenspace_shiftedHessian P π δ hA]
  refine ⟨v, mem_eigenspace_toPMap_iff.2 (sub_eq_zero.1 (ext_inner_right ℝ fun w => ?_)), rfl⟩
  have h := h₁ w
  rw [Completion.inner_coe, inner_sub_right, inner_smul_right, ← hT.isSymmetric] at h
  rw [inner_sub_left, inner_smul_left, inner_zero_left]
  exact h

end FarTopology.InstantonClosed

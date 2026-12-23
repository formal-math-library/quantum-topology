/-
A null vector of the Ricci tensor at the last time splits a kappa solution locally at all times.
-/
import Canon.Lemmas.Port.Manifold.LocalHomeomorphPullback
import Canon.Lemmas.Port.Manifold.PeripheralRigid.SurfaceTree
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.Port.Topology.UniversalCover
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Splitting
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CoverSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Potential
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.FlowSplitting

/-!
# Local potentials of a kappa solution with a null vector

Where the Ricci tensor of a three-dimensional kappa solution has a null vector at the time zero,
the parallel unit field of the strong maximum principle is one for all times, and its dual form is
locally the differential of a potential.  On the universal cover the potentials continue to one.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_isPotentialAt`: the local potentials.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_cover_potential`: the cover with a potential.
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.KappaSolutions

open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **Local potentials.** A null vector of the Ricci tensor at the time zero gives near each point
a potential of all slices. -/
theorem IsKappaSolution.exists_isPotentialAt (h : IsKappaSolution κ g) {z : M}
    {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0) (hwnull : ricciTensor (g 0) z w w = 0) (x : M) :
    ∃ φ : M → ℝ, IsPotentialAt (fun t : Iic (0 : ℝ) => g t) φ x := by
  have h0 : ∀ t ∈ Iic (0 : ℝ), ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      0 ≤ ricciTensor (g t) x v v := fun t ht => (h.nonneg t ht).ricciTensor_nonneg
  have hR : ∀ t ∈ Iic (0 : ℝ), t ≤ 0 → ∀ x, 0 < Global.scal (g t) x := fun t _ ht x => by
    obtain ⟨y, hy⟩ := h.scal_pos (t - 1) (by linarith)
    exact h.flow.scal_pos_of_scal_pos (fun s hs => (h.nonneg s hs).scal_nonneg)
      (show t - 1 ∈ Iic (0 : ℝ) by simp only [mem_Iic]; linarith) hy ht (by linarith) x
  have hs : Iic (0 : ℝ) ∈ 𝓝 (-1 : ℝ) := Iic_mem_nhds (by norm_num)
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hflow := h.flow.isFlowOn_chart he
  have hy : e x ∈ e.target := e.map_source hxe
  obtain ⟨V, ξ, hVo, hyV, hVe, hξ, hfield⟩ := Coord.exists_parallel_unit_field hflow
    h.flow.ordConnected h.flow.nontrivial
    (fun r hr z hz => h.flow.posSemidef_ricMatrix h0 he hr hz) hs
    (fun z hz => h.flow.exists_null_ricMatrix h0 self_mem_Iic hw hwnull (by simp) (by norm_num) he
      hz)
    hy (by
      have := hR (-1) (by simp) (by norm_num) x
      rw [Global.scal_eq (g (-1)) he hxe] at this
      exact this.ne')
  have hall : ∀ t ≤ (0 : ℝ), ∀ y ∈ V, _ := fun t ht y hy =>
    h.flow.parallel_null_field_of_le h0 self_mem_Iic hw hwnull hR hs (by norm_num) he hVo hVe hξ
      (t₀ := -1) (by simp) (by norm_num) (fun q hq => (hfield q hq).1)
      (fun q hq => (hfield q hq).2.1) (t := t) ht ht hy
  set X : Space 3 → Space 3 := fun y => ∑ j, ξ j y • Coord.vec j
  have hX : ContDiffOn ℝ ∞ X V := ContDiffOn.sum fun j _ => (hξ j).smul contDiffOn_const
  set G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := fun t => chartMetric (g t).inner e
  have hG : ∀ t, IsMetricOn (G t) V := fun t =>
    { isMetricOn_chartMetric (g t) he with
      isOpen := hVo
      contDiffOn := (isMetricOn_chartMetric (g t) he).contDiffOn.mono hVe
      pos := fun q hq => (isMetricOn_chartMetric (g t) he).pos q (hVe hq) }
  have hpar : ∀ t ≤ (0 : ℝ), ∀ y ∈ V, ∀ u,
      fderiv ℝ X y u + christoffel (G t) y u (X y) = 0 := fun t ht y hy u =>
    Coord.parallel_of_components
      (fun j => Coord.differentiableAt_of_contDiffOn hVo (hξ j) hy) (hall t ht y hy).2.2.2 u
  have hXg : ∀ t y (p : Fin 3), G t y (X y) (Coord.vec p) =
      ∑ j, Coord.gram (G t) y p j * ξ j y := fun t y p => by
    simp only [X, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Coord.gram,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(isMetricOn_chartMetric (g t) he).symm y (Coord.vec p) (Coord.vec j), mul_comm]
  obtain ⟨r, hr, hrV, f, hf, hdf⟩ := (hG (-1)).exists_potential_of_parallel hX
    (hpar (-1) (by norm_num)) hyV
  have hdual : ∀ t ≤ (0 : ℝ), ∀ y ∈ Metric.ball (e x) r, ∀ v, G t y (X y) v = fderiv ℝ f y v :=
    fun t ht y hy v => by
      rw [hdf y hy]
      refine congrArg (fun L : Space 3 →L[ℝ] ℝ => L v) ?_
      ext v'
      have hexp : ∀ B : Space 3 →L[ℝ] ℝ, B v' = ∑ p, v' p * B (Coord.vec p) := fun B => by
        conv_lhs => rw [← Coord.sum_smul_vec v', map_sum]
        simp only [map_smul, smul_eq_mul]
      rw [hexp, hexp (G (-1) y (X y))]
      simp only [hXg, G, (hall t ht y (hrV hy)).2.2.1]
  have hball : ∀ t, IsMetricOn (G t) (Metric.ball (e x) r) := fun t =>
    { hG t with
      isOpen := Metric.isOpen_ball
      contDiffOn := (hG t).contDiffOn.mono hrV
      pos := fun q hq => (hG t).pos q (hrV hq) }
  refine ⟨f ∘ e, ?_⟩
  have := isPotentialAt_of_chart (g := fun t : Iic (0 : ℝ) => g t) he Metric.isOpen_ball
    (hrV.trans hVe) hf (fun t y hy => ⟨fun u v => (hball t).hess_eq_zero_of_parallel hf hy
      ((hX.contDiffAt (hVo.mem_nhds (hrV hy))).differentiableAt (by simp))
      (hdual t t.2) (hpar t t.2 y (hrV hy)) u v, X y, ?_, hdual t t.2 y hy⟩)
    (Metric.mem_ball_self hr)
  · rwa [e.left_inv hxe] at this
  · rw [show G t y (X y) (X y) = ∑ j, ∑ k, Coord.gram (G t) y j k * (ξ j y * ξ k y) by
      rw [Coord.apply_eq_sum_gram]
      simp [X, Coord.vec, Pi.single_apply, mul_comm]]
    exact (hall t t.2 y (hrV hy)).1

/-- **The cover with a potential.** If moreover the solution is on a manifold of `Type`, its pull
back to a simply connected covering has a parallel potential. -/
theorem IsKappaSolution.exists_cover_potential {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (h : IsKappaSolution κ g) {z : M} {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g 0) z w w = 0) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ConnectedSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (_ : MeasurableSpace N) (_ : BorelSpace N)
      (gN : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : N => TangentSpace (𝓡 3) x)) (p : N → M) (φ : N → ℝ),
      Surjective p ∧ (∀ t, IsPullbackMetric (g t) (gN t) p) ∧ IsKappaSolution κ gN ∧
      IsParallelPotential gN φ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨N, _, p, hp, hs, hsc, hlpc⟩ := Port.exists_simplyConnected_covering
    (Port.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := M))
  obtain ⟨_, _, hpd⟩ := hp.isLocalHomeomorph.exists_isManifold_pullback' (I := 𝓡 3)
  have : T2Space N := Port.t2Space_of_isCoveringMap hp
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  obtain ⟨gN, hN, hpull⟩ := h.exists_cover hpd hp hs
  obtain ⟨z', rfl⟩ := hs z
  obtain ⟨w', rfl⟩ := ((hpd z').mfderivToContinuousLinearEquiv (by simp)).surjective w
  have hw' : w' ≠ 0 := fun h0 => hw (by rw [h0]; simp)
  have hnull : ricciTensor (gN 0) z' w' w' = 0 := by
    rw [(hpull 0).ricciTensor_eq]
    exact hwnull
  have hscal : ∀ x, Global.scal (gN 0) x ≠ 0 := fun x => by
    obtain ⟨y, hy⟩ := hN.scal_pos (-1) (by norm_num)
    exact (hN.flow.scal_pos_of_scal_pos (fun s hs => (hN.nonneg s hs).scal_nonneg)
      (by simp) hy self_mem_Iic (by norm_num) x).ne'
  obtain ⟨φ, hφ⟩ := exists_forall_isPotentialAt (g := fun t : Iic (0 : ℝ) => gN t)
    (i := ⟨0, self_mem_Iic⟩) hscal fun x => hN.exists_isPotentialAt hw' hnull x
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, gN, p, φ, hs, hpull, hN,
    isParallelPotential_of_forall_isPotentialAt hφ⟩

end Riemannian.KappaSolutions

/-
Small Ricci curvature along a pointed limit.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature

/-!
# Small Ricci curvature along a pointed limit

* `Riemannian.IsPointedLimit.eventually_exists_ricciTensor_lt`: if on a compact set every point of
  the limit has a direction with `Ric < c g`, so have eventually the points corresponding to them.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **A direction of small Ricci curvature on a compact set is inherited.** -/
theorem IsPointedLimit.eventually_exists_ricciTensor_lt (hF : IsPointedLimit l g x h p F)
    {K : Set H} (hK : IsCompact K) {c : ℝ}
    (hlt : ∀ y ∈ K, ∃ v : TangentSpace (𝓡 n) y, ricciTensor h y v v < c * h.inner y v v) :
    ∀ᶠ i in l, ∀ y ∈ K, ∃ v : TangentSpace (𝓡 n) (F i y),
      ricciTensor (g i) (F i y) v v < c * (g i).inner (F i y) v v := by
  refine hK.induction_on
    (p := fun S => ∀ᶠ i in l, ∀ u ∈ S, ∃ v : TangentSpace (𝓡 n) (F i u),
      ricciTensor (g i) (F i u) v v < c * (g i).inner (F i u) v v)
    (Eventually.of_forall fun _ u hu => absurd hu (notMem_empty u))
    (fun s t hst ht => ht.mono fun i hi u hu => hi u (hst hu))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' u hu
      exact hu.elim (hi u) (hi' u)) fun y hy => ?_
  obtain ⟨v, hv⟩ := hlt y hy
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_chart y
  set e := chartAt (Space n) y
  have he : e ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hys : y ∈ e.source := mem_chart_source _ y
  have hm := isMetricOn_of_subset (isMetricOn_chartMetric h he) hWo hWt
  choose V hV hyV hfV hgV hd using fun j k =>
    Coord.tendstoNear_ric (hev.mono fun i hi => hi.1) hm hyW (hF.tendstoNear y) j k
  obtain ⟨Vm, hVm, hyVm, -, hgm, hdm⟩ := hF.tendstoNear y
  -- the direction, read in the chart
  let a : Space n := mfderiv (𝓡 n) (𝓡 n) e y v
  let q : (Fin n → Fin n → ℝ) × (Space n →L[ℝ] Space n →L[ℝ] ℝ) → ℝ :=
    fun d => (∑ j, ∑ k, a j * a k * d.1 j k) - c * d.2 a a
  have hq : Continuous q := by fun_prop
  let r : Space n → (Fin n → Fin n → ℝ) × (Space n →L[ℝ] Space n →L[ℝ] ℝ) :=
    fun z => (fun j k => Coord.ric (chartMetric h.inner e) j k z, chartMetric h.inner e z)
  have h0 : q (r (e y)) < 0 := by
    rw [ricciTensor_eq_ricci h he hys, ← chartMetric_apply_mfderiv h he hys v v] at hv
    show (∑ j, ∑ k, a j * a k * Coord.ric (chartMetric h.inner e) j k (e y)) -
      c * chartMetric h.inner e (e y) a a < 0
    rw [← Coord.ricci_eq_sum_ric hm hyW]
    exact sub_neg.2 hv
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    (hq.continuousAt.eventually_lt_const h0 : ∀ᶠ d in 𝓝 (r (e y)), q d < 0)
  have hr : ContinuousAt r (e y) :=
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      ((hgV j k).contDiffAt ((hV j k).mem_nhds (hyV j k))).continuousAt).prodMk
      (hgm.contDiffAt (hVm.mem_nhds hyVm)).continuousAt
  obtain ⟨Z, hZ, hZo, hyZ⟩ := eventually_nhds_iff.1 ((Metric.tendsto_nhds.1 hr (η / 2)
    (half_pos hη)).and ((hWo.eventually_mem hyW).and ((hVm.eventually_mem hyVm).and
    (eventually_all.2 fun j => eventually_all.2 fun k => (hV j k).eventually_mem (hyV j k)))))
  refine ⟨e.source ∩ e ⁻¹' Z, mem_nhdsWithin_of_mem_nhds
    ((e.isOpen_inter_preimage hZo).mem_nhds ⟨hys, hyZ⟩), ?_⟩
  filter_upwards [hev, (hdm 0).eventually_norm_sub_lt (half_pos hη), eventually_all.2 fun j =>
    eventually_all.2 fun k => (hd j k 0).eventually_norm_sub_lt (half_pos hη)] with i hi him hi'
    u hu
  obtain ⟨hz1, hzW, hzVm, hzV⟩ := hZ _ hu.2
  set z := e u
  have hzu : e.symm z = u := e.left_inv hu.1
  set c' := chartAt (Space n) (F i u)
  have hc' : c' ∈ atlas (Space n) (M i) := chart_mem_atlas _ _
  have hus : F i u ∈ c'.source := mem_chart_source _ _
  have hw : F i (e.symm z) ∈ c'.source := by rwa [hzu]
  obtain ⟨hτ, hp⟩ := hi.2 z hzW c' hc' hw
  set τ := c' ∘ F i ∘ e.symm
  have hτz : τ z = c' (F i u) := congrArg (fun b => c' (F i b)) hzu
  obtain ⟨w, hwv⟩ := ((mdifferentiable_of_mem_atlas (I := 𝓡 n) hc').mfderiv_bijective hus).2
    (fderiv ℝ τ z a)
  refine ⟨w, ?_⟩
  have h1 := hball (a := (fun j k => Coord.ric (chartMetric (comapForm (F i) (g i)) e) j k z,
    chartMetric (comapForm (F i) (g i)) e z)) ?_
  · simp only [mem_ofPred_eq, q, sub_neg] at h1
    rw [← Coord.ricci_eq_sum_ric hi.1 hzW, hp.self_of_nhds a a,
      ← ricci_pullback hi.1 (isMetricOn_chartMetric (g i) hc') hzW (c'.map_source hw)
      (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp] at h1
    rw [ricciTensor_eq_ricci (g i) hc' hus, ← chartMetric_apply_mfderiv (g i) hc' hus w w]
    show ricci (chartMetric (g i).inner c') (c' (F i u)) _ _ <
      c * chartMetric (g i).inner c' (c' (F i u)) _ _
    rw [hwv, ← hτz]
    exact h1
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ (r z) _) ?_
    have h2 : dist ((fun j k => Coord.ric (chartMetric (comapForm (F i) (g i)) e) j k z,
        chartMetric (comapForm (F i) (g i)) e z) : (Fin n → Fin n → ℝ) × _) (r z) < η / 2 := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨(dist_pi_lt_iff (half_pos hη)).2 fun j => (dist_pi_lt_iff (half_pos hη)).2 fun k =>
        ?_, ?_⟩
      · rw [Real.dist_eq]
        simpa [Real.norm_eq_abs] using hi' j k z (hzV j k)
      · rw [dist_eq_norm]
        exact him z hzVm
    linarith [h2, hz1]

end Riemannian

end

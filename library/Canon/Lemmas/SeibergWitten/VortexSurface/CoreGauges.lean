/-
A gauge transformation is the exponential of an imaginary function on a closed set which disjoint
convex charts cover.
-/
import Canon.MonopoleFloer.Configuration
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gauge transformations over disjoint convex charts

Over a convex chart a gauge transformation has a continuous logarithm, which is smooth, since the
exponential is a local diffeomorphism.  The logarithms over disjoint charts are one function, and a
cutoff extends it from a closed set in the union of the charts to the whole manifold.

## Main result

* `MonopoleFloer.exists_exp_mul_eq_one`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace MonopoleFloer

/-- **A gauge transformation is undone** by a smooth real phase on a closed set which disjoint
charts with convex sources cover. -/
theorem exists_exp_mul_eq_one {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {ι : Type*}
    {F : ι → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) Y}
    (hF : ∀ i, Convex ℝ (F i).source)
    (hd : Pairwise fun i j => Disjoint (F i).target (F j).target) {K : Set Y} (hK : IsClosed K)
    (hKF : K ⊆ ⋃ i, (F i).target) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ y ∈ K, Complex.exp (f y * Complex.I) * g y = 1 := by
  have hg0 (y : Y) : g y ≠ 0 := norm_ne_zero_iff.1 ((hg.2 y).trans_ne one_ne_zero)
  have hlog (i : ι) : ∃ θ : EuclideanSpace ℝ (Fin 3) → ℂ, ContinuousOn θ (F i).source ∧
      ∀ x ∈ (F i).source, Complex.exp (θ x) = g (F i x) := by
    obtain h | h := (F i).source.eq_empty_or_nonempty
    · exact ⟨0, by simp [h]⟩
    have := (hF i).contractibleSpace h
    exact Complex.exists_continuousOn_eqOn_exp_comp (U := (F i).source) (g := g ∘ F i)
      (SimplyConnectedSpace.ofContractible (F i).source) (F i).open_source
      (hg.1.continuous.comp_continuousOn (F i).continuousOn) (by rintro ⟨x, -, hx⟩; exact hg0 _ hx)
  choose θ hθ hθg using hlog
  classical
  let φ (y : Y) : ℂ := if h : ∃ i, y ∈ (F i).target then θ h.choose ((F h.choose).symm y) else 0
  have hφ {i : ι} {y : Y} (hy : y ∈ (F i).target) : φ y = θ i ((F i).symm y) := by
    have h : ∃ i, y ∈ (F i).target := ⟨i, hy⟩
    have h1 : h.choose = i := by
      by_contra h1
      exact (hd h1).notMem_of_mem_left h.choose_spec hy
    simp only [φ, dif_pos h, h1]
  have hφg {y : Y} (hy : y ∈ ⋃ i, (F i).target) : Complex.exp (φ y) = g y := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [hφ hi, hθg i _ ((F i).map_target hi), (F i).right_inv hi]
  have hφs {y : Y} (hy : y ∈ ⋃ i, (F i).target) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).im) y := by
    have hφc : ContinuousAt φ y := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      refine (((hθ i).continuousAt ((F i).open_source.mem_nhds ((F i).map_target hi))).comp
        ((F i).continuousAt_symm hi)).congr ?_
      filter_upwards [(F i).open_target.mem_nhds hi] with z hz using (hφ hz).symm
    have h1 : (fun z => (φ z).im) =ᶠ[𝓝 y]
        fun z => (φ y + Complex.log (g z / g y)).im := by
      filter_upwards [(isOpen_iUnion fun i => (F i).open_target).mem_nhds hy,
        hφc.eventually (Metric.ball_mem_nhds (φ y) Real.pi_pos)] with z hz hz1
      have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz1))
      rw [← hφg hz, ← hφg hy, ← Complex.exp_sub, Complex.log_exp h2.1 h2.2.le, add_sub_cancel]
    have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => φ y + Complex.log (w / g y)) (g y) :=
      contDiffAt_const.add ((Complex.contDiffAt_log (by simp [hg0 y])).comp (g y)
        (contDiffAt_id.div_const _))
    exact (ContDiffAt.comp_contMDiffAt (Complex.imCLM.contDiff.contDiffAt.comp _
      (h2.restrict_scalars ℝ)) (hg.1 y)).congr_of_eventuallyEq h1
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (isOpen_iUnion fun i => (F i).open_target).isClosed_compl hK
    (disjoint_compl_left_iff_subset.2 hKF)
  refine ⟨fun y => -(χ y * (φ y).im), fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ ⋃ i, (F i).target
    · exact (χ.contMDiff.contMDiffAt.mul (hφs hy)).neg
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hy)] with z hz
      rw [hz, zero_mul, neg_zero]
  · have h1 : (φ y).re = 0 := by
      have h2 := congrArg norm (hφg (hKF hy))
      rwa [Complex.norm_exp, hg.2, Real.exp_eq_one_iff] at h2
    have h2 : φ y = (φ y).im * Complex.I := by
      apply Complex.ext <;> simp [h1]
    beta_reduce
    rw [hχ1.self_of_nhdsSet y hy, one_mul, ← hφg (hKF hy), ← Complex.exp_add]
    nth_rw 2 [h2]
    simp

end MonopoleFloer

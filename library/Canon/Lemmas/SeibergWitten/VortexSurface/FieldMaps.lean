/-
Fields that are linear in the values of functions on a strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.TestMaps
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Fields that are linear in the values of functions

A field that depends linearly on the values of a function on a strip is a bounded operator on the
square integrable functions, if its norm in mean square is bounded by that of the function. The
bound is needed for smooth functions only, and the operator is known at the continuous ones.

## Main results

* `SeibergWitten.VortexSurface.exists_fieldMap`
-/

open Filter FloerAnalysis MeasureTheory SeibergWitten.DiscSurface Set
open FurtherProofs.InstantonKnot (SquarePaths)
open scoped Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {d : ℕ} {α β : ℝ} {W : Fin d → Set ℂ}

variable (W) in
/-- The smooth functions on the plane whose components have compact supports in the sets `W j`. -/
private def planeTests : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin d)) where
  carrier := {a | ∀ j, IsPlaneTest (W j) fun z => a z j}
  add_mem' {a b} ha hb j := ⟨(ha j).contDiff.add (hb j).contDiff,
    (ha j).hasCompactSupport.add (hb j).hasCompactSupport,
    (tsupport_add _ _).trans (union_subset (ha j).tsupport_subset (hb j).tsupport_subset)⟩
  zero_mem' j := ⟨contDiff_const, .zero, by simp [tsupport]⟩
  smul_mem' c a ha j := ⟨(ha j).contDiff.const_smul c,
    (ha j).hasCompactSupport.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) _).trans (ha j).tsupport_subset⟩

/-- Functions whose components are smooth with compact supports. -/
theorem continuous_of_isPlaneTest {a : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : ∀ j, IsPlaneTest (W j) fun z => a z j) : Continuous a ∧ HasCompactSupport a := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (ha j).contDiff.continuous), ?_⟩
  refine .of_support_subset_isCompact (isCompact_iUnion fun j => (ha j).hasCompactSupport)
    fun z hz => ?_
  by_contra! h
  exact hz (PiLp.ext fun j => image_eq_zero_of_notMem_tsupport (f := fun z => a z j) fun h1 =>
    h (mem_iUnion.2 ⟨j, h1⟩))

/-- Continuous functions are limits of smooth functions with the same supports. -/
private theorem exists_seq_planeTests {c : ℂ → EuclideanSpace ℂ (Fin d)} (hc : Continuous c)
    (hcc : HasCompactSupport c) (hW : ∀ j, tsupport (fun z => c z j) ⊆ W j) :
    ∃ a : ℕ → ℂ → EuclideanSpace ℂ (Fin d), (∀ n, a n ∈ planeTests W) ∧
      (∀ n z, ‖a n z - c z‖ ^ 2 ≤ d) ∧ (∀ n z, c z = 0 → a n z = 0) ∧
        ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (c z)) := by
  have h1 (n : ℕ) (j : Fin d) := Continuous.exists_contDiff_approx (f := fun z => c z j)
    (ε := fun _ => 1 / ((n : ℝ) + 1)) ⊤ (by fun_prop) continuous_const fun _ => by positivity
  choose b hb hbc hbs using h1
  refine ⟨fun n z => .toLp 2 fun j => b n j z, fun n j => ⟨hb n j, hcc.mono fun z hz h0 =>
    hbs n j hz (by simp [h0]), (closure_mono (hbs n j)).trans (hW j)⟩, fun n z => ?_,
      fun n z hz => PiLp.ext fun j => ?_, fun z => ?_⟩
  · rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => pow_le_one₀ (norm_nonneg _)
      ((dist_eq_norm _ _).symm.trans_le ((hbc n j z).le.trans ?_))).trans_eq (by simp)
    exact div_le_one_of_le₀ (by simp) (by positivity)
  · by_contra h
    exact hbs n j h (by simp [hz])
  · exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun j =>
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hbc n j z).le) tendsto_one_div_add_atTop_nhds_zero_nat))

/-- Functions whose components have supports in the strip. -/
theorem eq_zero_of_notMem_strip {a : ℂ → EuclideanSpace ℂ (Fin d)}
    (hW : ∀ j, W j ⊆ {z | z.re ∈ Icc α β}) (h : ∀ j, tsupport (fun z => a z j) ⊆ W j) (z : ℂ)
    (hz : z.re ∉ Icc α β) : a z = 0 :=
  PiLp.ext fun j => image_eq_zero_of_notMem_tsupport (f := fun z => a z j)
    fun h1 => hz (hW j (h j h1))

/-- **Fields that are linear in the values of functions on the strip** are bounded operators on
paths, if their norms in mean square are bounded by those of the functions. -/
theorem exists_fieldMap {A F : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hW : ∀ j, W j ⊆ {z | z.re ∈ Icc α β}) {T : A → EuclideanSpace ℂ (Fin d) →ₗ[ℝ] F} {p : A → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ a : ℂ → EuclideanSpace ℂ (Fin d),
      (∀ j, IsPlaneTest (W j) fun z => a z j) → MemLp (fun x => T x (a (p x))) 2 μ ∧
        ∫ x, ‖T x (a (p x))‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ z, ‖a z‖ ^ 2) :
    ∃ N : SquarePaths (IntervalFunctions d α β) →L[ℝ] Lp F 2 μ, (∀ x, ‖N x‖ ≤ C * ‖x‖) ∧
      ∀ (c : ℂ → EuclideanSpace ℂ (Fin d)) x, Continuous c → HasCompactSupport c →
        (∀ j, tsupport (fun z => c z j) ⊆ W j) → IsPlanePath c x →
          N x =ᵐ[μ] fun x => T x (c (p x)) := by
  have := FiniteDimensional.complete ℝ F
  obtain ⟨e, he⟩ := exists_pathMap (α := α) (β := β) (M := planeTests W) fun a ha =>
    continuous_of_isPlaneTest ha
  let P : planeTests W →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun a => (h a a.2).1.toLp
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => map_add (T x) _ _)
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => map_smul (T x) _ _) }
  have hP (a : planeTests W) : P a =ᵐ[μ] fun x => T x ((a : ℂ → EuclideanSpace ℂ (Fin d)) (p x)) :=
    (h a a.2).1.coeFn_toLp
  obtain ⟨N, hN, hNe⟩ := e.exists_clm_apply_eq P hC fun a => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, (he a).norm_sq_eq_integral (continuous_of_isPlaneTest a.2).1
      (eq_zero_of_notMem_strip hW fun j => (a.2 j).tsupport_subset)]
    refine le_of_eq_of_le ?_ (h a a.2).2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hP a] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  refine ⟨N, hN, fun c x hc hcc hcW hx => ?_⟩
  obtain ⟨a, ha, had, ha0, hac⟩ := exists_seq_planeTests hc hcc hcW
  have h1 : Tendsto (fun n => e ⟨a n, ha n⟩) atTop (𝓝 x) := by
    have h2 (n : ℕ) : ‖e ⟨a n, ha n⟩ - x‖ = √(∫ z, ‖a n z - c z‖ ^ 2) := by
      have h3 := (he ⟨a n, ha n⟩).add_smul hx 1 (-1)
      rw [one_smul, one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
      refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg _ (h3.norm_sq_eq_integral
        ((continuous_of_isPlaneTest (ha n)).1.sub hc) fun z hz => ?_))
      have h5 := eq_zero_of_notMem_strip hW hcW z hz
      exact (congrArg₂ _ (ha0 n z h5) h5).trans (sub_zero _)
    have h3 : Tendsto (fun n => ∫ z, ‖a n z - c z‖ ^ 2) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence ((tsupport c).indicator fun _ => (d : ℝ))
        (fun n => (((continuous_of_isPlaneTest (ha n)).1.sub hc).norm.pow 2).aestronglyMeasurable)
        ((integrable_indicator_iff (isClosed_tsupport c).measurableSet).2
          (integrableOn_const hcc.isCompact.measure_lt_top.ne)) (fun n => .of_forall fun z => ?_)
        (.of_forall fun z => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hz : z ∈ tsupport c
        · rw [indicator_of_mem hz]
          exact had n z
        · have h5 := image_eq_zero_of_notMem_tsupport hz
          rw [indicator_of_notMem hz, h5, ha0 n z h5]
          simp
      · simpa using ((hac z).sub_const (c z)).norm.pow 2
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa [h2] using h3.sqrt
  have h2 : Tendsto (fun n => P ⟨a n, ha n⟩) atTop (𝓝 (N x)) := by
    simpa only [Function.comp_def, hNe] using (N.continuous.tendsto x).comp h1
  obtain ⟨k, hk, hk'⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  filter_upwards [hk', ae_all_iff.2 fun n => hP ⟨a n, ha n⟩] with x h3 h4
  refine tendsto_nhds_unique h3 ?_
  simp only [h4]
  exact ((T x).continuous_of_finiteDimensional.tendsto _).comp ((hac _).comp hk.tendsto_atTop)

end SeibergWitten.VortexSurface

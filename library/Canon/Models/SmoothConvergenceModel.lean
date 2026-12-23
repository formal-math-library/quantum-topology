/-
Smooth convergence of maps between normed spaces, for examples.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Smooth convergence into a normed space

For a target that is a normed space the chart is the identity, so `Manifold.TendstoSmoothlyOn`
is locally uniform convergence of all derivatives.  A family of maps that is jointly smooth in a
parameter and the variable depends continuously on the parameter in this sense.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology

namespace Manifold

variable {ι : Type*} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Into a normed space smooth convergence is locally uniform convergence of all derivatives of
maps smooth near each point. -/
theorem tendstoSmoothlyOn_model_iff {f : ι → V → W} {g : V → W} {p : Filter ι} {S : Set V} :
    TendstoSmoothlyOn 𝓘(ℝ, W) f g p S ↔ ContDiffOn ℝ ∞ g S ∧
      ∀ z₀ ∈ S, ∃ K ∈ 𝓝[S] z₀, K ⊆ S ∧
        (∀ᶠ i in p, ∀ z ∈ K, ContDiffWithinAt ℝ ∞ (f i) S z) ∧
        ∀ k : ℕ, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (f i) S)
          (iteratedFDerivWithin ℝ k g S) p K := by
  simp only [TendstoSmoothlyOn, contMDiffOn_iff_contDiffOn, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, mem_univ, true_and, PartialEquiv.refl_coe, Function.id_comp,
    contMDiffWithinAt_iff_contDiffWithinAt, implies_true]

/-- The derivatives within a set of the partial map at `b` of a jointly smooth map are the
restrictions of its derivatives to the second factor. -/
theorem iteratedFDerivWithin_partial {F : P × V → W} {b : P} {z : V} {S : Set V}
    (hS : UniqueDiffOn ℝ S) (hF : ContDiffAt ℝ ∞ F (b, z)) (hz : z ∈ S) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun y => F (b, y)) S z =
      (iteratedFDeriv ℝ k F (b, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P V) := by
  have hpart : ContDiffAt ℝ k (fun y => F (b, y)) z :=
    (hF.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS hpart hz]
  set G : P × V → W := fun x => F ((b, 0) + x) with hG
  have hGat : ContDiffAt ℝ k G (0, z) := by
    have : ContDiffAt ℝ ∞ F ((b, (0 : V)) + (0, z)) := by simpa using hF
    exact (this.comp (0, z) (contDiffAt_const.add contDiffAt_id)).of_le
      (by exact_mod_cast le_top)
  obtain ⟨U, hU, hzU, hGU⟩ : ∃ U : Set (P × V), IsOpen U ∧ ((0 : P), z) ∈ U ∧
      ContDiffOn ℝ k G U := by
    obtain ⟨U, hU, hzU, hGU⟩ := (hGat.contDiffWithinAt (s := univ)).contDiffOn' le_rfl (by simp)
    exact ⟨U, hU, hzU, by simpa using hGU⟩
  have hpre : IsOpen (ContinuousLinearMap.inr ℝ P V ⁻¹' U) :=
    hU.preimage (ContinuousLinearMap.inr ℝ P V).continuous
  have hz' : z ∈ ContinuousLinearMap.inr ℝ P V ⁻¹' U := by simpa using hzU
  have h := (ContinuousLinearMap.inr ℝ P V).iteratedFDerivWithin_comp_right hGU
    hU.uniqueDiffOn hpre.uniqueDiffOn hz' le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hpre hz', iteratedFDerivWithin_of_isOpen k hU
    (by simpa using hzU)] at h
  have e : (fun y => F (b, y)) = G ∘ ContinuousLinearMap.inr ℝ P V := by
    funext y; simp [hG]
  rw [e, h, hG, iteratedFDeriv_comp_add_left]
  simp

/-- A family `F (b, ·)` that is jointly smooth converges smoothly when its parameter does. -/
theorem tendstoSmoothlyOn_of_contDiffOn [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
    {F : P × V → W} {U : Set (P × V)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {a : ι → P} {a₀ : P} {p : Filter ι} (ha : Tendsto a p (𝓝 a₀)) {S : Set V}
    (hS : UniqueDiffOn ℝ S) (hSU : ∀ z ∈ S, (a₀, z) ∈ U) :
    TendstoSmoothlyOn 𝓘(ℝ, W) (fun i z => F (a i, z)) (fun z => F (a₀, z)) p S := by
  rw [tendstoSmoothlyOn_model_iff]
  have hat : ∀ x ∈ U, ContDiffAt ℝ ∞ F x := fun x hx => hF.contDiffAt (hU.mem_nhds hx)
  have hsm : ∀ b : P, ∀ z ∈ S, (b, z) ∈ U → ContDiffWithinAt ℝ ∞ (fun y => F (b, y)) S z :=
    fun b z _ h => ((hat _ h).comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  refine ⟨fun z hz => hsm a₀ z hz (hSU z hz), fun z₀ hz₀ => ?_⟩
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hSU z₀ hz₀))
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine ⟨S ∩ closedBall z₀ r, inter_mem_nhdsWithin _ (closedBall_mem_nhds z₀ hr),
    inter_subset_left, ?_, fun k => ?_⟩
  · filter_upwards [ha.eventually (closedBall_mem_nhds a₀ hr)] with i hi z hz
    exact hsm (a i) z hz.1 (hrU (by
      simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at hi ⊢
      exact ⟨hi, hz.2⟩))
  · set B : Set (P × V) := closedBall (a₀, z₀) r
    have hcont : ContinuousOn (fun x => (iteratedFDeriv ℝ k F x).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P V)) B := by
      have h1 : ContinuousOn (iteratedFDerivWithin ℝ k F U) U :=
        hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn
      have h2 : ContinuousOn (iteratedFDeriv ℝ k F) B :=
        (h1.congr fun x hx => (iteratedFDerivWithin_of_isOpen k hU hx).symm).mono hrU
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := W)
        fun _ : Fin k => ContinuousLinearMap.inr ℝ P V).continuous.comp_continuousOn h2
    have huc := (isCompact_closedBall (a₀, z₀) r).uniformContinuousOn_of_continuous hcont
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [ha.eventually (closedBall_mem_nhds a₀ hr),
      ha.eventually (ball_mem_nhds a₀ hδ)] with i hi hi' z hz
    have hm : (a i, z) ∈ B ∧ (a₀, z) ∈ B := by
      simp only [B, mem_closedBall, Prod.dist_eq, max_le_iff, dist_self] at hi ⊢
      exact ⟨⟨hi, hz.2⟩, hr.le, hz.2⟩
    rw [iteratedFDerivWithin_partial hS (hat _ (hrU hm.2)) hz.1 k,
      iteratedFDerivWithin_partial hS (hat _ (hrU hm.1)) hz.1 k]
    refine hd _ hm.2 _ hm.1 ?_
    simpa [Prod.dist_eq, dist_comm] using hi'

/-- Into a normed space smooth convergence only sees the eventual values on the set. -/
theorem tendstoSmoothlyOn_congr_eventually {f f' : ι → V → W} {g g' : V → W} {p : Filter ι}
    {S : Set V} (h : TendstoSmoothlyOn 𝓘(ℝ, W) f g p S) (hf : ∀ᶠ i in p, EqOn (f' i) (f i) S)
    (hg : EqOn g' g S) : TendstoSmoothlyOn 𝓘(ℝ, W) f' g' p S := by
  rw [tendstoSmoothlyOn_model_iff] at h ⊢
  refine ⟨h.1.congr hg, fun z₀ hz₀ => ?_⟩
  obtain ⟨K, hK, hKS, hev, hu⟩ := h.2 z₀ hz₀
  refine ⟨K, hK, hKS, ?_, fun k => ?_⟩
  · filter_upwards [hev, hf] with i hi he z hz
    exact (hi z hz).congr he (he (hKS hz))
  · refine ((hu k).congr ?_).congr_right fun z hz =>
      (iteratedFDerivWithin_congr hg (hKS hz) k).symm
    filter_upwards [hf] with i hi z hz
    exact (iteratedFDerivWithin_congr hi (hKS hz) k).symm

/-- Into a normed space smooth convergence is uniform on every compact part of the set. -/
theorem tendstoUniformlyOn_of_isCompact {f : ι → V → W} {g : V → W} {p : Filter ι} {S C : Set V}
    (h : TendstoSmoothlyOn 𝓘(ℝ, W) f g p S) (hC : IsCompact C) (hCS : C ⊆ S) :
    TendstoUniformlyOn f g p C := by
  rw [tendstoSmoothlyOn_model_iff] at h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hC.induction_on (p := fun s => ∀ᶠ i in p, ∀ z ∈ s, dist (g z) (f i z) < ε)
    (.of_forall fun _ _ h => h.elim) (fun s t hst ht => ht.mono fun i hi z hz => hi z (hst hz))
    (fun s t hs ht => (hs.and ht).mono fun i hi z hz => hz.elim (hi.1 z) (hi.2 z))
    fun z₀ hz₀ => ?_
  obtain ⟨K, hK, -, -, hu⟩ := h.2 z₀ (hCS hz₀)
  refine ⟨K, nhdsWithin_mono z₀ hCS hK, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hu 0) ε hε] with i hi z hz
  have := hi z hz
  rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, LinearIsometryEquiv.dist_map] at this
  exact this

end Manifold

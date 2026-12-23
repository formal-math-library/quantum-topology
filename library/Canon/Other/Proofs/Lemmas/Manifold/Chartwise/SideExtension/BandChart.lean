import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Band charts

An annulus embedded in a regular level of a smooth function is, after shrinking, the middle of a
chart from the product of an annulus with an interval, in which the function is the height.

## Main results

* `Canon.Chartwise.exists_bandChart`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- An annulus smoothly embedded in a regular level `h = 0` is, after shrinking, the middle of a
chart of the product of an annulus with an interval in which `h` is the height. -/
theorem exists_bandChart {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {a : ℂ → N} {r R r' R' : ℝ}
    (hr : r < r') (hR : R' < R)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a {z | ‖z‖ ∈ Ioo r R})
    (hinj : InjOn a {z | ‖z‖ ∈ Ioo r R})
    (hleft : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a z) ∧ ∀ᶠ v in 𝓝 z, P (a v) = v)
    (ha0 : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → h (a z) = 0) :
    ∃ δ > (0 : ℝ), ∃ β : OpenPartialHomeomorph (ℂ × ℝ) N,
      β.source = {p | ‖p.1‖ ∈ Ioo r' R' ∧ |p.2| < δ} ∧
      (∀ z : ℂ, ‖z‖ ∈ Ioo r' R' → β (z, 0) = a z) ∧ (∀ p ∈ β.source, h (β p) = p.2) ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ β β.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ β.symm β.target := by
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo r R}
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  set B : Set ℂ := {z | ‖z‖ ∈ Icc r' R'}
  have hB : IsCompact B := (isCompact_closedBall (0 : ℂ) R').of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hBA : B ⊆ A := fun z hz => Icc_subset_Ioo hr hR hz
  obtain ⟨Φ, X, δ₀, Ω, hc, hCΩ, -, hδ₀⟩ := exists_isFlowCollar isOpen_univ hh.contMDiffOn
    (hB.image_of_continuousOn (ha.continuousOn.mono hBA)) (subset_univ _)
    (by rintro _ ⟨z, hz, rfl⟩; exact hreg _ (ha0 z (hBA hz)))
    (by rintro _ ⟨z, hz, rfl⟩; exact ha0 z (hBA hz))
  have hBΩ : ∀ z ∈ B, a z ∈ Ω := fun z hz => hCΩ (mem_image_of_mem a hz)
  let f : ℂ × ℝ → N := fun p => Φ p.2 (a p.1)
  have hU : IsOpen {p : ℂ × ℝ | p.1 ∈ A} := hA.preimage continuous_fst
  have hf : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f {p | p.1 ∈ A} :=
    hc.contMDiff_flow.comp_contMDiffOn
      ((contDiff_snd.contMDiff.contMDiffOn).prodMk
        (ha.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp))
  obtain ⟨β₀, hKβ, -, hβf, hβs, hβs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := f)
    (hB.prod (isCompact_singleton (x := (0 : ℝ)))) hU (fun p hp => hBA hp.1) hf
    (fun p hp q hq hpq => by
      obtain ⟨hp, hp0 : p.2 = 0⟩ := hp
      obtain ⟨hq, hq0 : q.2 = 0⟩ := hq
      simp only [f, hp0, hq0, hc.zero] at hpq
      exact Prod.ext (hinj (hBA hp) (hBA hq) hpq) (hp0.trans hq0.symm))
    fun p hp => by
      obtain ⟨hp, hp0 : p.2 = 0⟩ := hp
      obtain ⟨P, hP, hPa⟩ := hleft p.1 (hBA hp)
      have hfp : f p = a p.1 := by simp [f, hp0, hc.zero]
      have hproj : collarProjection h Φ (a p.1) = a p.1 :=
        hc.projection_self (ha0 _ (hBA hp))
      refine ⟨fun y => (P (collarProjection h Φ y), h y), ?_, ?_⟩
      · rw [hfp]
        refine ContMDiffAt.prodMk_space ?_ hh.contMDiffAt
        refine ContMDiffAt.comp (a p.1) ?_
          (hc.contMDiffOn_projection.contMDiffAt (hc.isOpen.mem_nhds (hBΩ _ hp)))
        rwa [hproj]
      · have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, a q.1 ∈ Ω :=
          (((ha.continuousOn.continuousAt (hA.mem_nhds (hBA hp))).comp
            continuous_fst.continuousAt).eventually_mem (hc.isOpen.mem_nhds (hBΩ _ hp)))
        have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, |q.2| < δ₀ :=
          (continuous_snd.abs.tendsto p).eventually_lt_const (by rw [hp0, abs_zero]; exact hδ₀)
        filter_upwards [h1, h2, (continuous_fst.tendsto p).eventually hPa,
          (continuous_fst.tendsto p).eventually_mem (hA.mem_nhds (hBA hp))] with q hq1 hq2 hq3 hq4
        obtain ⟨-, h4, h5⟩ := hc.flow_mem hq1 (ha0 _ hq4) hq2
        exact Prod.ext (by simp only [f, h5, hq3]) h4
  obtain ⟨δ₁, hδ₁, hsub⟩ : ∃ δ₁ > (0 : ℝ), ∀ z ∈ B, ∀ t, |t| < δ₁ → (z, t) ∈ β₀.source := by
    obtain ⟨δ₁, hδ₁, h⟩ := Metric.eventually_nhds_iff.1
      (hB.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t z => (z, t) ∈ β₀.source) fun z hz =>
        ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), z)).eventually_mem
          (β₀.open_source.mem_nhds (hKβ ⟨hz, rfl⟩)))
    exact ⟨δ₁, hδ₁, fun z hz t ht => h (by simpa [Real.dist_eq] using ht) z hz⟩
  set δ := min δ₀ δ₁
  set s : Set (ℂ × ℝ) := {p | ‖p.1‖ ∈ Ioo r' R' ∧ |p.2| < δ}
  have hs : IsOpen s := (isOpen_Ioo.preimage continuous_fst.norm).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have hsrc : β₀.source ∩ s = s := inter_eq_right.2 fun p hp =>
    hsub p.1 (Ioo_subset_Icc_self hp.1) p.2 (hp.2.trans_le (min_le_right _ _))
  refine ⟨δ, lt_min hδ₀ hδ₁, β₀.restrOpen s hs, hsrc, fun z hz => ?_, fun p hp => ?_,
    hβs.mono inter_subset_left, hβs'.mono inter_subset_left⟩
  · change β₀ (z, 0) = a z
    rw [hβf]
    exact hc.zero _
  · change h (β₀ p) = p.2
    have hp' : p ∈ s := hsrc.subset hp
    have hB' : p.1 ∈ B := Ioo_subset_Icc_self hp'.1
    rw [hβf]
    exact (hc.flow_mem (hBΩ _ hB') (ha0 _ (hBA hB'))
      (hp'.2.trans_le (min_le_left _ _))).2.1

end Canon.Chartwise

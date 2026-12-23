/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Fibred.ChartFacts

/-!
# Pushing a band off itself in a fibre chart

Let `f` be a smooth map of the plane into a manifold with a fibre chart `ψ`, of period `1` in
the first variable, and let `ν` be a smooth field of vectors of `ℝ³` of period `1` along the core
`s ↦ f (s, 0)` which vanishes near the parameters whose core point is not in the image of the
chart.  The map `g (s, t) = ψ (ψ⁻¹ (f (s, κ t)) + κ t • ν s)`, where `κ` is a smooth clamp of the
transversal variable, so small that `f (s, κ t)` lies in the image of the chart for all `s` in
the support of `ν`, and `g (s, t) = f (s, κ t)` where `ν s = 0`, is smooth, of period `1`, has
the core of `f`, and its transversal derivative along the core, read in the chart, is that of
`f` plus `ν`.

## Main results

* `Skein.KRel.exists_chartPush`: the push of a band in a fibre chart.
* `Skein.KRel.mfderiv_eq_mfderiv_fibreChart`: the differential of a map of the plane at a point
  sent into the image of a fibre chart, through the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The closed support of a map of the line of period `1` is carried to itself by the integer
translations. -/
theorem mem_tsupport_sub_intCast {V : Type*} [Zero V] {ν : ℝ → V}
    (hνper : ∀ s, ν (s + 1) = ν s) {s : ℝ} (hs : s ∈ tsupport ν) (k : ℤ) :
    s - k ∈ tsupport ν := by
  have hper : Function.Periodic ν 1 := hνper
  have h1 : (fun x : ℝ => x - k) ⁻¹' support ν = support ν := by
    ext x
    have := hper.sub_int_mul_eq (x := x) k
    rw [mul_one] at this
    simp only [mem_preimage, mem_support, this]
  have h2 := (Homeomorph.subRight (k : ℝ)).preimage_closure (support ν)
  have h3 : ⇑(Homeomorph.subRight (k : ℝ)) = fun x : ℝ => x - k := rfl
  rw [h3, h1] at h2
  have h4 : s ∈ (fun x : ℝ => x - k) ⁻¹' closure (support ν) := by
    rw [h2]
    exact hs
  exact h4

/-- A smooth map of the plane of period `1` in the first variable which sends the points `(s, 0)`
with `s` in a closed set of period `1` into an open set sends there the points `(s, t)` with
`|t| ≤ δ`, for some `δ > 0`. -/
theorem exists_pos_forall_mem_of_periodic {f : ℝ × ℝ → M} (hf : Continuous f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) {A : Set ℝ} (hA : IsClosed A)
    (hAper : ∀ s ∈ A, ∀ k : ℤ, s - k ∈ A) {O : Set M} (hO : IsOpen O)
    (hAO : ∀ s ∈ A, f (s, 0) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ A, ∀ t : ℝ, |t| ≤ δ → f (s, t) ∈ O := by
  have hK : IsCompact (A ∩ Icc (0 : ℝ) 1) := isCompact_Icc.inter_left hA
  have hsub : (A ∩ Icc (0 : ℝ) 1) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' O := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_singleton_iff] at ht
    simp only at ht
    subst ht
    exact hAO s hs.1
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hO.preimage hf) hsub
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ε / 2, by positivity, fun s hs t ht => ?_⟩
  have h1 : f (s, t) = f (s - ⌊s⌋, t) := by
    have hp : Function.Periodic (fun x => f (x, t)) 1 := fun x => hper x t
    have := hp.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at this
    exact this.symm
  rw [h1]
  have h2 : s - ⌊s⌋ ∈ A ∩ Icc (0 : ℝ) 1 :=
    ⟨hAper s hs ⌊s⌋, by
      rw [Int.self_sub_floor]
      exact ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩
  have h3 : t ∈ v := by
    apply hεv
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  exact huv (mk_mem_prod (hKu h2) h3)

/-- **Pushing a band off itself in a fibre chart.**  Let `f` be a smooth map of the plane of
period `1` in the first variable, `ψ` a fibre chart and `ν` a smooth field of vectors of `ℝ³` of
period `1` along the core `s ↦ f (s, 0)`, which vanishes near the parameters whose core point is
not in the image of the chart.  Then there is a smooth map `g` of period `1` with the same core
whose transversal derivative along the core, read in the chart, is that of `f` plus `ν`, and
which agrees with `f` near the core points outside the image of the chart. -/
theorem exists_chartPush {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : Fibred.IsFibreChart o p e ψ)
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t))
    {ν : ℝ → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν) (hνper : ∀ s, ν (s + 1) = ν s)
    (hsupp : ∀ s ∈ tsupport ν, f (s, 0) ∈ range ψ) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s t, g (s + 1, t) = g (s, t)) ∧
      (∀ s, g (s, 0) = f (s, 0)) ∧
      (∀ s, f (s, 0) ∈ range ψ →
        fderiv ℝ (fun q => Fibred.fibreInv ψ (g q)) (s, 0) (1, 0) =
          fderiv ℝ (fun q => Fibred.fibreInv ψ (f q)) (s, 0) (1, 0) ∧
        fderiv ℝ (fun q => Fibred.fibreInv ψ (g q)) (s, 0) (0, 1) =
          fderiv ℝ (fun q => Fibred.fibreInv ψ (f q)) (s, 0) (0, 1) + ν s) ∧
      ∀ s, f (s, 0) ∉ range ψ → g =ᶠ[𝓝 (s, 0)] f := by
  classical
  obtain ⟨δ, hδ, hδf⟩ := exists_pos_forall_mem_of_periodic hf.continuous hper
    (isClosed_tsupport ν) (fun s hs k => mem_tsupport_sub_intCast hνper hs k) hψ.isOpen_range hsupp
  -- the clamp
  let κ : ℝ → ℝ := fun t => δ * bandClamp (t / δ)
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.mul (contDiff_bandClamp.comp (contDiff_id.div_const δ))
  have hκδ : ∀ t, |κ t| ≤ δ := fun t => by
    show |δ * bandClamp (t / δ)| ≤ δ
    rw [abs_mul, abs_of_pos hδ]
    calc δ * |bandClamp (t / δ)| ≤ δ * 1 :=
          mul_le_mul_of_nonneg_left (abs_bandClamp_le _) hδ.le
      _ = δ := mul_one δ
  have hκ0 : κ 0 = 0 := by
    show δ * bandClamp (0 / δ) = 0
    rw [zero_div, bandClamp_zero, mul_zero]
  have hκid : ∀ᶠ t in 𝓝 (0 : ℝ), κ t = t := by
    have h1 : Metric.ball (0 : ℝ) (δ / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [h1] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    show δ * bandClamp (t / δ) = t
    rw [bandClamp_of_abs_le, mul_div_cancel₀ _ hδ.ne']
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    linarith
  have hin : ∀ s ∈ tsupport ν, ∀ t, f (s, κ t) ∈ range ψ := fun s hs t => hδf s hs _ (hκδ t)
  -- the reparametrisation of the plane by the clamp
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, κ q.2) :=
    (contDiff_fst.prodMk (hκ.comp contDiff_snd)).contMDiff
  have hfκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => f (q.1, κ q.2) := hf.comp hφ
  let g : ℝ × ℝ → M := fun q =>
    if ν q.1 = 0 then f (q.1, κ q.2)
    else ψ (Fibred.fibreInv ψ (f (q.1, κ q.2)) + κ q.2 • ν q.1)
  have hgψ : ∀ q : ℝ × ℝ, f (q.1, κ q.2) ∈ range ψ →
      g q = ψ (Fibred.fibreInv ψ (f (q.1, κ q.2)) + κ q.2 • ν q.1) := by
    intro q hq
    by_cases h0 : ν q.1 = 0
    · show (if ν q.1 = 0 then f (q.1, κ q.2)
        else ψ (Fibred.fibreInv ψ (f (q.1, κ q.2)) + κ q.2 • ν q.1)) = _
      rw [if_pos h0, h0, smul_zero, add_zero, hψ.apply_fibreInv hq]
    · show (if ν q.1 = 0 then f (q.1, κ q.2)
        else ψ (Fibred.fibreInv ψ (f (q.1, κ q.2)) + κ q.2 • ν q.1)) = _
      rw [if_neg h0]
  have hg0 : ∀ q : ℝ × ℝ, ν q.1 = 0 → g q = f (q.1, κ q.2) := fun q h0 => if_pos h0
  have hopen : IsOpen {q : ℝ × ℝ | f (q.1, κ q.2) ∈ range ψ} :=
    hψ.isOpen_range.preimage hfκ.continuous
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro q₀
    by_cases hs : q₀.1 ∈ tsupport ν
    · have hq₀ : f (q₀.1, κ q₀.2) ∈ range ψ := hin _ hs _
      have hinner : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun q : ℝ × ℝ => Fibred.fibreInv ψ (f (q.1, κ q.2)) + κ q.2 • ν q.1) q₀ := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
            (fun q : ℝ × ℝ => Fibred.fibreInv ψ (f (q.1, κ q.2))) q₀ :=
          (hψ.contMDiffAt_fibreInv hq₀).comp q₀ hfκ.contMDiffAt
        have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => κ q.2 • ν q.1 :=
          (hκ.comp contDiff_snd).smul (hν.comp contDiff_fst)
        exact h1.add h2.contMDiff.contMDiffAt
      have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun q : ℝ × ℝ => ψ (Fibred.fibreInv ψ (f (q.1, κ q.2)) + κ q.2 • ν q.1)) q₀ :=
        hψ.contMDiff.contMDiffAt.comp q₀ hinner
      refine hG.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hq₀] with q hq
      exact hgψ q hq
    · have h0 : ν =ᶠ[𝓝 q₀.1] 0 := notMem_tsupport_iff_eventuallyEq.1 hs
      refine hfκ.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually h0] with q hq
      exact hg0 q hq
  · -- periodicity
    intro s t
    show (if ν (s + 1) = 0 then f (s + 1, κ t)
      else ψ (Fibred.fibreInv ψ (f (s + 1, κ t)) + κ t • ν (s + 1))) =
      if ν s = 0 then f (s, κ t) else ψ (Fibred.fibreInv ψ (f (s, κ t)) + κ t • ν s)
    rw [hνper, hper]
  · -- the core
    intro s
    by_cases h0 : ν s = 0
    · rw [hg0 (s, 0) h0, hκ0]
    · have hs : s ∈ tsupport ν := subset_tsupport ν h0
      have h1 := hgψ (s, 0) (hin s hs 0)
      simp only [hκ0, zero_smul, add_zero] at h1
      rw [h1, hψ.apply_fibreInv (hsupp s hs)]
  · -- the derivatives at the core, read in the chart
    intro s hs
    have hev : (fun q : ℝ × ℝ => Fibred.fibreInv ψ (g q)) =ᶠ[𝓝 (s, 0)]
        fun q : ℝ × ℝ => Fibred.fibreInv ψ (f q) + q.2 • ν q.1 := by
      have hc : Filter.Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 (0 : ℝ)) :=
        continuous_snd.continuousAt
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), κ q.2 = q.2 := hc.eventually hκid
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), f q ∈ range ψ :=
        hf.continuous.continuousAt.eventually (hψ.isOpen_range.mem_nhds hs)
      filter_upwards [h1, h2] with q hq1 hq2
      have hq3 : f (q.1, κ q.2) ∈ range ψ := by rw [hq1]; exact hq2
      show Fibred.fibreInv ψ (g q) = Fibred.fibreInv ψ (f q) + q.2 • ν q.1
      rw [hgψ q hq3, hψ.fibreInv_apply, hq1]
    have hd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (f q)) (s, 0) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun q : ℝ × ℝ => Fibred.fibreInv ψ (f q)) (s, 0) :=
        (hψ.contMDiffAt_fibreInv hs).comp (s, 0) hf.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
    have hd2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 • ν q.1)
        ((0 : ℝ) • (fderiv ℝ ν s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ν s)) (s, 0) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
        hasFDerivAt_snd
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => ν q.1)
          ((fderiv ℝ ν s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) :=
        ((hν.differentiable (by simp) s).hasFDerivAt).comp (s, 0) hasFDerivAt_fst
      exact h1.smul h2
    have hsum : fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (g q)) (s, 0) =
        fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (f q)) (s, 0) +
          ((0 : ℝ) • (fderiv ℝ ν s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ν s)) := by
      rw [hev.fderiv_eq]
      exact (hd1.hasFDerivAt.add hd2).fderiv
    rw [hsum]
    constructor
    · simp
    · simp
  · -- off the chart
    intro s hs
    have hs' : s ∉ tsupport ν := fun h => hs (hsupp s h)
    have h0 : ν =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.1 hs'
    have hc : Filter.Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 (0 : ℝ)) :=
      continuous_snd.continuousAt
    have hc' : Filter.Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 s) :=
      continuous_fst.continuousAt
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), κ q.2 = q.2 := hc.eventually hκid
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), ν q.1 = 0 := hc'.eventually h0
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hg0 q hq2, hq1]

/-- **The differential read in a fibre chart.**  At a point which a smooth map of the plane
sends into the image of a fibre chart, its differential is the differential of the chart applied
to the derivative of the map read in the chart. -/
theorem mfderiv_eq_mfderiv_fibreChart {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : Fibred.IsFibreChart o p e ψ)
    {g : ℝ × ℝ → M} {q : ℝ × ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g q) (hq : g q ∈ range ψ)
    (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I g q w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Fibred.fibreInv ψ (g q))
        (fderiv ℝ (fun x => Fibred.fibreInv ψ (g x)) q w) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : ℝ × ℝ => Fibred.fibreInv ψ (g x)) q :=
    (hψ.contMDiffAt_fibreInv hq).comp q hg
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : ℝ × ℝ => Fibred.fibreInv ψ (g x)) q := h1.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Fibred.fibreInv ψ (g q)) :=
    hψ.contMDiff.mdifferentiable (by simp) _
  have hev : g =ᶠ[𝓝 q] ψ ∘ fun x : ℝ × ℝ => Fibred.fibreInv ψ (g x) := by
    filter_upwards [hg.continuousAt.eventually (hψ.isOpen_range.mem_nhds hq)] with x hx
    exact (hψ.apply_fibreInv hx).symm
  rw [hev.mfderiv_eq, mfderiv_comp q h3 h2, mfderiv_eq_fderiv]
  rfl

end Skein.KRel

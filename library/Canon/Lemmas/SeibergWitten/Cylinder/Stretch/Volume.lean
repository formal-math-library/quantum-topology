/-
Functions of the arclength on a stretched collar and their integrals.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.Manifold.FrameVolumeFinite

/-!
# The volume along a stretched neck

A function of the arclength which vanishes outside the neck extends by zero to the manifold.  As
the last field has no divergence on the collar, the integral of such an extension is a fixed
multiple, the area of the cross section, of the integral of the function, whatever the profile.
So the volume of the stretched manifold grows like the length of the neck, and cut-off functions
along the neck have integrals and Laplacians bounded independently of it.

## Main definitions

* `SeibergWitten.Cylinder.neckFunction`: the extension by zero of a function of the arclength.

## Main results

* `SeibergWitten.Cylinder.IsCollar.exists_integral_neckFunction`: the integrals.
* `SeibergWitten.Cylinder.IsCollar.frameDeriv_neckFunction`: the derivatives.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory intervalIntegral

noncomputable section

namespace SeibergWitten.Cylinder

/-- A function which vanishes outside the neck, read in the coordinate, vanishes outside
`[-1/2, 1/2]`. -/
theorem comp_arcLength_eq_zero {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {f : ℝ → ℝ}
    (hf : ∀ s, s ∉ Icc (arcLength ρ (-(1 / 2))) (arcLength ρ (1 / 2)) → f s = 0)
    {t : ℝ} (ht : t ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : f (arcLength ρ t) = 0 :=
  hf _ fun h => ht ⟨(strictMono_arcLength hρ).le_iff_le.1 h.1,
    (strictMono_arcLength hρ).le_iff_le.1 h.2⟩

/-- A function vanishing outside an interval has derivative zero outside it. -/
theorem deriv_eq_zero_of_notMem_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s, s ∉ Icc a b → f s = 0) {s : ℝ} (hs : s ∉ Icc a b) : deriv f s = 0 := by
  have h : f =ᶠ[𝓝 s] fun _ => 0 := Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hs) hf
  rw [h.deriv_eq, deriv_const]

/-- A function vanishing outside `[-1/2, 1/2]` of integral zero is the derivative of another. -/
theorem exists_hasDerivAt_vanishing {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → h t = 0)
    (hzero : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), h t = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → G t = 0) ∧
      ∀ t, HasDerivAt G (h t) t := by
  set G : ℝ → ℝ := fun t => ∫ s in (-(1 / 2) : ℝ)..t, h s with hG
  have hGd : ∀ t, HasDerivAt G (h t) t := fun t =>
    integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      hh.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuous.continuousAt
  refine ⟨G, contDiff_infty_iff_deriv.2 ⟨fun t => (hGd t).differentiableAt, ?_⟩,
    fun t ht => ?_, hGd⟩
  · rw [funext fun t => (hGd t).deriv]
    exact hh
  have hz : ∀ a, t = a ∨ (a < -(1 / 2) ∨ 1 / 2 < a) → h a = 0 := fun a ha => hh0 a (by
    rcases ha with rfl | ha
    · exact ht
    · exact fun hI => by rcases ha with ha | ha <;> linarith [hI.1, hI.2])
  simp only [hG]
  rcases not_and_or.1 ht with hlt | hlt
  · rw [integral_symm, neg_eq_zero]
    refine intervalIntegral.integral_zero_ae
      ((Measure.ae_ne volume (-(1 / 2) : ℝ)).mono fun s hne hs => ?_)
    rw [uIoc_of_le (le_of_not_ge hlt)] at hs
    exact hz s (Or.inr (Or.inl (hs.2.lt_of_ne hne)))
  · rw [← integral_add_adjacent_intervals (hh.continuous.intervalIntegrable _ (1 / 2))
      (hh.continuous.intervalIntegrable _ _), hzero, zero_add]
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le (le_of_not_ge hlt)] at hs
    exact hz s (Or.inr (Or.inr hs.1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- **A function of the arclength**, extended by zero off the collar. -/
def neckFunction (U : Set M) (τ : M → ℝ) (ρ : ℝ → ℝ) (f : ℝ → ℝ) : M → ℝ :=
  U.indicator fun x => f (arcLength ρ (τ x))

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

/-- A function of the coordinate which vanishes outside `[-1/2, 1/2]` is zero near the points
off the collar. -/
theorem eventually_indicator_eq_zero {g : ℝ → ℝ}
    (hg : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0) {x : M} (hx : x ∉ U) :
    ∀ᶠ y in 𝓝 x, U.indicator (fun y => g (τ y)) y = 0 := by
  filter_upwards [hU.isClosed_core.isOpen_compl.mem_nhds (fun h => hx h.1)] with y hy
  by_cases h : y ∈ U
  · rw [indicator_of_mem h]
    exact hg _ fun ht => hy ⟨h, ht⟩
  · exact indicator_of_notMem h _

/-- The extension by zero is smooth. -/
theorem contMDiff_indicator {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0) :
    ContMDiff I 𝓘(ℝ) ∞ (U.indicator fun x => g (τ x)) := fun x => by
  by_cases hx : x ∈ U
  · refine ((hg.contMDiff (τ x)).comp x
      (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hU.isOpen.mem_nhds hx] with y hy
    rw [indicator_of_mem hy]
    rfl
  · exact contMDiffAt_const.congr_of_eventuallyEq (hU.eventually_indicator_eq_zero hg0 hx)

/-- The derivatives of the extension by zero. -/
theorem frameDeriv_indicator {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0) (i : Fin 3) (x : M) :
    frameDeriv e i (U.indicator fun x => g (τ x)) x =
      (Pi.single 2 1 : Fin 3 → ℝ) i * U.indicator (fun x => deriv g (τ x)) x := by
  by_cases hx : x ∈ U
  · have h : U.indicator (fun x => g (τ x)) =ᶠ[𝓝 x] g ∘ τ := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      rw [indicator_of_mem hy]
      rfl
    have hτ : MDifferentiableAt I 𝓘(ℝ) τ x :=
      (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    rw [← hU.frameDeriv_eq x hx i, indicator_of_mem hx]
    unfold frameDeriv
    rw [h.mfderiv_eq, mfderiv_comp x (hg (τ x)).mdifferentiableAt hτ, mfderiv_eq_fderiv,
      (hg (τ x)).hasDerivAt.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) _ _
  · rw [indicator_of_notMem hx, mul_zero, frameDeriv,
      Filter.EventuallyEq.mfderiv_eq (f := fun _ => (0 : ℝ))
        (hU.eventually_indicator_eq_zero hg0 hx), mfderiv_const]
    rfl

/-- The extension of a function of the arclength is smooth. -/
theorem contMDiff_neckFunction {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ s, s ∉ Icc (arcLength ρ (-(1 / 2))) (arcLength ρ (1 / 2)) → f s = 0) :
    ContMDiff I 𝓘(ℝ) ∞ (neckFunction U τ ρ f) :=
  hU.contMDiff_indicator (g := fun t => f (arcLength ρ t)) (hf.comp (contDiff_arcLength hρ))
    fun _ ht => comp_arcLength_eq_zero hρ hf0 ht

/-- **The derivatives of a function of the arclength.** -/
theorem frameDeriv_neckFunction {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ s, s ∉ Icc (arcLength ρ (-(1 / 2))) (arcLength ρ (1 / 2)) → f s = 0)
    (i : Fin 3) (x : M) :
    frameDeriv (stretchFrame U τ ρ e) i (neckFunction U τ ρ f) x =
      (Pi.single 2 1 : Fin 3 → ℝ) i * neckFunction U τ ρ (deriv f) x := by
  have hd : ∀ t, HasDerivAt (fun t => f (arcLength ρ t))
      (deriv f (arcLength ρ t) * ρ t) t := fun t =>
    ((hf.differentiable (by simp)) _).hasDerivAt.comp t (hasDerivAt_arcLength hρ t)
  rw [frameDeriv_stretchFrame, neckFunction,
    hU.frameDeriv_indicator (g := fun t => f (arcLength ρ t)) (fun t => (hd t).differentiableAt)
      (fun _ ht => comp_arcLength_eq_zero hρ hf0 ht)]
  by_cases hi : i = 2
  · subst hi
    by_cases hx : x ∈ U
    · simp only [smul_eq_mul, neckFunction, indicator_of_mem hx, (hd (τ x)).deriv,
        Pi.single_eq_same,
        stretchFactor, ↓reduceIte, neckScale_of_mem hx]
      have : ρ (τ x) ≠ 0 := by linarith [hρ.one_le (τ x)]
      field_simp
    · simp [neckFunction, indicator_of_notMem hx]
  · simp [hi]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Integrals along the collar**: a fixed multiple of the integrals of the functions. -/
theorem exists_integral_indicator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
      (∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0) →
      ∫ x, U.indicator (fun x => g (τ x)) x ∂frameVolume e =
        A * ∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t := by
  have := isFiniteMeasure_frameVolume he
  have hb0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → neckBump t = 0 := fun t ht => by
    refine neckBump.zero_of_le_dist ?_
    simp only [neckBump, Real.dist_eq, sub_zero]
    by_contra h
    exact ht (abs_le.1 (not_le.1 h).le)
  have hpos : 0 < ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t := by
    refine intervalIntegral_pos_of_pos_on (neckBump.continuous.intervalIntegrable _ _)
      (fun t ht => ?_) (by norm_num)
    refine neckBump.pos_of_mem_ball ?_
    simp only [Metric.mem_ball, neckBump, Real.dist_eq, sub_zero]
    exact abs_lt.2 ht
  refine ⟨(∫ x, U.indicator (fun x => neckBump (τ x)) x ∂frameVolume e) /
    ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t, div_nonneg (integral_nonneg fun x =>
      indicator_nonneg (fun y _ => neckBump.nonneg) x) hpos.le, fun g hg hg0 => ?_⟩
  set c := (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t) / ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t
    with hc
  set h : ℝ → ℝ := fun t => g t - c * neckBump t with hh
  have hhc : ContDiff ℝ ∞ h := hg.sub (contDiff_const.mul neckBump.contDiff)
  have hh0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → h t = 0 := fun t ht => by
    simp [hh, hg0 t ht, hb0 t ht]
  have hzero : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), h t = 0 := by
    simp only [hh]
    have i1 : IntervalIntegrable (fun t => c * neckBump t) volume (-(1 / 2)) (1 / 2) :=
      (continuous_const.mul neckBump.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hg.continuous.intervalIntegrable _ _) i1,
      intervalIntegral.integral_const_mul, hc, div_mul_cancel₀ _ hpos.ne', sub_self]
  obtain ⟨G, hGs, hG0, hGd⟩ := exists_hasDerivAt_vanishing hhc hh0 hzero
  have hT : ∫ x, (frameDeriv e 2 (U.indicator fun x => G (τ x)) x +
      frameDivergence he 2 x • U.indicator (fun x => G (τ x)) x) ∂frameVolume e = 0 :=
    integral_frameDeriv_add_frameDivergence_smul he 2
      ((hU.contMDiff_indicator hGs hG0).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x, frameDeriv e 2 (U.indicator fun x => G (τ x)) x +
      frameDivergence he 2 x • U.indicator (fun x => G (τ x)) x =
      U.indicator (fun x => g (τ x)) x - c * U.indicator (fun x => neckBump (τ x)) x := fun x => by
    rw [hU.frameDeriv_indicator (fun t => (hGd t).differentiableAt) hG0]
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx, (hGd (τ x)).deriv, hU.frameDivergence_two_eq hx, hh]
    · simp [indicator_of_notMem hx]
  have hi : ∀ {p : ℝ → ℝ}, ContDiff ℝ ∞ p → (∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → p t = 0) →
      Integrable (U.indicator fun x => p (τ x)) (frameVolume e) := fun hp hp0 =>
    (hU.contMDiff_indicator hp hp0).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (ae_of_all _ hpt), MeasureTheory.integral_sub (hi hg hg0)
    ((hi neckBump.contDiff hb0).const_mul c), MeasureTheory.integral_const_mul, sub_eq_zero] at hT
  rw [hT, hc]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] hU in
/-- The density of the stretched volume is the profile. -/
theorem _root_.SeibergWitten.Cylinder.frameRatio_stretchFrame {ρ : ℝ → ℝ}
    (hρ : IsNeckProfile ρ) (x : M) :
    frameRatio he (stretchFrame U τ ρ e) x = neckScale U τ ρ x := by
  have h : frameMatrix he (stretchFrame U τ ρ e) x =
      Matrix.diagonal fun i => stretchFactor U τ ρ i x := by
    ext i j
    rw [frameMatrix, Matrix.of_apply, stretchFrame, map_smul, smul_eq_mul,
      he.coeff_self (mem_univ x), Matrix.diagonal_apply]
    simp
  rw [frameRatio, h, Matrix.det_diagonal, Fin.prod_univ_three]
  have hs : 0 < neckScale U τ ρ x := by linarith [one_le_neckScale (U := U) (τ := τ) hρ x]
  simp [stretchFactor, abs_of_pos hs]

/-- **Integrals along the neck and the volume of the stretched manifold.** -/
theorem exists_integral_neckFunction :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ → ℝ, IsNeckProfile ρ →
      (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
        (∀ s, s ∉ Icc (arcLength ρ (-(1 / 2))) (arcLength ρ (1 / 2)) → f s = 0) →
        ∫ x, neckFunction U τ ρ f x ∂frameVolume (stretchFrame U τ ρ e) =
          A * ∫ s in arcLength ρ (-(1 / 2))..arcLength ρ (1 / 2), f s) ∧
      (frameVolume (stretchFrame U τ ρ e)).real univ =
        (frameVolume e).real univ + A * (arcLength ρ (1 / 2) - arcLength ρ (-(1 / 2)) - 1) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨A, hA0, hA⟩ := hU.exists_integral_indicator
  refine ⟨A, hA0, fun ρ hρ => ⟨fun f hf hf0 => ?_, ?_⟩⟩
  · have hg : ContDiff ℝ ∞ fun t => ρ t * f (arcLength ρ t) :=
      hρ.contDiff.mul
        (hf.comp (contDiff_arcLength hρ))
    rw [integral_frameVolume_eq_integral_frameRatio_smul he (hU.isLocalFrameOn_stretchFrame hρ),
      ← intervalIntegral.integral_comp_mul_deriv (fun t _ => hasDerivAt_arcLength hρ t)
        hρ.contDiff.continuous.continuousOn hf.continuous]
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_congr (g := fun t => ρ t * f (arcLength ρ t))
      fun t _ => mul_comm _ _,
      ← hA _ hg fun t ht => by rw [comp_arcLength_eq_zero hρ hf0 ht, mul_zero]]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ U
    · simp [frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ, neckFunction, indicator_of_mem hx,
        neckScale_of_mem hx]
    · simp [neckFunction, indicator_of_notMem hx]
  · have hb0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → ρ t - 1 = 0 := fun t ht => by
      have h : 1 / 2 ≤ |t| := by
        by_contra h
        exact ht (abs_le.1 (not_le.1 h).le)
      rw [hρ.eq_one t h, sub_self]
    have hgs : ContDiff ℝ ∞ fun t => ρ t - 1 := hρ.contDiff.sub contDiff_const
    have h1 := integral_frameVolume_eq_integral_frameRatio_smul he
      (hU.isLocalFrameOn_stretchFrame hρ) (fun _ : M => (1 : ℝ))
    simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one,
      frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ, neckScale] at h1
    rw [h1, MeasureTheory.integral_add (integrable_const _)
      ((hU.contMDiff_indicator hgs hb0).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), MeasureTheory.integral_const, smul_eq_mul, mul_one,
      hA _ hgs hb0, arcLength, arcLength, intervalIntegral.integral_interval_sub_left
        (hρ.contDiff.continuous.intervalIntegrable _ _)
        (hρ.contDiff.continuous.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hρ.contDiff.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring

end IsCollar

end SeibergWitten.Cylinder

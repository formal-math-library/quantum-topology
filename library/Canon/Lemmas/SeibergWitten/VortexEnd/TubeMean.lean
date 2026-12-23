/-
Paths of fields with support in a linear tube in its flat coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Integral
import Canon.Lemmas.SeibergWitten.VortexEnd.Tube
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull

/-!
# Paths of fields in a linear tube

A path of fields with support in a linear tube is a function of the flat coordinates, and its norm
in mean square is an integral over the quotient of `ℂ × ℂ`. Both ends of the product with the line
are the same for this: we read the one at the other end with the opposite orientation of the line.

## Main results

* `SeibergWitten.VortexEnd.contDiff_pull_path`: paths of fields in the coordinates are smooth.
* `SeibergWitten.VortexEnd.sq_mul_integral_path`: integrals in the flat coordinates.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexLine Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {s d : ℝ} {p : ℝ × ℂ}

/-- A path of fields with support in a smaller tube is smooth in the coordinates. -/
theorem contDiff_pull_path {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℝ → Y → W}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun q : ℝ × Y => V q.1 q.2)
    (hd : d < T.radius) (h0 : ∀ s, ∀ y ∉ T.image d, V s y = 0) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => T.pull (V q.1) q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge ‖q.2.2‖ T.radius with h | h
  · have hU : IsOpen {q : ℝ × ℝ × ℂ | ‖q.2.2‖ < T.radius} :=
      isOpen_lt (by fun_prop) continuous_const
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, W) ∞ (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) q :=
      hV.contMDiffAt.comp q (f := fun q : ℝ × ℝ × ℂ => (q.1, T q.2))
        (contDiff_fst.contMDiff.contMDiffAt.prodMk ((T.contMDiffOn.contMDiffAt
          ((isOpen_lt (by fun_prop) continuous_const).mem_nhds h)).comp q
            contDiff_snd.contMDiff.contMDiffAt))
    refine (contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h] with q' hq' using T.pull_apply hq'
  · have hU : IsOpen {q : ℝ × ℝ × ℂ | d < ‖q.2.2‖} := isOpen_lt continuous_const (by fun_prop)
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds (hd.trans_le h)] with q' hq'
    exact T.pull_eq_zero hd.le (h0 q'.1) (le_of_lt hq')

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- A path of fields with support in a smaller tube is continuous if it is in the coordinates. -/
theorem continuous_of_pull {W : Type*} [NormedAddCommGroup W] {F : ℝ → Y → W}
    (hF : Continuous fun q : ℝ × ℝ × ℂ => T.pull (F q.1) q.2) (hd : d < T.radius)
    (h0 : ∀ s, ∀ y ∉ T.image d, F s y = 0) : Continuous fun q : ℝ × Y => F q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp : ‖p.2‖ < T.radius, rfl⟩ := hy
    obtain ⟨Φ, h1, h2⟩ := LinearTube.isLocalDiffeomorphAt he hp
    have h3 : T p ∈ Φ.target := h2 h1 ▸ Φ.map_source h1
    have h4 : ContinuousAt Φ.invFun (T p) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h3)).continuousAt
    have h5 : Φ.invFun (T p) = p := by
      rw [h2 h1]
      exact Φ.left_inv h1
    have h6 : ∀ᶠ q : ℝ × Y in 𝓝 (s, T p), q.2 ∈ Φ.target :=
      continuous_snd.continuousAt.eventually (Φ.open_target.mem_nhds h3)
    have h7 : ContinuousAt (fun q : ℝ × Y => (q.1, Φ.invFun q.2)) (s, T p) :=
      continuousAt_fst.prodMk (h4.comp (f := Prod.snd) continuousAt_snd)
    have h8 : ∀ᶠ q : ℝ × Y in 𝓝 (s, T p), ‖(Φ.invFun q.2).2‖ < T.radius :=
      (h7.snd.snd.norm).eventually_lt_const (by simpa [h5] using hp)
    refine (hF.continuousAt.comp h7).congr ?_
    filter_upwards [h6, h8] with q hq hq'
    rw [Function.comp_apply, T.pull_apply hq']
    exact congrArg (F q.1) ((h2 (Φ.map_target hq)).trans (Φ.right_inv hq))
  · refine (continuousAt_const (y := (0 : W))).congr ?_
    have h1 : y ∉ T '' {p | ‖p.2‖ ≤ d} := fun ⟨p, hp, h⟩ => hy ⟨p, lt_of_le_of_lt hp hd, h⟩
    filter_upwards [continuous_snd.continuousAt.eventually
      ((T.isClosed_image_le hd).isOpen_compl.mem_nhds h1)] with q hq
    exact (h0 q.1 q.2 fun ⟨p, hp, h⟩ => hq ⟨p, (le_of_lt hp : ‖p.2‖ ≤ d), h⟩).symm

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- The integral of a path of functions with support in a smaller tube. -/
theorem sq_mul_integral_pull {F : ℝ → Y → ℝ}
    (hF : Continuous fun q : ℝ × ℝ × ℂ => T.pull (F q.1) q.2) (hd : d < T.radius)
    (h0 : ∀ s, ∀ y ∉ T.image d, F s y = 0) {R : ℝ} (hR : ∀ s y, R ≤ |s| → F s y = 0) (ρ : ℝ) :
    Integrable (fun q : ℝ × Y => F q.1 q.2) (volume.prod (frameVolume e)) ∧
      ρ ^ 2 * ∫ q : ℝ × Y, F q.1 q.2 ∂(volume.prod (frameVolume e)) =
        ∫ s : ℝ, ∫ t in (0 : ℝ)..T.period, ∫ z : ℂ, T.pull (F s) (t, z / ρ) := by
  have := isFiniteMeasure_frameVolume he
  have h1 := continuous_of_pull he hF hd h0
  have h2 : HasCompactSupport fun q : ℝ × Y => F q.1 q.2 := by
    refine HasCompactSupport.intro (isCompact_Icc.prod isCompact_univ) (K := Icc (-R) R ×ˢ univ)
      fun q hq => hR q.1 q.2 ?_
    by_contra! h
    exact hq ⟨abs_le.1 h.le, mem_univ _⟩
  have h3 := h1.integrable_of_hasCompactSupport (μ := volume.prod (frameVolume e)) h2
  refine ⟨h3, ?_⟩
  rw [integral_prod _ h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  exact T.sq_mul_integral_eq he (h1.comp (by fun_prop : Continuous fun y => (s, y)))
    (fun y hy => h0 s y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hd, h⟩) ρ

/-- Rotations of the plane do not change integrals. -/
theorem integral_exp_mul (f : ℂ → ℝ) (t : ℝ) : ∫ z, f (exp (t * I) * z) = ∫ z, f z := by
  rw [← (rotation (Circle.exp t)).measurePreserving.integral_comp
    (rotation (Circle.exp t)).toHomeomorph.measurableEmbedding f]
  simp [rotation_apply]

include he in
/-- **The integral of a path of functions in flat coordinates.** -/
theorem sq_mul_integral_path {ν ρ σ S : ℝ} {N : ℂ → ℂ → ℝ} {F : ℝ → Y → ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hρ : 0 < ρ) (hN : Continuous fun p : ℂ × ℂ => N p.1 p.2)
    (hS : HasEndSupport S fun p : ℂ × ℂ => N p.1 p.2)
    (hper : ∀ b z, N (b + T.period * I) (exp (-((σ * ν * T.period : ℝ) * I)) * z) = N b z)
    (hd : d < T.radius) (hd0 : ∀ b z, ρ * d ≤ ‖z‖ → N b z = 0)
    (hF : ∀ s p, ‖p.2‖ < T.radius →
      F s (T p) = N (σ * (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2)
    (hF0 : ∀ s, ∀ y ∉ T.image T.radius, F s y = 0) :
    Integrable (fun q : ℝ × Y => F q.1 q.2) (volume.prod (frameVolume e)) ∧
      ρ ^ 2 * ∫ q : ℝ × Y, F q.1 q.2 ∂(volume.prod (frameVolume e)) = endIntegral T.period N := by
  have h1 (s : ℝ) (p : ℝ × ℂ) : ‖(flatPoint ν ρ s p).2‖ = ρ * ‖p.2‖ := by
    rw [flatPoint, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hρ.le, ← ofReal_mul,
      ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have h2 (s : ℝ) (p : ℝ × ℂ) :
      T.pull (F s) p = N (σ * (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2 := by
    by_cases hp : ‖p.2‖ < T.radius
    · rw [T.pull_apply hp, hF s p hp]
    · rw [T.pull_eq_zero le_rfl (hF0 s) (not_lt.1 hp), hd0]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hd.le.trans (not_lt.1 hp)) hρ.le
  have h3 (s : ℝ) (y : Y) (h : (∀ b z, b.re = σ * s → N b z = 0) ∨ y ∉ T.image d) : F s y = 0 := by
    by_cases hy : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hF s p hp]
      refine h.elim (fun h => h _ _ (by simp [flatPoint])) fun h => hd0 _ _ ?_
      rw [h1]
      exact mul_le_mul_of_nonneg_left (not_lt.1 fun hp' => h ⟨p, hp', rfl⟩) hρ.le
    · exact hF0 s y hy
  have hf : Continuous fun q : ℝ × ℝ × ℂ => T.pull (F q.1) q.2 := by
    simp only [h2, flatPoint]
    have h4 : Continuous fun q : ℝ × ℝ × ℂ => (⟨q.1, q.2.1⟩ : ℂ) :=
      equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    exact hN.comp ((continuous_const.mul h4).prodMk (by fun_prop))
  obtain ⟨S', R, -, h0⟩ := hS
  have h4 (s : ℝ) (hs : max |S'| |R| ≤ |s|) : σ * s ≤ S' ∨ R ≤ σ * s := by
    have h5 : |σ * s| = |s| := by rcases hσ with rfl | rfl <;> simp
    rcases abs_cases (σ * s) with ⟨h, -⟩ | ⟨h, -⟩
    · right
      linarith [le_abs_self R, (le_max_right _ _).trans hs]
    · left
      linarith [neg_abs_le S', (le_max_left _ _).trans hs]
  obtain ⟨h5, h6⟩ := sq_mul_integral_pull he hf hd (fun s y hy => h3 s y (.inr hy))
    (fun s y hs => h3 s y (.inl fun b z hb => h0 (b, z)
      (by rw [← or_assoc, hb]; exact .inl (h4 s hs)))) ρ
  refine ⟨h5, h6.trans ?_⟩
  -- the integral over the plane
  set G : ℂ → ℝ := fun b => ∫ z, N b z with hG
  have h7 (s t : ℝ) : ∫ z : ℂ, T.pull (F s) (t, z / ρ) = G (σ * ⟨s, t⟩) := by
    refine Eq.trans ?_ (integral_exp_mul (N (σ * ⟨s, t⟩)) (-(ν * t)))
    refine integral_congr_ae (ae_of_all _ fun z => (h2 _ _).trans (congrArg (N _) ?_))
    have h8 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    simp only [flatPoint]
    push_cast
    rw [neg_mul]
    field_simp
  have h8 (b : ℂ) : G (b + T.period * I) = G b := by
    rw [hG]
    beta_reduce
    rw [← integral_exp_mul (N (b + T.period * I)) (-(σ * ν * T.period))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [← hper b z, ofReal_neg, neg_mul]
  simp only [h7]
  change _ = ∫ s : ℝ, ∫ t in (0 : ℝ)..T.period, G ⟨s, t⟩
  rcases hσ with rfl | rfl
  · simp
  · rw [← integral_neg_eq_self fun s : ℝ => ∫ t in (0 : ℝ)..T.period, G ⟨s, t⟩]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have h9 : Function.Periodic (fun t : ℝ => G ⟨-s, t⟩) T.period := fun t =>
      (congrArg G (by apply Complex.ext <;> simp)).trans (h8 ⟨-s, t⟩)
    have h10 := h9.intervalIntegral_add_eq (-T.period) 0
    have h11 := intervalIntegral.integral_comp_neg (a := 0) (b := T.period) fun t => G ⟨-s, t⟩
    rw [neg_add_cancel, zero_add] at h10
    rw [neg_zero, h10] at h11
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => congrArg G ?_) h11
    apply Complex.ext <;> simp

end SeibergWitten.VortexEnd

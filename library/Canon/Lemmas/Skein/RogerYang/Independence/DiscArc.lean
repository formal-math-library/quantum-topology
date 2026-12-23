/-
Two arcs with the same ends in an open disc are isotopic inside it, keeping the ends.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Arcs in a disc

An embedded arc `γ` of the plane is moved to the segment between its ends by blowing up its
initial parts: at the time `σ` it is the similar copy of `γ | [0, σ]` with the given ends, and at
`σ = 0` Hadamard's lemma makes it the segment.  So two arcs with the same ends are isotopic
keeping the ends, and the same holds inside an embedded open disc of a surface.

## Main statements

* `Skein.RogerYang.Independence.exists_planeArc_isotopy`: arcs of the plane.
* `Skein.RogerYang.Independence.exists_arc_isotopy`: arcs in an embedded plane of a surface.
* `Skein.RogerYang.Independence.exists_openEmbedding_range_eq_image`: a round open disc inside an
  embedded plane is an embedded plane.
-/

open scoped ContDiff Topology Manifold
open Set MeasureTheory Topology

noncomputable section

namespace Skein.RogerYang.Independence

variable {γ δ : ℝ → ℂ} {x σ : ℝ}

/-- The mean velocity of `γ` between the times `0` and `x`. -/
def meanVelocity (γ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, derivWithin γ (Icc 0 1) (u * x)

/-- The part of `γ` up to the time `σ`, moved to the ends of `γ` by a similarity; for `σ = 0`
the segment between the ends. -/
def rescaledArc (γ : ℝ → ℂ) (σ t : ℝ) : ℂ :=
  γ 0 + (γ 1 - γ 0) * ((t : ℂ) * meanVelocity γ (σ * t) / meanVelocity γ σ)

/-- A product of two times of `[0, 1]` is one. -/
theorem mul_mem_unit {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    u * x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hu.1 hx.1, (mul_le_of_le_one_left hx.1 hu.2).trans hx.2⟩

theorem contDiffOn_meanVelocity (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) :
    ContDiffOn ℝ ∞ (meanVelocity γ) (Icc 0 1) := by
  refine contDiffOn_intervalIntegral_of_convex (convex_Icc 0 1) (uniqueDiffOn_Icc zero_lt_one) ?_
  exact (hγ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)).comp
    (contDiff_snd.mul contDiff_fst).contDiffOn fun z hz => mul_mem_unit hz.2 hz.1

theorem meanVelocity_zero : meanVelocity γ 0 = derivWithin γ (Icc 0 1) 0 := by
  simp [meanVelocity]

/-- The mean velocity times the time is the displacement. -/
theorem mul_meanVelocity (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) * meanVelocity γ x = γ x - γ 0 := by
  have hcont := (hγ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := ∞) (by simp)).continuousOn
  rw [← Complex.real_smul, meanVelocity, intervalIntegral.smul_integral_comp_mul_right, zero_mul,
    one_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
    (hγ.continuousOn.mono (Icc_subset_Icc_right hx.2)) (fun y hy => ?_) ?_
  · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
    exact ((hγ.differentiableOn (by simp) y hyI).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))).hasDerivWithinAt
  · exact (hcont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable

/-- An embedded arc has no mean velocity zero. -/
theorem meanVelocity_ne_zero (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hreg : derivWithin γ (Icc 0 1) 0 ≠ 0) (hx : x ∈ Icc (0 : ℝ) 1) :
    meanVelocity γ x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | h0
  · rwa [meanVelocity_zero]
  intro h
  have := mul_meanVelocity hγ hx
  rw [h, mul_zero] at this
  exact h0 (hinj hx (left_mem_Icc.2 zero_le_one) (sub_eq_zero.1 this.symm))

/-- For a positive time the rescaled arc is similar to a part of the arc. -/
theorem rescaledArc_eq (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hσ : σ ∈ Icc (0 : ℝ) 1) (h0 : σ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rescaledArc γ σ t = γ 0 + (γ 1 - γ 0) / (γ σ - γ 0) * (γ (σ * t) - γ 0) := by
  rw [rescaledArc, ← mul_meanVelocity hγ hσ, ← mul_meanVelocity hγ (mul_mem_unit hσ ht)]
  have : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  push_cast
  field_simp

theorem rescaledArc_zero (hreg : derivWithin γ (Icc 0 1) 0 ≠ 0) (t : ℝ) :
    rescaledArc γ 0 t = γ 0 + (γ 1 - γ 0) * t := by
  rw [rescaledArc, zero_mul, meanVelocity_zero, mul_div_assoc, div_self hreg, mul_one]

theorem rescaledArc_one (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (h01 : γ 1 ≠ γ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : rescaledArc γ 1 t = γ t := by
  rw [rescaledArc_eq hγ (right_mem_Icc.2 zero_le_one) one_ne_zero ht, one_mul,
    div_self (sub_ne_zero.2 h01), one_mul, add_sub_cancel]

/-- The rescaled arcs have the ends of the arc. -/
theorem rescaledArc_left : rescaledArc γ σ 0 = γ 0 := by simp [rescaledArc]

theorem rescaledArc_right (h : meanVelocity γ σ ≠ 0) : rescaledArc γ σ 1 = γ 1 := by
  simp [rescaledArc, h]

/-- Every rescaled arc is embedded with nonvanishing velocity. -/
theorem injOn_rescaledArc (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    InjOn (rescaledArc γ σ) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (rescaledArc γ σ) (Icc 0 1) t ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hne : γ 1 - γ 0 ≠ 0 :=
    sub_ne_zero.2 fun h => one_ne_zero (hinj (right_mem_Icc.2 zero_le_one) h0 h)
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  rcases eq_or_ne σ 0 with rfl | hσ0
  · have e : ∀ t, rescaledArc γ 0 t = γ 0 + (γ 1 - γ 0) * t := rescaledArc_zero (hreg 0 h0)
    refine ⟨fun a _ b _ h => ?_, fun t ht => ?_⟩
    · rw [e, e] at h
      exact_mod_cast mul_left_cancel₀ hne (add_left_cancel h)
    · rw [derivWithin_congr (fun x _ => e x) (e t)]
      have h2 : HasDerivWithinAt (fun x : ℝ => γ 0 + (γ 1 - γ 0) * x) (γ 1 - γ 0) (Icc 0 1) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).const_mul (γ 1 - γ 0)).hasDerivWithinAt.const_add (γ 0)
      rwa [h2.derivWithin (hu t ht)]
  · have e : EqOn (rescaledArc γ σ)
        (fun t => γ 0 + (γ 1 - γ 0) / (γ σ - γ 0) * (γ (σ * t) - γ 0)) (Icc 0 1) :=
      fun t ht => rescaledArc_eq hγ hσ hσ0 ht
    have hk : (γ 1 - γ 0) / (γ σ - γ 0) ≠ 0 :=
      div_ne_zero hne (sub_ne_zero.2 fun h => hσ0 (hinj hσ h0 h))
    refine ⟨fun a ha b hb h => ?_, fun t ht => ?_⟩
    · rw [e ha, e hb] at h
      exact mul_left_cancel₀ hσ0 (hinj (mul_mem_unit hσ ha) (mul_mem_unit hσ hb)
        (sub_left_inj.1 (mul_left_cancel₀ hk (add_left_cancel h))))
    · rw [derivWithin_congr e (e ht)]
      have h1 : HasDerivWithinAt (fun x : ℝ => σ * x) σ (Icc 0 1) t := by
        simpa using ((hasDerivAt_id t).const_mul σ).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun x => γ 0 + (γ 1 - γ 0) / (γ σ - γ 0) * (γ (σ * x) - γ 0))
          ((γ 1 - γ 0) / (γ σ - γ 0) * (σ • derivWithin γ (Icc 0 1) (σ * t))) (Icc 0 1) t :=
        ((((hγ.differentiableOn (by simp) _ (mul_mem_unit hσ ht)).hasDerivWithinAt).scomp t h1
          fun x hx => mul_mem_unit hσ hx).sub_const (γ 0)).const_mul _ |>.const_add (γ 0)
      rw [h2.derivWithin (hu t ht)]
      exact mul_ne_zero hk (smul_ne_zero hσ0 (hreg _ (mul_mem_unit hσ ht)))

/-- The rescaled arcs depend smoothly on the time and the parameter. -/
theorem contDiffOn_rescaledArc (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hreg : derivWithin γ (Icc 0 1) 0 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rescaledArc γ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  simp only [rescaledArc, div_eq_mul_inv]
  refine contDiffOn_const.add (contDiffOn_const.mul (ContDiffOn.mul ?_ (ContDiffOn.inv ?_ fun p hp => ?_)))
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn.mul
      ((contDiffOn_meanVelocity hγ).comp (contDiff_fst.mul contDiff_snd).contDiffOn
        fun p hp => mul_mem_unit hp.1 hp.2)
  · exact (contDiffOn_meanVelocity hγ).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact meanVelocity_ne_zero hγ hinj hreg hp.1

/-- **Two arcs of the plane with the same ends are isotopic keeping the ends.** -/
theorem exists_planeArc_isotopy (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0)
    (hδ : ContDiffOn ℝ ∞ δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1))
    (hδd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin δ (Icc 0 1) t ≠ 0)
    (h₀ : γ 0 = δ 0) (h₁ : γ 1 = δ 1) :
    ∃ H : ℝ → ℝ → ℂ, ContDiffOn ℝ ∞ (Function.uncurry H) (univ ×ˢ Icc 0 1) ∧
      (∀ s, InjOn (H s) (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, derivWithin (H s) (Icc 0 1) t ≠ 0) ∧
        H s 0 = γ 0 ∧ H s 1 = γ 1) ∧
      EqOn (H 0) γ (Icc 0 1) ∧ EqOn (H 1) δ (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set T := Real.smoothTransition
  have hT : ∀ x, T x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hT' : ∀ x, 1 - T x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [(hT x).2], by linarith [(hT x).1]⟩
  set H : ℝ → ℝ → ℂ := fun s t => rescaledArc γ (1 - T (2 * s)) t +
    rescaledArc δ (T (2 * s - 1)) t - (γ 0 + (γ 1 - γ 0) * t) with hH
  -- at every time one of the rescaled arcs
  have hleft : ∀ s : ℝ, s ≤ 1 / 2 → H s = rescaledArc γ (1 - T (2 * s)) := fun s hs => by
    funext t
    simp only [hH, T, Real.smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith),
      rescaledArc_zero (hδd 0 h0), h₀, h₁]
    ring
  have hright : ∀ s : ℝ, 1 / 2 ≤ s → H s = rescaledArc δ (T (2 * s - 1)) := fun s hs => by
    funext t
    simp only [hH, T, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s by linarith), sub_self,
      rescaledArc_zero (hγd 0 h0)]
    ring
  refine ⟨H, ?_, fun s => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ((ContDiffOn.comp (contDiffOn_rescaledArc hγ hγi (hγd 0 h0))
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_fst))).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨hT' _, hp.2⟩).add
      (ContDiffOn.comp (contDiffOn_rescaledArc hδ hδi (hδd 0 h0))
        ((Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨hT _, hp.2⟩)).sub ?_
    exact (contDiff_const.add (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn
  · rcases le_total s (1 / 2) with hs | hs
    · obtain ⟨hi, hd⟩ := injOn_rescaledArc hγ hγi hγd (hT' (2 * s))
      rw [hleft s hs]
      exact ⟨hi, hd, rescaledArc_left,
        rescaledArc_right (meanVelocity_ne_zero hγ hγi (hγd 0 h0) (hT' _))⟩
    · obtain ⟨hi, hd⟩ := injOn_rescaledArc hδ hδi hδd (hT (2 * s - 1))
      rw [hright s hs, h₀, h₁]
      exact ⟨hi, hd, rescaledArc_left,
        rescaledArc_right (meanVelocity_ne_zero hδ hδi (hδd 0 h0) (hT _))⟩
  · rw [hleft 0 (by norm_num), mul_zero, show T 0 = 0 from Real.smoothTransition.zero, sub_zero]
    exact rescaledArc_one hγ (fun h => one_ne_zero
      (hγi (right_mem_Icc.2 zero_le_one) h0 h)) ht
  · rw [hright 1 (by norm_num), show T (2 * 1 - 1) = 1 by norm_num [T, Real.smoothTransition.one]]
    exact rescaledArc_one hδ (fun h => one_ne_zero
      (hδi (right_mem_Icc.2 zero_le_one) h0 h)) ht

/-! ### Arcs in an embedded plane of a surface -/

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {e : ℂ → Sbar}

/-- The inverse of an open embedding of the plane with injective differential is smooth. -/
theorem contMDiffOn_symm_of_openEmbedding (heo : IsOpenEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hed : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (heo.toOpenPartialHomeomorph e).symm (range e) := by
  intro y hy
  refine ((heo.toOpenPartialHomeomorph e).contMDiffAt_symm_of_bijective_mfderiv (n := ∞)
    (by simpa using hy) (by simp) (he _) ⟨hed _, ?_⟩).contMDiffWithinAt
  exact ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e _).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by
      simp [Complex.finrank_real_complex])).1 (hed _)

/-- **Two arcs with the same ends in an embedded plane are isotopic inside it, keeping the
ends.** -/
theorem exists_arc_isotopy (heo : IsOpenEmbedding e) (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hed : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) {γ δ : ℝ → Sbar}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγd : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc 0 1) t))
    (hγe : MapsTo γ (Icc 0 1) (range e))
    (hδ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1))
    (hδd : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) δ (Icc 0 1) t))
    (hδe : MapsTo δ (Icc 0 1) (range e)) (h₀ : γ 0 = δ 0) (h₁ : γ 1 = δ 1) :
    ∃ H : ℝ → ℝ → Sbar,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Function.uncurry H) (univ ×ˢ Icc 0 1) ∧
      (∀ s, InjOn (H s) (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (H s) (Icc 0 1) t)) ∧
        H s 0 = γ 0 ∧ H s 1 = γ 1 ∧ ∀ t, H s t ∈ range e) ∧
      EqOn (H 0) γ (Icc 0 1) ∧ EqOn (H 1) δ (Icc 0 1) := by
  set χ := heo.toOpenPartialHomeomorph e with hχ
  have hright : ∀ y ∈ range e, e (χ.symm y) = y := fun y hy =>
    χ.right_inv (by simpa [hχ] using hy)
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  -- the arcs read in the plane
  have key : ∀ c : ℝ → Sbar, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ c (Icc 0 1) → InjOn c (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) c (Icc 0 1) t)) →
      MapsTo c (Icc 0 1) (range e) →
      ContDiffOn ℝ ∞ (χ.symm ∘ c) (Icc 0 1) ∧ InjOn (χ.symm ∘ c) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (χ.symm ∘ c) (Icc 0 1) t ≠ 0 := by
    intro c hc hci hcd hce
    have hc' : ContDiffOn ℝ ∞ (χ.symm ∘ c) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_symm_of_openEmbedding heo he hed).comp hc hce)
    refine ⟨hc', fun a ha b hb h => hci ha hb ?_, fun t ht h => ?_⟩
    · have := congrArg e h
      rwa [Function.comp_apply, Function.comp_apply, hright _ (hce ha), hright _ (hce hb)] at this
    have hcomp := mfderiv_comp_mfderivWithin (x := t) ((he _).mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2 (hc'.differentiableOn (by simp) t ht))
      (hu t ht).uniqueMDiffWithinAt
    have hcc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) c (Icc 0 1) t =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ (χ.symm ∘ c)) (Icc 0 1) t :=
      (mfderivWithin_congr (fun x hx => hright _ (hce hx)) (hright _ (hce ht))).symm
    have hzero : ∀ r : ℝ, fderivWithin ℝ (χ.symm ∘ c) (Icc 0 1) t r = 0 := fun r => by
      rw [← mul_one r, ← smul_eq_mul, map_smul, fderivWithin_derivWithin, h, smul_zero]
    have hz : ∀ r : ℝ, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) c (Icc 0 1) t r = 0 := fun r => by
      rw [hcc, hcomp, mfderivWithin_eq_fderivWithin]
      exact (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e _) (hzero r)).trans (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e _))
    exact one_ne_zero (α := ℝ) (hcd t ht ((hz 1).trans (hz 0).symm))
  obtain ⟨hγ', hγi', hγd'⟩ := key γ hγ hγi hγd hγe
  obtain ⟨hδ', hδi', hδd'⟩ := key δ hδ hδi hδd hδe
  obtain ⟨H, hH, hHs, hH0, hH1⟩ := exists_planeArc_isotopy hγ' hγi' hγd' hδ' hδi' hδd'
    (congrArg χ.symm h₀) (congrArg χ.symm h₁)
  refine ⟨fun s t => e (H s t), he.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 hH),
    fun s => ⟨fun a ha b hb h => (hHs s).1 ha hb (heo.injective h), fun t ht => ?_, ?_, ?_,
      fun t => mem_range_self _⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hHd : DifferentiableWithinAt ℝ (H s) (Icc 0 1) t :=
      ((hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x hx => ⟨mem_univ s, hx⟩).differentiableOn (by simp)) t ht
    have hcomp := mfderiv_comp_mfderivWithin (x := t) ((he _).mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2 hHd) (hu t ht).uniqueMDiffWithinAt
    show Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ H s) (Icc 0 1) t)
    rw [hcomp]
    refine (hed _).comp ?_
    rw [mfderivWithin_eq_fderivWithin]
    intro v w hvw
    have hlin : ∀ r : ℝ, fderivWithin ℝ (H s) (Icc 0 1) t r = r • derivWithin (H s) (Icc 0 1) t :=
      fun r => by
        rw [← fderivWithin_derivWithin, ← map_smul, smul_eq_mul, mul_one]
    exact smul_left_injective ℝ ((hHs s).2.1 t ht) ((hlin v).symm.trans (hvw.trans (hlin w)))
  · show e (H s 0) = γ 0
    rw [(hHs s).2.2.1]
    exact hright _ (hγe (left_mem_Icc.2 zero_le_one))
  · show e (H s 1) = γ 1
    rw [(hHs s).2.2.2]
    exact hright _ (hγe (right_mem_Icc.2 zero_le_one))
  · simp only [hH0 ht]
    exact hright _ (hγe ht)
  · simp only [hH1 ht]
    exact hright _ (hδe ht)

/-- A linear image of the open unit disc inside an embedded plane is an embedded plane. -/
theorem exists_openEmbedding_range_eq_image (heo : IsOpenEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hed : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) (L : ℂ ≃L[ℝ] ℂ) :
    ∃ e' : ℂ → Sbar, IsOpenEmbedding e' ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e' ∧
      (∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e' z)) ∧
      range e' = e '' (L '' Metric.ball 0 1) := by
  set U := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hU : ContDiff ℝ ∞ (U : ℂ → ℂ) := OpenPartialHomeomorph.contDiff_univUnitBall
  have hUo : IsOpenEmbedding (U : ℂ → ℂ) := U.isOpenEmbedding rfl
  have hLU : ContDiff ℝ ∞ (fun z => L (U z)) := L.contDiff.comp hU
  refine ⟨fun z => e (L (U z)), heo.comp (L.toHomeomorph.isOpenEmbedding.comp hUo),
    he.comp (contMDiff_iff_contDiff.2 hLU), fun z => ?_, ?_⟩
  · rw [show (fun z => e (L (U z))) = e ∘ fun z => L (U z) from rfl,
      mfderiv_comp z ((he _).mdifferentiableAt (by simp))
        ((contMDiff_iff_contDiff.2 hLU z).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (hed _).comp ?_
    -- the left inverse of the chart
    have hVd : DifferentiableAt ℝ (fun y => U.symm (L.symm y)) (L (U z)) := by
      have hmem : L.symm (L (U z)) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [L.symm_apply_apply]
        exact U.map_source (mem_univ z)
      exact (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).differentiableOn
        (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp _
        L.symm.differentiableAt
    have hid : (fun y => U.symm (L.symm y)) ∘ (fun z => L (U z)) = id :=
      funext fun w => by simp [U.left_inv (mem_univ w)]
    intro v w hvw
    have h := fderiv_comp z hVd (hLU.differentiable (by simp) z)
    rw [hid, fderiv_id] at h
    have h' := congrArg (fderiv ℝ (fun y => U.symm (L.symm y)) (L (U z))) hvw
    exact (congrArg (fun T => T v) h).trans (h'.trans (congrArg (fun T => T w) h).symm)
  · rw [show (fun z => e (L (U z))) = e ∘ L ∘ U from rfl, range_comp, range_comp, ← image_univ,
      show (U : ℂ → ℂ) '' univ = Metric.ball 0 1 from U.image_source_eq_target]

end Skein.RogerYang.Independence

end

import Canon.Lemmas.Port.Notions.Skein.Curves
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Closed curves from one period

A path, or a family of paths, on a neighbourhood of an interval of length one, agreeing near the
two ends after the shift by one, continues to a periodic one. If the path is injective on the
half-open interval and immersed, the continuation is a simple closed curve.

## Main results

* `Port.exists_loopFamily`
* `Port.exists_periodicLoop`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A family of paths agreeing near the ends of a period continues to a periodic family, whose
injective immersed members are simple closed curves. -/
theorem exists_loopFamily {C : ℝ × ℝ → F} {lo δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ u, ∀ t ∈ Ioo (lo - δ) (lo + 1 + δ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ C (u, t))
    (heq : ∀ u, ∀ t ∈ Ioo (lo - δ) (lo + δ), C (u, t + 1) = C (u, t)) :
    ∃ L : ℝ × ℝ → F, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ L ∧ (∀ u t, L (u, t + 1) = L (u, t)) ∧
      (∀ u, ∀ t ∈ Icc lo (lo + 1), ∀ᶠ s in 𝓝 t, L (u, s) = C (u, s)) ∧
      ∀ u, InjOn (fun t => C (u, t)) (Ico lo (lo + 1)) →
        (∀ t ∈ Ico lo (lo + 1), mfderiv 𝓘(ℝ) I (fun t => C (u, t)) t (1 : ℝ) ≠ 0) →
        ∃ γ : SimpleClosedCurve I F, ∀ t, γ t = L (u, t) := by
  set L : ℝ × ℝ → F := fun z => C (z.1, lo + Int.fract (z.2 - lo)) with hL
  have hm : ∀ (u t : ℝ) (m : ℤ), t - m ∈ Ico lo (lo + 1) → L (u, t) = C (u, t - m) :=
    fun u t m h => by
    have : ⌊t - lo⌋ = m := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [hL, Int.fract, this]
    ring_nf
  -- near every point the continuation is a shift of the given family
  have hloc : ∀ (u t : ℝ) (m : ℤ), t - m ∈ Icc lo (lo + 1) →
      ∀ᶠ z in 𝓝 (u, t), L z = C (z.1, z.2 - m) := by
    intro u t m h
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (u, t), |z.2 - t| < min δ (1 / 2) :=
      ((continuous_snd.sub continuous_const).abs.tendsto' (u, t) 0 (by simp)).eventually
        (gt_mem_nhds (lt_min hδ (by norm_num)))
    filter_upwards [hn] with z hz
    obtain ⟨hz₁, hz₂⟩ := abs_lt.1 (hz.trans_le (min_le_left _ _))
    obtain ⟨hz₃, hz₄⟩ := abs_lt.1 (hz.trans_le (min_le_right _ _))
    rcases lt_or_ge (z.2 - m) lo with hlt | hge
    · rw [show z = (z.1, z.2) from rfl, hm z.1 z.2 (m - 1) ⟨by push_cast; linarith [h.1],
        by push_cast; linarith⟩, ← heq z.1 (z.2 - m) ⟨by linarith [h.1], by linarith⟩]
      push_cast
      ring_nf
    rcases lt_or_ge (z.2 - m) (lo + 1) with hlt | hge'
    · exact hm z.1 z.2 m ⟨hge, hlt⟩
    · rw [show z = (z.1, z.2) from rfl, hm z.1 z.2 (m + 1) ⟨by push_cast; linarith,
        by push_cast; linarith [h.2]⟩]
      push_cast
      rw [← heq z.1 (z.2 - (m + 1)) ⟨by linarith, by linarith [h.2]⟩]
      ring_nf
  have hfloor : ∀ t : ℝ, t - (⌊t - lo⌋ : ℤ) ∈ Ico lo (lo + 1) := fun t =>
    ⟨by linarith [Int.floor_le (t - lo)], by linarith [Int.lt_floor_add_one (t - lo)]⟩
  refine ⟨L, fun z => ?_, fun u t => ?_, fun u t ht => ?_, fun u hinj hd => ?_⟩
  · set m := ⌊z.2 - lo⌋
    have h := hfloor z.2
    refine ((hs z.1 (z.2 - m) ⟨by linarith [h.1], by linarith [h.2]⟩).comp z
      (f := fun z : ℝ × ℝ => (z.1, z.2 - (m : ℝ)))
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffAt
      ).congr_of_eventuallyEq ?_
    exact hloc z.1 z.2 m (Ico_subset_Icc_self h)
  · simp only [hL]
    rw [show t + 1 - lo = t - lo + 1 by ring, Int.fract_add_one]
  · have := (continuous_const.prodMk continuous_id).tendsto t
      |>.eventually (hloc u t 0 (by simpa using ht))
    filter_upwards [this] with s hs'
    simpa using hs'
  · have hLs : ContMDiff 𝓘(ℝ) I ∞ fun t => L (u, t) := fun t => by
      set m := ⌊t - lo⌋
      have h := hfloor t
      refine ((hs u (t - m) ⟨by linarith [h.1], by linarith [h.2]⟩).comp t
        (f := fun s : ℝ => (u, s - (m : ℝ)))
        (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq ?_
      exact ((continuous_const.prodMk continuous_id).tendsto t).eventually
        (hloc u t m (Ico_subset_Icc_self h))
    refine ⟨{ toFun := fun t => L (u, t)
              contMDiff_toFun := hLs
              periodic := fun t => ?_
              injective_mod := fun s t hst => ?_
              immersion := fun t => ?_ }, fun t => rfl⟩
    · change L (u, t + 1) = L (u, t)
      simp only [hL]
      rw [show t + 1 - lo = t - lo + 1 by ring, Int.fract_add_one]
    · rw [hm u s _ (hfloor s), hm u t _ (hfloor t)] at hst
      have := hinj (hfloor s) (hfloor t) hst
      exact ⟨⌊t - lo⌋ - ⌊s - lo⌋, by push_cast; linarith⟩
    · set m := ⌊t - lo⌋
      have h := hfloor t
      have hev : (fun s => L (u, s)) =ᶠ[𝓝 t] (fun r => C (u, r)) ∘ fun s => s - (m : ℝ) :=
        ((continuous_const.prodMk continuous_id).tendsto t).eventually
          (hloc u t m (Ico_subset_Icc_self h))
      have hC : ContMDiffAt 𝓘(ℝ) I ∞ (fun r => C (u, r)) (t - m) :=
        (hs u (t - m) ⟨by linarith [h.1], by linarith [h.2]⟩).comp (t - m)
          (f := fun r : ℝ => (u, r)) (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
      have hsub : HasFDerivAt (fun s : ℝ => s - (m : ℝ)) (ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).sub_const _
      rw [hev.mfderiv_eq, mfderiv_comp t (hC.mdifferentiableAt (by simp))
        hsub.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hsub.fderiv]
      exact hd _ h

/-- An injective immersed path agreeing near the ends of a period continues to a simple closed
curve. -/
theorem exists_periodicLoop {c : ℝ → F} {lo δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ t ∈ Ioo (lo - δ) (lo + 1 + δ), ContMDiffAt 𝓘(ℝ) I ∞ c t)
    (heq : ∀ t ∈ Ioo (lo - δ) (lo + δ), c (t + 1) = c t) (hinj : InjOn c (Ico lo (lo + 1)))
    (hd : ∀ t ∈ Ico lo (lo + 1), mfderiv 𝓘(ℝ) I c t (1 : ℝ) ≠ 0) :
    ∃ γ : SimpleClosedCurve I F, ∀ t ∈ Icc lo (lo + 1), ∀ᶠ s in 𝓝 t, γ s = c s := by
  obtain ⟨L, -, -, hL, hγ⟩ := exists_loopFamily (C := fun z => c z.2) hδ
    (fun u t ht => (hs t ht).comp (u, t) (f := fun z : ℝ × ℝ => z.2)
      contDiff_snd.contMDiff.contMDiffAt) fun _ t ht => heq t ht
  obtain ⟨γ, hγ'⟩ := hγ 0 hinj hd
  exact ⟨γ, fun t ht => (hL 0 t ht).mono fun s hs' => (hγ' s).trans hs'⟩

end Port

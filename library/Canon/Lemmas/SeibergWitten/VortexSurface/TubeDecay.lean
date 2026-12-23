/-
Derivatives of functions in a tube that decay exponentially.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Decay in tubes

A function on the product of the line with a tube about a closed orbit that is linear in functions
of the time and the angle decays exponentially with all derivatives if these functions do so.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_pathDerivs_tube_le`
-/

open EmbeddedContact.Ends Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {T : LinearTube e}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W} {δ : ℝ}

include he

/-- The derivatives have the same form. -/
private theorem exists_pathDerivs_tube_eq.{u} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ × ℂ → F →L[ℝ] W} (hA : ContDiff ℝ ∞ A) {c : ℝ × ℝ → F} (hc : HasDecay δ c)
    (hf : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → f s (T p) = A p (c (s, p.1)))
    (l : List (Fin 4)) : ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (A : ℝ × ℂ → F →L[ℝ] W) (c : ℝ × ℝ → F), ContDiff ℝ ∞ A ∧ HasDecay δ c ∧
        ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
          pathDerivs e f l s (T p) = A p (c (s, p.1)) := by
  induction l with
  | nil => exact ⟨F, _, _, A, c, hA, hc, hf⟩
  | cons k l ih =>
    obtain ⟨F, _, _, A, c, hA, hc, h⟩ := ih
    refine ⟨F × F, inferInstance, inferInstance, fun p =>
      (fderiv ℝ A p ((unit k).imI • T.field 0 p + (0, ⟨(unit k).imJ, (unit k).imK⟩))).coprod (A p),
      fun x => (c x, fderiv ℝ c x ((unit k).re, (unit k).imI)), ?_, hc.prodMk
        (hc.fderiv.clm (.apply ℝ F ((unit k).re, (unit k).imI))), ?_⟩
    · have h1 := (hA.fderiv_right (m := ∞) (by simp)).clm_apply
        (((T.contDiff_field 0).const_smul (unit k).imI).add
          (contDiff_const (c := ((0, ⟨(unit k).imJ, (unit k).imK⟩) : ℝ × ℂ))))
      simpa only [ContinuousLinearMap.comp_fst_add_comp_snd] using
        (h1.clm_comp (contDiff_const (c := ContinuousLinearMap.fst ℝ F F))).add
          (hA.clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ F F)))
    · obtain ⟨s₀, h1⟩ := eventually_atTop.1 (h.and (eventually_comap.1 hc.eventually_contDiffAt))
      filter_upwards [eventually_gt_atTop s₀] with s hs p hp
      have h2 : (fun x : ℝ × ℝ × ℂ => pathDerivs e f l x.1 (T x.2)) =ᶠ[𝓝 (s, p)]
          fun x => A x.2 (c (x.1, x.2.1)) := by
        filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs),
          continuousAt_snd.eventually (LinearTube.eventually_lt hp)] with x hx hx'
        exact (h1 x.1 hx.le).1 x.2 hx'
      have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℂ => c (x.1, x.2.1)) _ (s, p) :=
        HasFDerivAt.comp (s, p) (((h1 s hs.le).2 (s, p.1) rfl).differentiableAt
          (by simp)).hasFDerivAt (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (s, p)
            hasFDerivAt_snd))
      have h4 : HasFDerivAt (fun x : ℝ × ℝ × ℂ => A x.2) _ (s, p) :=
        HasFDerivAt.comp (s, p) ((hA.differentiable (by simp)) p).hasFDerivAt hasFDerivAt_snd
      have h5 := (h4.clm_apply h3).congr_of_eventuallyEq h2
      refine (pathDeriv_tube (he := he) T (q := (s, p)) hp h5.differentiableAt (unit k)).trans ?_
      rw [h5.fderiv]
      simp [LinearTube.field, add_comm]

/-- **Functions in a tube** that decay with all derivatives. -/
theorem exists_norm_pathDerivs_tube_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ × ℂ → F →L[ℝ] W} (hA : ContDiff ℝ ∞ A) {c : ℝ × ℝ → F} (hc : HasDecay δ c)
    (hf : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → f s (T p) = A p (c (s, p.1)))
    (l : List (Fin 4)) {r : ℝ} (hr : r < T.radius) : ∃ C, ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r →
      ‖pathDerivs e f l s (T p)‖ ≤ C * Real.exp (-(δ * s)) := by
  obtain ⟨F, _, _, A, c, hA, hc, h⟩ := exists_pathDerivs_tube_eq he hA hc hf l
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : ℂ) r)).exists_bound_of_continuousOn (f := A)
      (s := Icc 0 T.period ×ˢ Metric.closedBall 0 r) hA.continuous.continuousOn
  obtain ⟨B, hB⟩ := hc.isBigO_zero.bound
  refine ⟨|M| * |B|, ?_⟩
  filter_upwards [h, eventually_comap.1 hB] with s h1 h2 p hp
  have h3 : T (toIcoMod T.period_pos 0 p.1, p.2) = T p := by
    have h4 := T.apply_add_int_mul (p := p) (-toIcoDiv T.period_pos 0 p.1) (hp.trans_lt hr)
    rw [← h4, toIcoMod]
    congr 2
    simp [sub_eq_add_neg]
  have h4 : toIcoMod T.period_pos 0 p.1 ∈ Icc 0 T.period := by
    have h5 := toIcoMod_mem_Ico T.period_pos 0 p.1
    rw [zero_add] at h5
    exact Ico_subset_Icc_self h5
  rw [← h3, h1 (toIcoMod T.period_pos 0 p.1, p.2) (hp.trans_lt hr), mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hM _ ⟨h4, by simpa using hp⟩).trans
    (le_abs_self M)) ((h2 _ rfl).trans ?_) (norm_nonneg _) (abs_nonneg M))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le

end SeibergWitten.VortexSurface

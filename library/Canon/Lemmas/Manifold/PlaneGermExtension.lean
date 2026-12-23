/-
Germs of the space `ℂ × ℂ` keeping a plane, extended by families keeping it.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Extending a germ that keeps a plane

A germ at `0` of a map of `ℂ × ℂ` which fixes `0` and carries the plane `w = 0` into itself, and
whose differential is positive on the plane and across it, is the end of a compactly supported
family of diffeomorphisms which all keep the plane.  The path is linear in the part of second
order and runs through block triangular maps.

## Main results

* `Manifold.exists_path_det_pos`: a smooth path to a positive map of `ℂ`.
* `Manifold.exists_supportedFamily_planeGerm`: the family.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

/-- A linear map of `ℂ` with positive determinant is joined to the identity by a smooth path of
bijective maps. -/
theorem exists_path_det_pos {A : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) :
    ∃ γ : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ γ ∧ γ 0 = ContinuousLinearMap.id ℝ ℂ ∧ γ 1 = A ∧
      ∀ t, Injective (γ t) := by
  set b := Complex.basisOneI
  have hM : 0 < (LinearMap.toMatrix b b (A : ℂ →ₗ[ℝ] ℂ)).det := by
    rw [LinearMap.det_toMatrix]; exact hA
  obtain ⟨μ, hμ, h0, h1, hne⟩ := FloerAnalysis.Orientation.exists_smoothPath_of_det_pos hM
  refine ⟨fun t => LinearMap.toContinuousLinearMap (Matrix.toLin b b (μ t)),
    contDiff_clm_apply_iff.2 fun v => ?_, ?_, ?_, fun t => ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    exact ((((hμ 0 0).mul contDiff_const).add ((hμ 0 1).mul contDiff_const)).smul
      contDiff_const).add ((((hμ 1 0).mul contDiff_const).add
        ((hμ 1 1).mul contDiff_const)).smul contDiff_const)
  · simp only [h0, Matrix.toLin_one]; rfl
  · simp only [h1, Matrix.toLin_toMatrix]; rfl
  · have hdet : LinearMap.det (Matrix.toLin b b (μ t)) ≠ 0 := by
      rw [LinearMap.det_toLin]; exact hne t
    exact (LinearMap.equivOfDetNeZero _ hdet).injective

/-- **Extension of a germ keeping the plane `w = 0`.** -/
theorem exists_supportedFamily_planeGerm {O U : Set (ℂ × ℂ)} (hO : IsOpen O) (h0O : 0 ∈ O)
    (hU : IsOpen U) (h0U : 0 ∈ U) {G : ℂ × ℂ → ℂ × ℂ} (hG : ContDiffOn ℝ ∞ G U) (hG0 : G 0 = 0)
    (hplane : ∀ y ∈ U, y.1 = 0 → (G y).1 = 0)
    (hacross : 0 < ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((fderiv ℝ G 0).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))).det)
    (halong : 0 < ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      ((fderiv ℝ G 0).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))).det) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, IsSupportedFamily O Θ ∧
      (∀ t y, (Θ t y).1 = 0 ↔ y.1 = 0) ∧ ∀ᶠ y in 𝓝 0, Θ 1 y = G y := by
  set D := fderiv ℝ G 0
  set a := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  set b := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  set c := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  obtain ⟨α, hα, hα0, hα1, hαi⟩ := exists_path_det_pos hacross
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := exists_path_det_pos halong
  have hGd : HasFDerivAt G D 0 :=
    ((hG.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  -- the differential keeps the plane
  have hDv : ∀ z : ℂ, (D (0, z)).1 = 0 := fun z => by
    have hl : HasDerivAt (fun s : ℝ => ((0 : ℂ), s • z)) ((0 : ℂ), z) 0 := by
      exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const z).congr_deriv (one_smul ℝ z))
    have h1 := hasFDerivAt_fst.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ)
      (hGd.comp_hasDerivAt_of_eq (0 : ℝ) hl (Prod.ext (by simp) (by simp)))
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((0 : ℂ), (0 : ℝ) • z) by rw [zero_smul]; exact hU.mem_nhds h0U)] with s hs
      using hplane _ hs rfl
  have hD : ∀ y : ℂ × ℂ, D y = (a y.1, b y.1 + c y.2) := fun y => by
    have e : y = (y.1, 0) + (0, y.2) := by simp
    conv_lhs => rw [e, map_add]
    refine Prod.ext ?_ ?_
    · simp [a, hDv]
    · simp [b, c]
  -- the linear path
  let Γ : ℝ → ℂ × ℂ → ℂ × ℂ := fun s y => (α s y.1, s • b y.1 + γ s y.2)
  have hΓ : ContDiff ℝ ∞ (uncurry Γ) :=
    (((hα.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd))).prodMk
      ((contDiff_fst.smul (b.contDiff.comp (contDiff_fst.comp contDiff_snd))).add
        ((hγ.comp contDiff_fst).clm_apply (contDiff_snd.comp contDiff_snd)))
  -- a uniform lower bound across the plane
  obtain ⟨κ, hκ, hκα⟩ : ∃ κ > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, κ * ‖w‖ ≤ ‖α s w‖ := by
    obtain ⟨⟨s₀, w₀⟩, ⟨-, hw₀⟩, hmin⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).exists_isMinOn
      ((nonempty_Icc.2 zero_le_one).prod (NormedSpace.sphere_nonempty.2 zero_le_one))
      (f := fun p : ℝ × ℂ => ‖α p.1 p.2‖)
      ((hα.continuous.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn
    refine ⟨‖α s₀ w₀‖, norm_pos_iff.2 fun h => ?_, fun s hs w => ?_⟩
    · rw [← map_zero (α s₀)] at h
      simp [hαi s₀ h] at hw₀
    · rcases eq_or_ne w 0 with rfl | hw
      · simp
      have := hmin (show (s, ‖w‖⁻¹ • w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1 from
        ⟨hs, by simp [hw]⟩)
      simp only [mem_ofPred_eq, map_smul, norm_smul, norm_inv, norm_norm] at this
      rwa [← le_inv_mul_iff₀' (norm_pos_iff.2 hw)]
  -- the part of second order is small near `0`
  let e : ℂ × ℂ → ℂ × ℂ := fun y => G y - D y
  have hec : ContinuousAt (fun y => fderiv ℝ e y) 0 := by
    have : ContDiffAt ℝ ∞ e 0 :=
      (hG.contDiffAt (hU.mem_nhds h0U)).sub D.contDiff.contDiffAt
    exact this.continuousAt_fderiv (by simp)
  have he0 : fderiv ℝ e 0 = 0 := (hGd.sub D.hasFDerivAt).fderiv.trans (sub_self D)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds h0U)
    (hec.preimage_mem_nhds (ball_mem_nhds (fderiv ℝ e 0) (half_pos hκ))))
  set W := ball (0 : ℂ × ℂ) ε
  have hlip : ∀ y ∈ W, ‖(e y).1‖ ≤ κ / 2 * ‖y.1‖ := fun y hy => by
    have hy' : ((0 : ℂ), y.2) ∈ W := by
      rw [mem_ball_zero_iff] at hy ⊢
      simpa using lt_of_le_of_lt (le_max_right ‖y.1‖ ‖y.2‖) hy
    have h1 : ‖e y - e ((0 : ℂ), y.2)‖ ≤ κ / 2 * ‖y - ((0 : ℂ), y.2)‖ := by
      refine (convex_ball (0 : ℂ × ℂ) ε).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx => ?_) (fun x hx => ?_)
        hy' hy
      · exact ((hG.contDiffAt (hU.mem_nhds (hεU hx).1)).differentiableAt (by simp)).sub
          D.differentiableAt
      · have := (hεU hx).2
        rw [mem_preimage, he0, mem_ball_zero_iff] at this
        exact this.le
    have h0 : (e ((0 : ℂ), y.2)).1 = 0 := by
      simp [e, hplane _ (hεU hy').1 rfl, hDv]
    calc ‖(e y).1‖ = ‖(e y - e ((0 : ℂ), y.2)).1‖ := by simp [h0]
      _ ≤ κ / 2 * ‖y - ((0 : ℂ), y.2)‖ := (norm_fst_le _).trans h1
      _ = κ / 2 * ‖y.1‖ := by
        rw [show y - ((0 : ℂ), y.2) = (y.1, 0) from Prod.ext (sub_zero _) (sub_self _)]
        simp
  -- the path of germs
  let f : ℝ → ℂ × ℂ → ℂ × ℂ := fun s y => Γ s y + s • e y
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    hΓ.contDiffOn.add (contDiff_fst.contDiffOn.smul ((hG.sub D.contDiff.contDiffOn).comp
      contDiff_snd.contDiffOn fun p hp => (hεU hp.2).1))
  have hf0 : ∀ s, f s 0 = 0 := fun s => by simp [f, Γ, e, hG0]
  have hder : ∀ s, Bijective (fderiv ℝ (f s) 0) := fun s => by
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
      ((α s).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (s • b.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) + (γ s).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    have hL : HasFDerivAt (Γ s) L 0 := L.hasFDerivAt
    have := hL.add ((hGd.sub D.hasFDerivAt).const_smul s)
    rw [sub_self, smul_zero, add_zero] at this
    rw [show fderiv ℝ (f s) 0 = L from HasFDerivAt.fderiv this]
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun y hy => by
      have h1 : α s y.1 = 0 := congrArg Prod.fst hy
      have hy1 : y.1 = 0 := hαi s (by simp [h1])
      have h2 : s • b y.1 + γ s y.2 = 0 := congrArg Prod.snd hy
      rw [hy1, map_zero, smul_zero, zero_add] at h2
      exact Prod.ext hy1 (hγi s (by simp [h2]))
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)).1 hinj⟩
  obtain ⟨Θ, τ, hΘ, -, hkeep, -, -, hτ1, -, hev⟩ :=
    exists_supportedFamily_extending_keeping (K := {0}) (V := ∅) isCompact_singleton isOpen_ball
      (singleton_subset_iff.2 (mem_ball_self hε)) hf
      (fun y _ => by simp [f, Γ, hα0, hγ0]) hO isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ => injOn_singleton _ _) (fun s _ y hy => by rw [mem_singleton_iff.1 hy]; exact hder s)
      fun s _ y hy => Or.inl (by rw [mem_singleton_iff.1 hy, hf0]; exact h0O)
  refine ⟨Θ, hΘ, fun t y => hkeep (LinearMap.ker (LinearMap.fst ℝ ℂ ℂ)) (fun r hr x hx => ?_) t y,
    ?_⟩
  · simp only [LinearMap.mem_ker, LinearMap.fst_apply]
    show α r x.1 + r • (e x).1 = 0 ↔ x.1 = 0
    have h1 := hκα r hr x.1
    have h2 : ‖r • (e x).1‖ ≤ κ / 2 * ‖x.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hlip x hx)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : ‖α r x.1‖ = ‖r • (e x).1‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg]
      exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x.1])
    · rw [h, map_zero, zero_add, smul_eq_zero]
      exact Or.inr (norm_le_zero_iff.1 ((hlip x hx).trans (by simp [h])))
  · rw [nhdsSet_singleton] at hev
    filter_upwards [hev] with y hy
    rw [hy 1, hτ1]
    show Γ 1 y + (1 : ℝ) • (G y - D y) = G y
    simp [Γ, hα1, hγ1, hD y, a, c]

end Manifold

end

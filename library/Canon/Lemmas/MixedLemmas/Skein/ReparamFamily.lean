/-
Families of curves in the boundary of a surface through a common point.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Tangle.MorsePieces.Real
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Families of curves in the boundary of a surface

A deformation of a surface which fixes a point of the boundary moves a curve in the boundary through
this point along itself.  The change of parameter depends smoothly on the time.

## Main results

* `MixedLemmas.Skein.exists_reparam_family`: the changes of parameter.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **A coordinate along the boundary.**  Near a point of the boundary, some smooth function on the
surface distinguishes the points of the boundary, and it has no critical point on a curve in the
boundary which passes through the point with non-vanishing velocity. -/
theorem exists_boundary_coordinate {g : ℝ → F} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g)
    (hgb : ∀ s, g s ∈ (𝓡∂ 2).boundary F) {t : ℝ} (hgd : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g t ≠ 0) :
    ∃ (f : F → ℝ) (W : Set F), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ W ∈ 𝓝 (g t) ∧
      InjOn f (W ∩ (𝓡∂ 2).boundary F) ∧ deriv (f ∘ g) t ≠ 0 := by
  set e := extChartAt (𝓡∂ 2) (g t) with he
  let φ : SmoothBumpFunction (𝓡∂ 2) (g t) := Classical.arbitrary _
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => φ x • e x 1 :=
    φ.contMDiff_smul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt (n := ∞)))
  have hW : ∀ᶠ x in 𝓝 (g t), x ∈ e.source ∧ φ x = 1 :=
    (show ∀ᶠ x in 𝓝 (g t), x ∈ e.source from extChartAt_source_mem_nhds (g t)).and
      φ.eventuallyEq_one
  refine ⟨_, {x | x ∈ e.source ∧ φ x = 1}, hf, hW, ?_, fun h0 => hgd ?_⟩
  · rintro x ⟨⟨hx, hx1⟩, hxb⟩ y ⟨⟨hy, hy1⟩, hyb⟩ h
    rw [extChartAt_source] at hx hy
    simp only [hx1, hy1, one_smul] at h
    refine e.injOn (by simpa [he] using hx) (by simpa [he] using hy) ?_
    ext i
    fin_cases i
    · exact ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hx).1 hxb).trans
        ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hy).1 hyb).symm
    · exact h
  have hgt := hg.continuous.continuousAt.eventually hW
  have h1 : HasDerivAt (fun s => e (g s)) (deriv (fun s => e (g s)) t) t :=
    DifferentiableAt.hasDerivAt (((contMDiffAt_extChartAt (n := ∞)).comp t
      (hg t)).contDiffAt.differentiableAt (by simp))
  have h2 : deriv (fun s => e (g s)) t = 0 := by
    ext i
    fin_cases i
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h1).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hgt] with s hs
      exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (by simpa [he] using hs.1)).1 (hgb s)
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h1).unique
        ((h0 ▸ ((hf.comp hg).contDiff.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
          ?_)
      filter_upwards [hgt] with s hs
      simp [hs.2]
  have h3 := mfderiv_comp t (mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
    (mem_chart_source (EuclideanHalfSpace 2) (g t))) (hg.mdifferentiableAt (x := t) (by simp))
  rw [mfderiv_eq_fderiv] at h3
  exact ContinuousLinearMap.ext_ring ((isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2)
    (mem_extChartAt_source (g t))).injective (((DFunLike.congr_fun h3 (1 : ℝ)).symm.trans h2).trans
      (map_zero _).symm))

/-- **Changes of parameter along the boundary.**  A deformation `D` of the surface which keeps the
boundary and fixes a point of it moves a smooth curve in the boundary through this point along
itself, near the point, by changes of parameter `θ (τ, ·)`. -/
theorem exists_reparam_family_of_contMDiff {g : ℝ → F} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g)
    (hgb : ∀ s, g s ∈ (𝓡∂ 2).boundary F) (hgd : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g 0 ≠ 0) {D : ℝ × F → F}
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ D) (hD0 : ∀ x, D (0, x) = x)
    (hDb : ∀ τ, ∀ x ∈ (𝓡∂ 2).boundary F, D (τ, x) ∈ (𝓡∂ 2).boundary F)
    (hDi : ∀ τ ∈ Icc (0 : ℝ) 1, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => D (τ, x)) (g 0)))
    (hDg : ∀ τ ∈ Icc (0 : ℝ) 1, D (τ, g 0) = g 0) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ τ ∈ Icc (0 : ℝ) 1, θ (τ, 0) = 0) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), θ (0, s) = s ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        0 < deriv (fun s => θ (τ, s)) s ∧ g (θ (τ, s)) = D (τ, g s) := by
  obtain ⟨f, W, hf, hW, hfi, hfd⟩ := exists_boundary_coordinate hg hgb hgd
  obtain ⟨σ, p, q, δ, hσ, -, hp, hq, -, hδ, hσ0, hσ1, hσ2, -, -⟩ :=
    MorsePieces.exists_localInverse_slab (hf.comp hg).contDiff hfd one_pos
  have hDg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun x : ℝ × ℝ => D (x.1, g x.2) :=
    hD.comp (contDiff_fst.contMDiff.prodMk (hg.comp contDiff_snd.contMDiff))
  set θ : ℝ × ℝ → ℝ := fun x => σ (f (D (x.1, g x.2))) with hθ
  have hθs : ContDiff ℝ ∞ θ := hσ.comp (hf.comp hDg').contDiff
  have hθ0 : ∀ τ ∈ Icc (0 : ℝ) 1, θ (τ, 0) = 0 := fun τ hτ => by
    simp only [hθ, hDg τ hτ]
    exact hσ0
  -- the equation, near the point
  have he : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ x : ℝ × ℝ in 𝓝 (τ, 0), g (θ x) = D (x.1, g x.2) :=
      fun τ hτ => by
    have h1 : Tendsto (fun x : ℝ × ℝ => D (x.1, g x.2)) (𝓝 (τ, 0)) (𝓝 (g 0)) := by
      have := hDg'.continuous.tendsto (τ, (0 : ℝ))
      rwa [hDg τ hτ] at this
    have h2 : Tendsto (fun x => g (θ x)) (𝓝 (τ, 0)) (𝓝 (g 0)) := by
      have := (hg.continuous.comp hθs.continuous).tendsto (τ, (0 : ℝ))
      rwa [comp_apply, hθ0 τ hτ] at this
    have h3 : ∀ᶠ y in 𝓝 (g 0), |f y - (f ∘ g) 0| < δ :=
      (hf.continuous.tendsto (g 0)).eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [h1.eventually h3, h1.eventually hW, h2.eventually hW] with x hx1 hx2 hx3
    exact hfi ⟨hx3, hgb _⟩ ⟨hx2, hDb _ _ (hgb _)⟩ (hσ2 _ hx1).2.1
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), θ (0, s) = s := by
    filter_upwards [Ioo_mem_nhds hp hq] with s hs
    simp only [hθ, hD0]
    exact (hσ1 s (Ioo_subset_Icc_self hs)).1
  -- the derivative, which does not vanish
  have hd : ∀ τ s, HasDerivAt (fun s => θ (τ, s)) (fderiv ℝ θ (τ, s) (0, 1)) s := fun τ s =>
    (hθs.differentiable (by simp) (τ, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s τ).prodMk (hasDerivAt_id s))
  have hc : Continuous fun x => fderiv ℝ θ x (0, 1) :=
    (hθs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, fderiv ℝ θ (τ, 0) (0, 1) ≠ 0 := fun τ hτ h1 => by
    have h2 := (hg.mdifferentiableAt (x := θ (τ, 0)) (by simp)).hasMFDerivAt.comp (0 : ℝ)
      (hd τ 0).hasFDerivAt.hasMFDerivAt
    have h3 := mfderiv_comp (0 : ℝ) (g := fun x => D (τ, x)) (f := g)
      ((hD.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
    have h4 : g ∘ (fun s => θ (τ, s)) =ᶠ[𝓝 0] (fun x => D (τ, x)) ∘ g :=
      ((Continuous.prodMk_right τ).tendsto (0 : ℝ)).eventually (he τ hτ)
    rw [← h4.mfderiv_eq, h2.mfderiv, h1] at h3
    exact hgd (ContinuousLinearMap.ext_ring (hDi τ hτ ((DFunLike.congr_fun h3 (1 : ℝ)).symm.trans
      (((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (θ (τ, 0))) (smul_zero (1 : ℝ))).trans
        (map_zero _)).trans (map_zero _).symm))))
  have hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ θ (τ, 0) (0, 1) := fun τ hτ => by
    by_contra hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hτ.1
      (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
      (show (0 : ℝ) ∈ Icc (fderiv ℝ θ (τ, 0) (0, 1)) (fderiv ℝ θ (0, 0) (0, 1)) from
        ⟨not_lt.1 hle, ((hd 0 0).unique ((hasDerivAt_id 0).congr_of_eventuallyEq h0)).symm ▸
          zero_le_one⟩)
    exact hne r ⟨hr.1, hr.2.trans hτ.2⟩ hr0
  refine ⟨θ, hθs, hθ0, h0.and ?_⟩
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
  have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (τ, 0), 0 < fderiv ℝ θ x (0, 1) ∧ g (θ x) = D (x.1, g x.2) :=
    (hc.tendsto (τ, (0 : ℝ)) |>.eventually (lt_mem_nhds (hpos τ hτ))).and (he τ hτ)
  filter_upwards [(continuous_swap.tendsto ((0 : ℝ), τ)).eventually h1] with x hx
  exact ⟨(hd x.2 x.1).deriv ▸ hx.1, hx.2⟩

/-- **Changes of parameter along the boundary**, for a curve which is given on an interval. -/
theorem exists_reparam_family {g : ℝ → F} (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc (-1) 1))
    (hgb : ∀ s ∈ Icc (-1 : ℝ) 1, g s ∈ (𝓡∂ 2).boundary F)
    (hgd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc (-1) 1) 0 ≠ 0) {D : ℝ × F → F}
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ D) (hD0 : ∀ x, D (0, x) = x)
    (hDb : ∀ τ, ∀ x ∈ (𝓡∂ 2).boundary F, D (τ, x) ∈ (𝓡∂ 2).boundary F)
    (hDi : ∀ τ ∈ Icc (0 : ℝ) 1, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => D (τ, x)) (g 0)))
    (hDg : ∀ τ ∈ Icc (0 : ℝ) 1, D (τ, g 0) = g 0) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ τ ∈ Icc (0 : ℝ) 1, θ (τ, 0) = 0) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), θ (0, s) = s ∧ ∀ τ ∈ Icc (0 : ℝ) 1, |θ (τ, s)| ≤ 1 ∧
        0 < deriv (fun s => θ (τ, s)) s ∧ g (θ (τ, s)) = D (τ, g s) := by
  -- the curve, slowed down outside a neighbourhood of the point
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  have hχ : ∀ s, χ s * s ∈ Icc (-1 : ℝ) 1 := fun s => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg χ.nonneg]
    rcases le_total |s| 1 with hs | hs
    · exact mul_le_one₀ χ.le_one (abs_nonneg s) hs
    · rw [χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_mul]
      exact zero_le_one
  have hχ1 : ∀ {s : ℝ}, |s| ≤ 1 / 4 → χ s * s = s := fun {s} hs => by
    rw [χ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]), one_mul]
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ 1 / 4 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
  have he : (fun s => g (χ s * s)) =ᶠ[𝓝 0] g := hsmall.mono fun s hs => congrArg g (hχ1 hs)
  obtain ⟨θ, hθ, hθ0, h⟩ := exists_reparam_family_of_contMDiff (g := fun s => g (χ s * s))
    (hg.comp_contMDiff (χ.contDiff.mul contDiff_id).contMDiff hχ) (fun s => hgb _ (hχ s))
    (by
      rwa [he.mfderiv_eq, ← mfderivWithin_of_mem_nhds
        (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)]) hD hD0 hDb
    (by rwa [mul_zero]) (by simpa using hDg)
  have hθs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, |θ (τ, s)| < 1 / 4 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    refine ((hθ.continuous.comp continuous_swap).abs.tendsto ((0 : ℝ), τ)).eventually
      (gt_mem_nhds ?_)
    simp [hθ0 τ hτ]
  refine ⟨θ, hθ, hθ0, ?_⟩
  filter_upwards [h, hθs, hsmall] with s h1 h2 h3
  refine ⟨h1.1, fun τ hτ => ⟨(h2 τ hτ).le.trans (by norm_num), (h1.2 τ hτ).1, ?_⟩⟩
  simpa only [hχ1 (h2 τ hτ).le, hχ1 h3] using (h1.2 τ hτ).2

end MixedLemmas.Skein

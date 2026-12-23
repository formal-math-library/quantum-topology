import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The ratio of two functions that vanish along a curve

Two plane valued functions on a convex set that vanish along a curve through a point, the second
with derivative of rank two there, are near the point related by the linear map that intertwines
their derivatives: the quotient of the first by the image of the second tends to one. The set may
have the point on its boundary and the curve may be tangent to the boundary there.
-/

noncomputable section

open Set Filter Asymptotics
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuously differentiable function on a convex set is strictly differentiable at each of
its points within the set. -/
theorem isLittleO_sub_of_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set E} {φ : E → V} {z : E} (hφ : ContDiffOn ℝ 1 φ S) (hS : UniqueDiffOn ℝ S)
    (hconv : Convex ℝ S) (hz : z ∈ S) :
    (fun p : E × E => φ p.1 - φ p.2 - fderivWithin ℝ φ S z (p.1 - p.2)) =o[𝓝[S ×ˢ S] (z, z)]
      fun p => p.1 - p.2 := by
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hφ.continuousOn_fderivWithin hS le_rfl z hz) (Metric.closedBall_mem_nhds _ hε))
  rw [nhdsWithin_prod_eq]
  filter_upwards [prod_mem_prod (inter_mem_nhdsWithin S (Metric.ball_mem_nhds z hδ))
    (inter_mem_nhdsWithin S (Metric.ball_mem_nhds z hδ))] with p hp
  refine (hconv.inter (convex_ball z δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fderivWithin ℝ φ S) (fun y hy => ?_) (fun y hy => ?_) hp.2 hp.1
  · exact ((hφ.differentiableOn one_ne_zero y hy.1).hasFDerivWithinAt).mono inter_subset_left
  · have h := hball ⟨hy.2, hy.1⟩
    rwa [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at h

variable [FiniteDimensional ℝ E]

/-- Of two functions that vanish along a curve and are strictly differentiable within a set at a
point of it, the second with kernel the line of the velocity, the first divided by the
intertwining image of the second tends to one where the second is not zero. -/
theorem tendsto_div_of_eq_zero_curve {S : Set E} {z v : E} {c : ℝ → E} {t₀ : ℝ}
    (hc0 : c t₀ = z) (hc : HasStrictDerivAt c v t₀) (hcS : ∀ᶠ t in 𝓝 t₀, c t ∈ S) (hv : v ≠ 0)
    {f g : E → ℂ} {A B : E →L[ℝ] ℂ}
    (hf : (fun p : E × E => f p.1 - f p.2 - A (p.1 - p.2)) =o[𝓝[S ×ˢ S] (z, z)]
      fun p => p.1 - p.2)
    (hg : (fun p : E × E => g p.1 - g p.2 - B (p.1 - p.2)) =o[𝓝[S ×ˢ S] (z, z)]
      fun p => p.1 - p.2)
    (hf0 : ∀ᶠ t in 𝓝 t₀, f (c t) = 0) (hg0 : ∀ᶠ t in 𝓝 t₀, g (c t) = 0)
    (hker : ∀ u, B u = 0 → ∃ a : ℝ, u = a • v)
    {T : ℂ →L[ℝ] ℂ} (hT : Function.Injective T) (hAB : A = T.comp B) :
    Tendsto (fun y => f y / T (g y)) (𝓝[S ∩ {y | g y ≠ 0}] z) (𝓝 1) := by
  obtain ⟨lam, hlam⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  let σ : ℝ → ℝ := fun t => lam (c t)
  have hσ : HasStrictDerivAt σ 1 t₀ :=
    hlam ▸ lam.hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hc
  set τ := hσ.localInverse σ 1 t₀ one_ne_zero
  have hz : σ t₀ = lam z := by rw [← hc0]
  -- the point of the curve on the level of `y`
  let t : E → ℝ := fun y => τ (lam y)
  set l := 𝓝[S ∩ {y | g y ≠ 0}] z
  have hl : l ≤ 𝓝 z := nhdsWithin_le_nhds
  have hlevel : Tendsto (fun y => lam y) l (𝓝 (σ t₀)) :=
    hz ▸ (lam.continuous.tendsto z).mono_left hl
  have ht : Tendsto t l (𝓝 t₀) := by
    have h := hσ.to_localInverse one_ne_zero |>.hasDerivAt.continuousAt.tendsto
    rw [(hσ.eventually_left_inverse one_ne_zero).self_of_nhds] at h
    exact h.comp hlevel
  have hright : ∀ᶠ y in l, σ (t y) = lam y :=
    hlevel.eventually (hσ.eventually_right_inverse one_ne_zero)
  have hP : Tendsto (fun y => c (t y)) l (𝓝 z) :=
    hc0 ▸ hc.hasDerivAt.continuousAt.tendsto.comp ht
  have hpair : Tendsto (fun y => (y, c (t y))) l (𝓝[S ×ˢ S] (z, z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.mono_left hl).prodMk_nhds hP, ?_⟩
    filter_upwards [self_mem_nhdsWithin, ht.eventually hcS] with y hy hyt using ⟨hy.1, hyt⟩
  have hg' : (fun y => g y - B (y - c (t y))) =o[l] fun y => y - c (t y) :=
    (hg.comp_tendsto hpair).congr' (by
      filter_upwards [ht.eventually hg0] with y hy
      simp [hy]) EventuallyEq.rfl
  have hf' : (fun y => f y - A (y - c (t y))) =o[l] fun y => y - c (t y) :=
    (hf.comp_tendsto hpair).congr' (by
      filter_upwards [ht.eventually hf0] with y hy
      simp [hy]) EventuallyEq.rfl
  -- on the hyperplane the derivative of `g` is bounded below
  have hinj : Function.Injective (B.prod lam) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨a, rfl⟩ := hker u (congrArg Prod.fst hu)
    simp [show a = 0 by simpa [hlam] using congrArg Prod.snd hu]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (B.prod lam).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have hBd : (fun y => y - c (t y)) =O[l] fun y => B (y - c (t y)) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hright] with y hy
    have h := hK.le_mul_dist (y - c (t y)) 0
    simp only [map_zero, dist_zero_right, ContinuousLinearMap.coe_coe] at h
    refine h.trans (le_of_eq ?_)
    have h0 : lam (y - c (t y)) = 0 := by rw [map_sub, sub_eq_zero]; exact hy.symm
    simp [Prod.norm_def, h0]
  have hdg : (fun y => y - c (t y)) =O[l] g := by
    have h := hg'.trans_isBigO hBd
    exact hBd.trans (h.right_isBigO_add.congr_right fun y => by ring)
  obtain ⟨K', -, hK'⟩ := LinearMap.exists_antilipschitzWith T.toLinearMap
    (LinearMap.ker_eq_bot.2 hT)
  have hgT : g =O[l] fun y => T (g y) := by
    refine IsBigO.of_bound K' (Eventually.of_forall fun y => ?_)
    simpa [dist_zero_right] using hK'.le_mul_dist (g y) 0
  have hdiff : (fun y => f y - T (g y)) =o[l] fun y => T (g y) := by
    have h := (hf'.sub ((T.isBigO_comp _ l).trans_isLittleO hg')).congr_left
      (f₂ := fun y => f y - T (g y)) fun y => by
        simp only [hAB, ContinuousLinearMap.comp_apply, map_sub]
        abel
    exact h.trans_isBigO (hdg.trans hgT)
  refine (add_zero (1 : ℂ) ▸ tendsto_const_nhds.add hdiff.tendsto_div_nhds_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hne : T (g y) ≠ 0 := fun h => hy.2 (hT (by rw [h, map_zero]))
  field_simp
  ring

end Canon

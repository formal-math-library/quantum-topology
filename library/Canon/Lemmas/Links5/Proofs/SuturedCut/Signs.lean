/-
Functions with the same signs on a level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Rate
import Mathlib.Analysis.Calculus.Implicit

/-!
# Functions with the same signs on a level

If two functions have the same signs on the zeros of a third one, and one of them is transversal
there, then at a common zero it increases in each direction along the level in which the other one
does.

## Main definitions

* `Links5.SuturedCut.rate`: the rate of change along a tangent vector.

## Main results

* `Links5.SuturedCut.rate_pos_of_sign_iff`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon

noncomputable section

namespace Links5.SuturedCut

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {h s σ : E → ℝ}
  {h' s' σ' : E →L[ℝ] ℝ} {x v : E}

/-- A function that does not fall along a level where another one rises has a derivative that is
not negative in the directions along the level in which that of the other one is positive. -/
theorem apply_nonneg_of_level (hh : HasStrictFDerivAt h h' x) (hs : HasFDerivAt s s' x)
    (hσ : HasFDerivAt σ σ' x) (h0 : h' ≠ 0) (hv : h' v = 0) (hσv : 0 < σ' v)
    (hsσ : ∀ᶠ y in 𝓝 x, h y = h x → σ x < σ y → s x ≤ s y) : 0 ≤ s' v := by
  have hr : h'.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective
    fun h => h0 (ContinuousLinearMap.coe_injective h))
  set c : ℝ → E := fun t => hh.implicitFunction h h' hr (h x) (t • ⟨v, hv⟩)
  have hc0 : c 0 = x := by simp [c]
  have hline : HasDerivAt (fun t : ℝ => t • (⟨v, hv⟩ : h'.ker)) ⟨v, hv⟩ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨v, hv⟩ : h'.ker)
  have hc : HasDerivAt c v 0 := (hh.to_implicitFunction hr).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)
  have hlevel : ∀ᶠ t in 𝓝 (0 : ℝ), h (c t) = h x := by
    have h1 : Tendsto (fun t : ℝ => (h x, t • (⟨v, hv⟩ : h'.ker))) (𝓝 0) (𝓝 (h x, 0)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using hline.continuousAt.tendsto)
    exact h1.eventually (hh.map_implicitFunction_eq hr)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), h (c t) = h x → σ x < σ (c t) → s x ≤ s (c t) := by
    have h1 := hc.continuousAt.tendsto
    rw [hc0] at h1
    exact h1.eventually hsσ
  have hslope : ∀ {f : E → ℝ} {f' : E →L[ℝ] ℝ}, HasFDerivAt f f' x →
      Tendsto (fun t => t⁻¹ * (f (c t) - f x)) (𝓝[>] 0) (𝓝 (f' v)) := fun hf => by
    simpa [hc0] using (hf.comp_hasDerivAt_of_eq 0 hc hc0.symm).tendsto_slope_zero_right
  refine ge_of_tendsto (hslope hs) ?_
  filter_upwards [(hslope hσ).eventually (lt_mem_nhds hσv), self_mem_nhdsWithin,
    nhdsWithin_le_nhds hlevel, nhdsWithin_le_nhds hnear] with t h1 (ht : 0 < t) h2 h3
  exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2
    (h3 h2 (sub_pos.1 (pos_of_mul_pos_right h1 (inv_nonneg.2 ht.le)))))

/-- The derivative is even positive if the function is transversal to the level. -/
theorem apply_pos_of_level (hh : HasStrictFDerivAt h h' x) (hs : HasFDerivAt s s' x)
    (hσ : HasFDerivAt σ σ' x) (hreg : Surjective (h'.prod s')) (hv : h' v = 0) (hσv : 0 < σ' v)
    (hsσ : ∀ᶠ y in 𝓝 x, h y = h x → σ x < σ y → s x ≤ s y) : 0 < s' v := by
  obtain ⟨w, hw⟩ := hreg (0, -1)
  obtain ⟨u, hu⟩ := hreg (1, 0)
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hw hu
  have h0 : h' ≠ 0 := by
    rintro rfl
    simp at hu
  set t := σ' v / (2 * (|σ' w| + 1))
  have ht : 0 < t := by positivity
  have htw : t * |σ' w| < σ' v := by
    have : t * (2 * (|σ' w| + 1)) = σ' v := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg (σ' w)]
  have key := apply_nonneg_of_level (v := v + t • w) hh hs hσ h0 (by simp [hv, hw.1]) (by
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith [neg_abs_le (σ' w)]) hsσ
  rw [map_add, map_smul, hw.2, smul_eq_mul] at key
  linarith

end Space

section Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The rate of change of the function `f` at `x` along the tangent vector `v`. -/
abbrev rate (f : N → ℝ) (x : N) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  differential (𝓡 3) 𝓘(ℝ, ℝ) f x v

/-- The rate of change of a product. -/
theorem rate_mul {f g : N → ℝ} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (v : EuclideanSpace ℝ (Fin 3)) :
    rate (fun y => f y * g y) x v = f x * rate g x v + g x * rate f x v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v

/-- The rate of change of a difference. -/
theorem rate_sub {f g : N → ℝ} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (v : EuclideanSpace ℝ (Fin 3)) :
    rate (fun y => f y - g y) x v = rate f x v - rate g x v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.sub hg.hasMFDerivAt).mfderiv v

/-- The rate of change of a multiple. -/
theorem rate_const_mul {f : N → ℝ} {x : N} (c : ℝ) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (v : EuclideanSpace ℝ (Fin 3)) : rate (fun y => c * f y) x v = c * rate f x v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.const_smul c).mfderiv v

/-- The derivative of a smooth function in a chart. -/
theorem hasStrictFDerivAt_chart {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : N → Y}
    {x : N} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, Y) ∞ f x) :
    HasStrictFDerivAt (f ∘ (extChartAt (𝓡 3) x).symm) (differential (𝓡 3) 𝓘(ℝ, Y) f x)
      (extChartAt (𝓡 3) x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  have e : differential (𝓡 3) 𝓘(ℝ, Y) f x =
      fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x x) := by
    refine (hf.mdifferentiableAt (by simp)).mfderiv.trans ?_
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  rw [e]
  exact ContDiffAt.hasStrictFDerivAt h (by simp)

/-- **Functions with the same signs on a level** both increase, at a common zero, in each direction
along the level in which one of them does, if the other is transversal there. -/
theorem rate_pos_of_sign_iff {h s σ : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hsσ : ∀ y, h y = 0 → (0 < s y ↔ 0 < σ y) ∧ (s y = 0 ↔ σ y = 0)) {x : N} (hx : h x = 0)
    (hsx : s x = 0)
    (hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : rate h x v = 0) (hσv : 0 < rate σ x v) :
    0 < rate s x v := by
  have hex := extChartAt_to_inv (I := 𝓡 3) x
  have hpair := (hasStrictFDerivAt_chart (hh.prodMk_space hs x)).hasFDerivAt.unique
    ((hasStrictFDerivAt_chart (hh x)).prodMk (hasStrictFDerivAt_chart (hs x))).hasFDerivAt
  refine apply_pos_of_level (hasStrictFDerivAt_chart (hh x))
    (hasStrictFDerivAt_chart (hs x)).hasFDerivAt (hasStrictFDerivAt_chart (hσ x)).hasFDerivAt
    (hpair ▸ hreg) hv hσv (.of_forall fun y hy hσy => ?_)
  simp only [comp_apply, hex, hx, hsx, (hsσ x hx).2.1 hsx] at hy hσy ⊢
  exact ((hsσ _ hy).1.2 hσy).le

end Manifold

end Links5.SuturedCut

end

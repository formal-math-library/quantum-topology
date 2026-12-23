/-
The zeros of odd theta functions on a compact Riemann surface.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Bidifferential
import Canon.Lemmas.TopologicalRecursion.PrimeForm.LogDerivative

/-!
# The zeros of odd theta functions

Let `a` take the values of the Abel map and let the theta function `ϑ[μ, ν]` be odd.  If the
function `ϑ[μ, ν] (a p - a q)` vanishes at two different points, then it vanishes identically in `p`
or in `q`: its logarithmic derivative with respect to `q` is bounded there.

## Main result

* `TopologicalRecursion.IsAbelMap.thetaWithCharacteristic_ne_zero`.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations
open RiemannSurface (thetaWithCharacteristic)
open Checks.RiemannTheta (differentiable_thetaWithCharacteristic)
open scoped Topology Manifold Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {a : X → Fin g → ℂ} {μ ν : Fin g → ℂ}

/-- Zeros of a theta function at the differences of values of the Abel map. -/
theorem theta_sub_eq_zero_iff (hτ : τ.IsSymm) {l l' w w' : Fin g → ℂ}
    (hl : l - w ∈ periodLattice τ) (hl' : l' - w' ∈ periodLattice τ) :
    thetaWithCharacteristic τ μ ν (l - l') = 0 ↔ thetaWithCharacteristic τ μ ν (w - w') = 0 := by
  rw [← thetaWithCharacteristic_add_eq_zero_iff hτ (sub_mem hl hl') (w - w')]
  refine Eq.congr (congrArg _ ?_) rfl
  abel

/-- **The Bergman kernel in two coordinates** is the mixed second derivative of the logarithm of a
theta function. -/
theorem exists_hasDerivAt_kernelCoeff (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    {K : X → X → ℂ} (hK : IsNormalised h.isMarking K) (h0 : thetaWithCharacteristic τ μ ν 0 = 0)
    {p q : X} (hpq : p ≠ q) (hq : ∃ r, thetaWithCharacteristic τ μ ν (a r - a q) ≠ 0)
    {H I : ℂ → Fin g → ℂ} (hH : ∀ᶠ z in 𝓝 (chartAt ℂ p p), (∀ k, HasDerivAt (fun z => H z k)
      (chartCoeff (η k) p z) z) ∧ a ((chartAt ℂ p).symm z) - H z ∈ periodLattice τ)
    (hI : ∀ᶠ z in 𝓝 (chartAt ℂ q q), (∀ k, HasDerivAt (fun z => I z k)
      (chartCoeff (η k) q z) z) ∧ a ((chartAt ℂ q).symm z) - I z ∈ periodLattice τ) :
    ∃ R : ℂ → ℂ → ℂ, ∀ᶠ x : ℂ × ℂ in 𝓝 (chartAt ℂ p p, chartAt ℂ q q),
      (thetaWithCharacteristic τ μ ν (H x.1 - I x.2) ≠ 0 →
        deriv (fun w => thetaWithCharacteristic τ μ ν (H x.1 - I w)) x.2 /
          thetaWithCharacteristic τ μ ν (H x.1 - I x.2) = -R x.1 x.2) ∧
      HasDerivAt (fun z => R z x.2)
        (-kernelCoeff K (chartMem p) (chartMem q) x.1 x.2) x.1 := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  have hd := differentiable_thetaWithCharacteristic hτ' μ ν
  have hs : ∀ y : X, (chartAt ℂ y).symm (chartAt ℂ y y) = y := fun y =>
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have hsc : ∀ y : X, Tendsto (chartAt ℂ y).symm (𝓝 (chartAt ℂ y y)) (𝓝 y) := fun y => by
    have h1 := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
    rwa [ContinuousAt, hs] at h1
  choose! v hv hv' using fun q (hq : ∃ p, thetaWithCharacteristic τ μ ν (a p - a q) ≠ 0) =>
    exists_logDeriv_eq h ha hK h0 hq
  have hnz : ∀ᶠ w in 𝓝 (chartAt ℂ q q),
      ∃ r, thetaWithCharacteristic τ μ ν (a r - a ((chartAt ℂ q).symm w)) ≠ 0 := by
    obtain ⟨r, hr⟩ := hq
    have h1 : ∀ {w}, a ((chartAt ℂ q).symm w) - I w ∈ periodLattice τ →
        (thetaWithCharacteristic τ μ ν (a r - a ((chartAt ℂ q).symm w)) = 0 ↔
          thetaWithCharacteristic τ μ ν (a r - I w) = 0) := fun hw =>
      theta_sub_eq_zero_iff hτ (by rw [sub_self]; exact zero_mem _) hw
    have h2 : ContinuousAt (fun w => thetaWithCharacteristic τ μ ν (a r - I w)) (chartAt ℂ q q) :=
      hd.continuous.continuousAt.comp (continuousAt_const.sub (continuousAt_pi.2 fun k =>
        (hI.self_of_nhds.1 k).continuousAt))
    have h3 := h1 hI.self_of_nhds.2
    rw [hs] at h3
    filter_upwards [h2.eventually_ne fun h4 => hr (h3.2 h4), hI] with w hw hwI
    exact ⟨r, fun h4 => hw ((h1 hwI.2).1 h4)⟩
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  refine ⟨fun z w => (v ((chartAt ℂ q).symm w) ((chartAt ℂ p).symm z) -
    latticeForm τ (fun k => η k ((chartAt ℂ q).symm w)) (H z - I w)) *
      deriv (chartAt ℂ ((chartAt ℂ q).symm w) ∘ (chartAt ℂ q).symm) w, ?_⟩
  have ht : ∀ y : X, ∀ᶠ z in 𝓝 (chartAt ℂ y y), z ∈ (chartAt ℂ y).target := fun y =>
    (chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)
  filter_upwards [(hH.and ((ht p).and ((hsc p).eventually (hU.mem_nhds hpU)))).prod_nhds
    (hI.and (hnz.and ((ht q).and ((hsc q).eventually (hV.mem_nhds hqV)))))]
    with x ⟨⟨hz, hzt, hzU⟩, hw, hwq, hwt, hwV⟩
  set q' := (chartAt ℂ q).symm x.2
  refine ⟨fun hne => ?_, ?_⟩
  · have h1 := hv q' hwq ((chartAt ℂ p).symm x.1) fun h1 =>
      hne ((theta_sub_eq_zero_iff hτ hz.2 hw.2).1 h1)
    have h2 : H x.1 + (a q' - I x.2) - a q' = H x.1 - I x.2 := by abel
    rw [periodicLog_sub_eq h (w := H x.1 + (a q' - I x.2)) _ (by
      rw [← sub_sub]
      exact sub_mem hz.2 hw.2) (by rwa [h2]), h2] at h1
    have h3 := (hd (H x.1 - I x.2)).hasFDerivAt.comp_hasDerivAt x.2
      (hasDerivAt_pi.2 fun k => (hw.1 k).const_sub (H x.1 k))
    have h4 : (fun k => -chartCoeff (η k) q x.2) =
        (-deriv (chartAt ℂ q' ∘ (chartAt ℂ q).symm) x.2) • fun k => η k q' := by
      ext k
      rw [Pi.smul_apply, smul_eq_mul, neg_mul, mul_comm]
      rfl
    rw [h4, map_smul, smul_eq_mul] at h3
    refine (congrArg (· / _) h3.deriv).trans ?_
    rw [← h1]
    ring
  · refine ((hv' q' hwq p (fun k z => H z k - I x.2 k) x.1 hzt (hUV.ne_of_mem hzU hwV) fun k =>
      (hz.1 k).sub_const _).mul_const _).congr_deriv ?_
    rw [neg_mul]
    refine congrArg Neg.neg ?_
    refine Eq.trans ?_ (kernelCoeff_eq hK.symm (chartMem p) (chartMem q) hwt).symm
    exact congrArg (· * _) (formOf_eq_chartCoeff _ hzt).symm

/-- **Zeros.** If an odd theta function vanishes at the difference of two points of the curve, then
it vanishes identically in one of them. -/
theorem IsAbelMap.thetaWithCharacteristic_ne_zero (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    (hodd : ∀ w, thetaWithCharacteristic τ μ ν (-w) = -thetaWithCharacteristic τ μ ν w) {p q : X}
    (hpq : p ≠ q) (hp : ∃ r, thetaWithCharacteristic τ μ ν (a r - a p) ≠ 0)
    (hq : ∃ r, thetaWithCharacteristic τ μ ν (a r - a q) ≠ 0) :
    thetaWithCharacteristic τ μ ν (a p - a q) ≠ 0 := by
  intro hzero
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  obtain ⟨K, hK⟩ := FurtherTheory.Marking.exists_isNormalised h.isMarking
  have h0 : thetaWithCharacteristic τ μ ν 0 = 0 := by
    have h1 := hodd 0
    rw [neg_zero] at h1
    exact self_eq_neg.1 h1
  have hs : ∀ y : X, (chartAt ℂ y).symm (chartAt ℂ y y) = y := fun y =>
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  obtain ⟨H', hH'⟩ := ha p
  obtain ⟨I', hI'⟩ := ha q
  set H : ℂ → Fin g → ℂ := fun z k => H' k z
  set I : ℂ → Fin g → ℂ := fun z k => I' k z
  have hH : ∀ᶠ z in 𝓝 (chartAt ℂ p p), (∀ k, HasDerivAt (fun z => H z k)
      (chartCoeff (η k) p z) z) ∧ a ((chartAt ℂ p).symm z) - H z ∈ periodLattice τ := hH'
  have hI : ∀ᶠ z in 𝓝 (chartAt ℂ q q), (∀ k, HasDerivAt (fun z => I z k)
      (chartCoeff (η k) q z) z) ∧ a ((chartAt ℂ q).symm z) - I z ∈ periodLattice τ := hI'
  obtain ⟨R, hR⟩ := exists_hasDerivAt_kernelCoeff h ha hK h0 hpq hq hH hI
  set k := Function.uncurry (kernelCoeff K (chartMem p) (chartMem q))
  have hk : ContinuousAt k (chartAt ℂ p p, chartAt ℂ q q) :=
    continuousAt_kernelCoeff hK (mem_chart_target ℂ p) (mem_chart_target ℂ q)
      ((hs p).trans_ne (hpq.trans_eq (hs q).symm))
  set C := ‖k (chartAt ℂ p p, chartAt ℂ q q)‖ + 1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hR.and (hk.norm.eventually_le_const (lt_add_one _)))
  rw [← ball_prod_same] at hball
  have hp0 := mem_ball_self (x := chartAt ℂ p p) hε
  have hq0 := mem_ball_self (x := chartAt ℂ q q) hε
  have hph := hH.self_of_nhds.2
  have hqh := hI.self_of_nhds.2
  rw [hs] at hph hqh
  obtain ⟨z, ⟨hz, hz'⟩, hzε⟩ := (((ha.eventually_ne hτ hτ' hq p).and
    (mem_nhdsWithin_of_mem_nhds hH)).and (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (chartAt ℂ p p) hε))).exists
  have hφ : ∀ z, AnalyticAt ℂ (fun w => thetaWithCharacteristic τ μ ν (H z - I w))
      (chartAt ℂ q q) := fun z => by
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [hI] with w hw
    exact (differentiable_thetaWithCharacteristic hτ' μ ν _).comp w
      ((differentiableAt_pi.2 fun k => (hw.1 k).differentiableAt).const_sub (H z))
  have hzq : thetaWithCharacteristic τ μ ν (H z - I (chartAt ℂ q q)) ≠ 0 := fun h1 =>
    hz ((theta_sub_eq_zero_iff hτ hz'.2 hqh).2 h1)
  have hne : ∀ᶠ w in 𝓝[≠] (chartAt ℂ q q),
      thetaWithCharacteristic τ μ ν (H (chartAt ℂ p p) - I w) ≠ 0 := by
    filter_upwards [ha.eventually_ne hτ hτ' hp q, mem_nhdsWithin_of_mem_nhds hI] with w hw hw' h1
    refine hw ?_
    rw [← neg_sub, hodd, neg_eq_zero]
    exact (theta_sub_eq_zero_iff hτ hph hw'.2).2 h1
  -- the logarithmic derivative at the zero is bounded
  refine not_eventually_norm_le (hφ (chartAt ℂ p p)) ((theta_sub_eq_zero_iff hτ hph hqh).1 hzero)
    ?_ (‖deriv (fun w => thetaWithCharacteristic τ μ ν (H z - I w)) (chartAt ℂ q q) /
      thetaWithCharacteristic τ μ ν (H z - I (chartAt ℂ q q))‖ + 1 + C * ‖chartAt ℂ p p - z‖) ?_
  · exact hne
  · have h1 := ((hφ z).deriv.fun_div (hφ z) hzq).continuousAt
    filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (chartAt ℂ q q) hε),
      mem_nhdsWithin_of_mem_nhds (h1.norm.eventually_le_const (lt_add_one _)),
      mem_nhdsWithin_of_mem_nhds ((hφ z).continuousAt.eventually_ne hzq)] with w hw hwε hw1 hwz
    have h2 : ‖R (chartAt ℂ p p) w - R z w‖ ≤ C * ‖chartAt ℂ p p - z‖ :=
      (convex_ball _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => R z w)
        (f' := fun z => -k (z, w)) (fun z hz => (hball (z, w) ⟨hz, hwε⟩).1.2.hasDerivWithinAt)
        (fun z hz => (norm_neg _).trans_le (hball (z, w) ⟨hz, hwε⟩).2) hzε hp0
    have h3 := (hball (chartAt ℂ p p, w) ⟨hp0, hwε⟩).1.1 hw
    have h4 := (hball (z, w) ⟨hzε, hwε⟩).1.1 hwz
    rw [h4, norm_neg] at hw1
    rw [h3, norm_neg]
    calc ‖R (chartAt ℂ p p) w‖ = ‖R z w + (R (chartAt ℂ p p) w - R z w)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hw1 h2)

end TopologicalRecursion

end

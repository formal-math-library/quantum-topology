import Canon.Lemmas.RefinedNotions.AngledVolume.LaplaceBound
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Quadratic
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Continuation
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Partition values that are Laplace transforms

The partition values of the fully balanced shapes of a triangulation may be, up to the exponential
of a quadratic function of the angles, the values of the Laplace transform of a function `J` at a
linear form of the angles.  The same is then asked of their continuation to the reachable angles.
If a Laplace transform of `J` is unbounded, it is enough that this holds near some reachable angles,
and the linear form is gauge invariant.

## Main definitions

* `QuantumTeichmuller.IsLaplaceKernel`: the conditions on `J`.
* `OrderedTriangulation.IsServed`: the partition values are Laplace transforms of `J`.

## Main results

* `OrderedTriangulation.isServed_of_eventually`
* `OrderedTriangulation.IsServed.isGaugeInvariant`
-/

noncomputable section

open Complex Filter Function MeasureTheory RefinedNotions.AngledVolume Set Topology
open FurtherNotions.KnotTriangulations QuantisationTheory.FiveTwo
open scoped Real SchwartzMap

namespace QuantumTeichmuller

/-- The Laplace transform of `J ħ` for `ħ = Q⁻²`. -/
def laplaceAt (J : ℝ → ℝ → ℂ) (Q s : ℝ) : ℂ :=
  laplace (J (Q ^ 2)⁻¹) √(Q ^ 2)⁻¹ s

theorem laplaceAt_eq (J : ℝ → ℝ → ℂ) (Q s : ℝ) :
    laplaceAt J Q s = ∫ x : ℝ, J (Q ^ 2)⁻¹ x * Real.exp (-(x * s) / √(Q ^ 2)⁻¹) := by
  simp [laplaceAt, laplace]

/-- The Laplace transforms of `J` converge on `(-π, π)` and one of them tends to infinity at both
ends. -/
structure IsLaplaceKernel (J : ℝ → ℝ → ℂ) : Prop where
  /-- The function is continuous. -/
  continuous : ∀ ħ > 0, Continuous (J ħ)
  /-- The Laplace transforms converge absolutely. -/
  integrable : ∀ Q s : ℝ, 0 < Q → |s| < π →
    Integrable fun x : ℝ => J (Q ^ 2)⁻¹ x * Real.exp (-(x * s) / √(Q ^ 2)⁻¹)
  /-- The Laplace transform at `b = 1` is unbounded at the ends. -/
  tendsto : ∀ s : ℝ, |s| = π → Tendsto (fun s => ‖laplaceAt J 2 s‖) (𝓝[Ioo (-π) π] s) atTop

theorem IsLaplaceKernel.analyticOnNhd {J : ℝ → ℝ → ℂ} (hJ : IsLaplaceKernel J) {Q : ℝ}
    (hQ : 0 < Q) : AnalyticOnNhd ℝ (laplaceAt J Q) (Ioo (-π) π) := fun s hs => by
  obtain ⟨r, hr, hr'⟩ := exists_between (abs_lt.2 hs)
  have hr0 : |r| < π := by rwa [abs_of_nonneg ((abs_nonneg _).trans hr.le)]
  have h1 := hJ.integrable Q (-r) hQ (by rwa [abs_neg])
  have h2 := hJ.integrable Q r hQ hr0
  rw [← zero_add (-r), ← one_mul (-r)] at h1
  rw [← zero_add r, ← one_mul r] at h2
  have h := analyticOnNhd_laplace (hJ.continuous _ (by positivity)) h1 h2 s (abs_lt.1 hr)
  simp only [ofReal_zero, ofReal_one, zero_add, one_mul] at h
  exact h

namespace OrderedTriangulation

variable {X : OrderedTriangulation} {J : ℝ → ℝ → ℂ} {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ}
  {P : (X.Tet × Fin 3 → ℝ) → ℝ}

/-- Reachable angles with all weights `2π`. -/
def IsReachableBalanced (X : OrderedTriangulation) (a : X.Tet → Fin 3 → ℝ) : Prop :=
  X.IsReachable a ∧ ∀ d, weightForm X d a = 2 * π

theorem Shape.IsFullyBalanced.isReachableBalanced {α : X.Shape} (h : α.IsFullyBalanced) :
    X.IsReachableBalanced α.angle :=
  ⟨α.isReachable, fun d => (weightForm_angle X d α).trans (h d).2⟩

/-- The continued partition value at the angles `a` is the value of the Laplace transform of `J` at
`l a`, with the phase `P a`. -/
def IsServedAt (X : OrderedTriangulation) (J : ℝ → ℝ → ℂ) (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (P : (X.Tet × Fin 3 → ℝ) → ℝ) (a : X.Tet → Fin 3 → ℝ) : Prop :=
  |l a| < π ∧ ∀ (b : ℂ) (Q : ℝ) (F : (X.Tet → Fin 3 → ℝ) → ℂ), 0 < Q → b + b⁻¹ = (Q : ℂ) →
    X.IsValueFunction b F →
      F a = exp ((Q ^ 2 * P (uncurry a) : ℝ) * I) * laplaceAt J Q (l a)

/-- The continued partition values at the reachable angles with weights `2π` are the values of the
Laplace transforms of `J` at the linear form `l`, with the phases given by the quadratic function
`P`. -/
structure IsServed (X : OrderedTriangulation) (J : ℝ → ℝ → ℂ) (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (P : (X.Tet × Fin 3 → ℝ) → ℝ) : Prop where
  /-- The phase is quadratic. -/
  degree : HasPolynomialDegree 2 P
  /-- The partition values. -/
  value : ∀ a, X.IsReachableBalanced a → X.IsServedAt J l P a

theorem hasPolynomialDegree_angles (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    HasPolynomialDegree 1 fun x : X.Tet × Fin 3 → ℝ => l (curry x) :=
  hasPolynomialDegree_linearMap (l ∘ₗ (LinearEquiv.curry ℝ ℝ X.Tet (Fin 3)).toLinearMap)

/-- **It is enough to know the values near some reachable angles.** -/
theorem isServed_of_eventually (hJ : IsLaplaceKernel J) (hX : X.IsRigid) (hc : X.IsClosed)
    (hP : HasPolynomialDegree 2 P) {a₀ : X.Tet → Fin 3 → ℝ} (h₀ : X.IsReachable a₀)
    (h : ∀ a, X.IsReachableBalanced a → ∀ᶠ s : ℝ in 𝓝 0, X.IsServedAt J l P (a₀ + s • (a - a₀))) :
    X.IsServed J l P := by
  refine ⟨hP, fun a ha => ?_⟩
  let g : ℝ → X.Tet → Fin 3 → ℝ := fun t => a₀ + t • (a - a₀)
  have hg : Continuous fun t => l (g t) := by
    simp only [g, map_add, map_smul, smul_eq_mul]
    fun_prop
  have hcont : ∀ (T : Set ℝ) (b : ℂ) (Q : ℝ) (F : (X.Tet → Fin 3 → ℝ) → ℂ), IsPreconnected T →
      (0 : ℝ) ∈ T → T ⊆ Icc 0 1 → (∀ t ∈ T, |l (g t)| < π) → 0 < Q → b + b⁻¹ = (Q : ℂ) →
      X.IsValueFunction b F →
      ∀ t ∈ T, F (g t) = exp ((Q ^ 2 * P (uncurry (g t)) : ℝ) * I) * laplaceAt J Q (l (g t)) := by
    intro T b Q F hT h0 hT1 hlt hQ hb hF
    refine ((hF.analytic _ _ h₀ ha.1).mono hT1).eqOn_of_preconnected_of_eventuallyEq
      (fun t ht => ?_) hT h0 ((h a ha).mono fun t ht => ht.2 b Q F hQ hb hF)
    have hga : ∀ i : X.Tet × Fin 3, AnalyticAt ℝ (fun t => uncurry (g t) i) t := fun i =>
      analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    have hgl : AnalyticAt ℝ (fun t => l (g t)) t := by
      simp only [g, map_add, map_smul, smul_eq_mul]
      exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    obtain ⟨p, -, hp⟩ := hP
    have hPa : AnalyticAt ℝ (fun t => Q ^ 2 * P (uncurry (g t))) t := by
      simp only [← hp]
      exact analyticAt_const.mul (AnalyticAt.aeval_mvPolynomial hga p)
    exact ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      (((ofRealCLM.analyticAt _).comp hPa).mul analyticAt_const)).mul
        (AnalyticAt.comp (g := laplaceAt J Q) (f := fun t => l (g t))
          (hJ.analyticOnNhd hQ _ (abs_lt.1 (hlt t ht))) hgl)
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, |l (g t)| < π := by
    by_contra! hex
    have hcpt : IsCompact (Icc (0 : ℝ) 1 ∩ {t | π ≤ |l (g t)|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hg.abs)
    obtain ⟨T, ⟨hT, hπT⟩, hmin⟩ := hcpt.exists_isLeast hex
    have hT0 : 0 < T := hT.1.lt_of_ne fun e => by
      rw [← e] at hπT
      exact (not_le.2 (h a ha).self_of_nhds.1) hπT
    have hlt : ∀ t ∈ Ico 0 T, |l (g t)| < π := fun t ht => not_le.1 fun h' =>
      (not_le.2 ht.2) (hmin ⟨⟨ht.1, ht.2.le.trans hT.2⟩, h'⟩)
    have hmem : T ∈ closure (Ico 0 T) := by
      rw [closure_Ico hT0.ne]
      exact ⟨hT0.le, le_rfl⟩
    have hTπ : |l (g T)| = π := le_antisymm
      (closure_minimal (fun t ht => (hlt t ht).le) (isClosed_le hg.abs continuous_const) hmem) hπT
    obtain ⟨F, hF⟩ := exists_valueFunction (b := 1) (Q := 2) hX hc two_pos (by norm_num)
    have hf := hcont (Ico 0 T) 1 2 F isPreconnected_Ico ⟨le_rfl, hT0⟩
      (fun t ht => ⟨ht.1, ht.2.le.trans hT.2⟩) hlt two_pos (by norm_num) ⟨hF.1, hF.2⟩
    have : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have h1 : Tendsto (fun t => ‖F (g t)‖) (𝓝[Ico 0 T] T) (𝓝 ‖F (g T)‖) :=
      ((hF.2 _ _ h₀ ha.1 T hT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
    have hl : Tendsto (fun t => l (g t)) (𝓝[Ico 0 T] T) (𝓝[Ioo (-π) π] (l (g T))) :=
      tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto T).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => abs_lt.1 (hlt t ht)⟩
    refine not_tendsto_nhds_of_tendsto_atTop ((hJ.tendsto _ hTπ).comp hl) ‖F (g T)‖ (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hf t ht, norm_mul, norm_exp_ofReal_mul_I, one_mul, comp_apply]
  have h1 : g 1 = a := by simp [g]
  refine ⟨h1 ▸ hlt 1 ⟨zero_le_one, le_rfl⟩, fun b Q F hQ hb hF => ?_⟩
  have := hcont (Icc 0 1) b Q F isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ subset_rfl hlt hQ hb hF 1
    ⟨zero_le_one, le_rfl⟩
  rwa [h1] at this

/-- It is enough to know the partition values of the fully balanced shapes, if there are any. -/
theorem isServed_of_isFullyBalanced (hJ : IsLaplaceKernel J) (hX : X.IsRigid) {α : X.Shape}
    (hα : α.IsFullyBalanced) (hP : HasPolynomialDegree 2 P)
    (h : ∀ β : X.Shape, β.IsFullyBalanced → |l β.angle| < π ∧ ∀ (b : ℂ) (Q : ℝ), 0 < Q →
      b + b⁻¹ = (Q : ℂ) → β.HasPartitionValue b
        (exp ((Q ^ 2 * P (uncurry β.angle) : ℝ) * I) * laplaceAt J Q (l β.angle))) :
    X.IsServed J l P := by
  refine isServed_of_eventually hJ hX hα.isClosed hP α.isReachable fun a ha => ?_
  filter_upwards [α.eventually_pos (a - α.angle)] with s hs
  let β : X.Shape := ⟨α.angle + s • (a - α.angle), hs, sum_add_smul_sub α.sum_angle ha.1.1 s⟩
  have hβ : β.IsFullyBalanced := Shape.isFullyBalanced_iff.2 ⟨hα.isClosed, fun d => by
    rw [← weightForm_angle]
    simp only [β, map_add, map_smul, map_sub, ha.2, weightForm_angle, (hα d).2, sub_self, smul_zero,
      add_zero]⟩
  exact ⟨(h β hβ).1, fun b Q F hQ hb hF =>
    tendsto_nhds_unique (hF.value β).2.2.2.1 ((h β hβ).2 b Q hQ hb).2.2.2.1⟩

/-- The partition values of the fully balanced shapes. -/
theorem IsServed.hasPartitionValue (h : X.IsServed J l P) (hX : X.IsRigid) {α : X.Shape}
    (hα : α.IsFullyBalanced) {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    α.HasPartitionValue b
      (exp ((Q ^ 2 * P (uncurry α.angle) : ℝ) * I) * laplaceAt J Q (l α.angle)) := by
  obtain ⟨F, h1, h2⟩ := exists_valueFunction hX hα.isClosed hQ hb
  exact (h.value _ hα.isReachableBalanced).2 b Q F hQ hb ⟨h1, h2⟩ ▸ h1 α

/-- The linear form is gauge invariant. -/
theorem IsServed.isGaugeInvariant (hJ : IsLaplaceKernel J) (hX : X.IsRigid) {α : X.Shape}
    (hα : α.IsFullyBalanced) (h : X.IsServed J l P) : X.IsGaugeInvariant l := by
  rw [isGaugeInvariant_iff_gaugeChange]
  intro g hg
  set w : X.Tet → Fin 3 → ℝ := fun t j => π * X.cyclicDiff t (X.pairSum g t) j with hw
  by_contra hne
  have hmem : l α.angle ∈ Ioo (-π) π := abs_lt.1 (h.value _ hα.isReachableBalanced).1
  have hsum : ∀ t, ∑ j, w t j = 0 := fun t => by
    simp only [hw, cyclicDiff, Fin.sum_univ_three, show (0 : Fin 3) - 1 = 2 by decide,
      show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
      show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) - 1 = 1 by decide]
    ring
  have hev : ∀ᶠ s : ℝ in 𝓝 0,
      ‖laplaceAt J 2 (l α.angle + s * l w)‖ = ‖laplaceAt J 2 (l α.angle)‖ := by
    filter_upwards [α.eventually_pos w] with s hs
    let β : X.Shape := ⟨fun t j => α.angle t j + s * w t j, hs, fun t => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero, α.sum_angle]⟩
    have hg' : α.IsBasedGaugeEquivalent β 0 (0 + ∑ x : X.Tet × TuraevViro.TetEdge,
        (s • g) (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π)) := by
      refine ⟨s • g, fun d hd => by simp [hg d hd], fun t j => ?_, rfl⟩
      have e : ∀ k, X.pairSum (s • g) t k = s * X.pairSum g t k := fun k => by
        simp only [pairSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
      simp only [β, hw, cyclicDiff, e]
      ring
    have hβ : β.IsFullyBalanced := by
      refine Shape.isFullyBalanced_iff.2 ⟨hα.isClosed, fun d => ?_⟩
      rw [← weightForm_angle, isGaugeInvariant_weightForm d _ _ _ _ hg', weightForm_angle, (hα d).2]
    have key := hg'.norm_eq hX (b := 1) two_pos (by norm_num)
      (h.hasPartitionValue hX hα two_pos (by norm_num))
      (h.hasPartitionValue hX hβ two_pos (by norm_num))
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul, one_mul] at key
    rw [key]
    congr 2
    have e : β.angle = α.angle + s • w := rfl
    rw [e, map_add, map_smul, smul_eq_mul]
  set N : ℝ → ℝ := fun s => (laplaceAt J 2 s).re ^ 2 + (laplaceAt J 2 s).im ^ 2 with hN
  have hNn : ∀ s, N s = ‖laplaceAt J 2 s‖ ^ 2 := fun s => by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have hNa : AnalyticOnNhd ℝ N (Ioo (-π) π) := fun s hs => by
    have h := hJ.analyticOnNhd two_pos s hs
    exact (((reCLM.analyticAt _).comp h).pow 2).add (((imCLM.analyticAt _).comp h).pow 2)
  have hconst : EqOn N (fun _ => N (l α.angle)) (Ioo (-π) π) := by
    refine hNa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo hmem ?_
    have ht : Tendsto (fun s => (s - l α.angle) / l w) (𝓝 (l α.angle)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [ht.eventually hev] with s hs
    rw [div_mul_cancel₀ _ hne, add_sub_cancel] at hs
    rw [hNn, hNn, hs]
  have hπ : (𝓝[Ioo (-π) π] π).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by linarith [Real.pi_pos])]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hlim := hJ.tendsto π (abs_of_pos Real.pi_pos)
  obtain ⟨s, hs, hs'⟩ := ((hlim.eventually_gt_atTop ‖laplaceAt J 2 (l α.angle)‖).and
    self_mem_nhdsWithin).exists
  have := hconst hs'
  simp only [hNn] at this
  exact hs.ne' ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this)

end OrderedTriangulation

end QuantumTeichmuller

end

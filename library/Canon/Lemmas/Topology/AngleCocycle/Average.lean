/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.AngleCocycle.Log
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Continuous cocycles of compact simply connected groups with values in the circle

For a compact, simply connected group a continuous cocycle with values in the circle in degree
two, with coefficients in the functions on a simply connected space with an action fixing a
point, is a continuous coboundary: a lift to a real cocycle is averaged over the group.

## Main results

* `AngleCocycle.exists_coboundary_action`: degree two, on a space with an action.
-/

open MeasureTheory Set

noncomputable section

namespace AngleCocycle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- A continuous real function with values in the integers on a preconnected space is
constant. -/
theorem eq_of_coe_eq_zero {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {r : A → ℝ}
    (hr : Continuous r) (h : ∀ a, (r a : UnitAddCircle) = 0) (a b : A) : r a = r b :=
  congrFun (UnitAddCircle.lift_unique hr continuous_const (fun x => by rw [h x, h b]) (a₀ := b)
    rfl) a

variable [MeasurableSpace G] [BorelSpace G]

omit [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] in
/-- The Haar probability measure of a compact group is invariant on the right. -/
theorem isMulRightInvariant_haarMeasure :
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)).IsMulRightInvariant := by
  set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hp : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  refine ⟨fun g => ?_⟩
  have : IsProbabilityMeasure (μ.map (· * g)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

omit [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] in
/-- The average of a continuous family of real functions is continuous. -/
theorem continuous_average {Z : Type*} [TopologicalSpace Z] {r : G → Z → ℝ}
    (hr : Continuous fun q : Z × G => r q.2 q.1) :
    Continuous fun z => ∫ g, r g z ∂(Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G))
    := by
  set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hp : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hi : ∀ z, Integrable (fun g => r g z) μ := fun z =>
    (hr.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hd : Continuous fun q : Z × G => ‖r q.2 q.1 - r q.2 z₀‖ :=
    (hr.sub (hr.comp (continuous_const.prodMk continuous_snd))).norm
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z g => ‖r g z - r g z₀‖ < ε / 2) fun g _ =>
      (hd.tendsto (z₀, g)).eventually_lt_const (by simp; positivity)
  filter_upwards [h] with z hz
  rw [dist_eq_norm, ← integral_sub (hi z) (hi z₀)]
  calc ‖∫ g, (r g z - r g z₀) ∂μ‖ ≤ (ε / 2) * μ.real univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun g =>
          (hz g (mem_univ g)).le)
    _ < ε := by rw [probReal_univ, mul_one]; linarith

/-- **Degree two on a space with an action.** -/
theorem exists_coboundary_action {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) {c : G → G → X → UnitAddCircle}
    (hc : Continuous fun q : G × G × X => c q.1 q.2.1 q.2.2)
    (h : ∀ g h k x, c h k x - c (g * h) k x + c g (h * k) x - c g h (k • x) = 0) :
    ∃ s : G → X → UnitAddCircle, Continuous (fun q : G × X => s q.1 q.2) ∧
      ∀ g h x, c g h x = s h x - s (g * h) x + s g (h • x) := by
  have := SimplyConnectedSpace.prod (X := G) (Y := X)
  have := SimplyConnectedSpace.prod (X := G) (Y := G × X)
  have := SimplyConnectedSpace.prod (X := G) (Y := G × G × X)
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (c 1 1 x₀)
  obtain ⟨R, hR, -, hRc⟩ := UnitAddCircle.exists_continuous_lift hc ((1 : G), (1 : G), x₀) e₀ he₀
  let r : G → G → X → ℝ := fun g h x => R (g, h, x)
  have hrq : ∀ {A : Type} [TopologicalSpace A] {f₁ f₂ : A → G} {f₃ : A → X},
      Continuous f₁ → Continuous f₂ → Continuous f₃ →
      Continuous fun a => r (f₁ a) (f₂ a) (f₃ a) := fun h₁ h₂ h₃ =>
    hR.comp (h₁.prodMk (h₂.prodMk h₃))
  have hδ : ∀ g h k x, r h k x - r (g * h) k x + r g (h * k) x - r g h (k • x) = 0 := by
    intro g₁ h₁ k₁ x₁
    have h0 := eq_of_coe_eq_zero
      (r := fun q : G × G × G × X => r q.2.1 q.2.2.1 q.2.2.2 - r (q.1 * q.2.1) q.2.2.1 q.2.2.2 +
        r q.1 (q.2.1 * q.2.2.1) q.2.2.2 - r q.1 q.2.1 (q.2.2.1 • q.2.2.2))
      ((((hrq (by fun_prop) (by fun_prop) (by fun_prop)).sub
        (hrq (by fun_prop) (by fun_prop) (by fun_prop))).add
        (hrq (by fun_prop) (by fun_prop) (by fun_prop))).sub
        (hrq (by fun_prop) (by fun_prop) (by fun_prop)))
      (fun q => by simp [r, hRc, h]) (g₁, h₁, k₁, x₁) (1, 1, 1, x₀)
    rw [h0]
    simp [hx₀]
  have hright := isMulRightInvariant_haarMeasure (G := G)
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  refine ⟨fun g x => ((∫ w, r w g x ∂μ : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp (continuous_average (r := fun w (q : G × X) => r w q.1 q.2)
      (hrq continuous_snd continuous_fst.fst continuous_fst.snd)), fun g h₁ x => ?_⟩
  have hi : ∀ f : G → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun w => r (w * g) h₁ x) μ :=
    hi _ (hrq (by fun_prop) (by fun_prop) (by fun_prop))
  have i2 : Integrable (fun w => r w (g * h₁) x) μ :=
    hi _ (hrq continuous_id continuous_const continuous_const)
  have i3 : Integrable (fun w => r w g (h₁ • x)) μ :=
    hi _ (hrq continuous_id continuous_const continuous_const)
  have he : ∫ w, (r g h₁ x - r (w * g) h₁ x + r w (g * h₁) x - r w g (h₁ • x)) ∂μ = 0 := by
    simp [hδ]
  have j1 : Integrable (fun w => r g h₁ x - r (w * g) h₁ x) μ := (integrable_const _).sub i1
  have j2 : Integrable (fun w => r g h₁ x - r (w * g) h₁ x + r w (g * h₁) x) μ := j1.add i2
  rw [integral_sub j2 i3, integral_add j1 i2, integral_sub (integrable_const _) i1, integral_const,
    probReal_univ, one_smul, integral_mul_right_eq_self (fun w => r w h₁ x) g] at he
  rw [← AddCircle.coe_sub, ← AddCircle.coe_add, ← hRc (g, h₁, x)]
  congr 1
  change r g h₁ x = _
  linarith

end AngleCocycle

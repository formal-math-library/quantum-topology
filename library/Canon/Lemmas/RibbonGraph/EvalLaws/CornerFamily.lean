/-
The ribbon of a leg spliced with a family of curves of the chart of its coupon.
-/
import Canon.Lemmas.RibbonGraph.Tail.FineMoving

/-!
# Splicing the ribbon of a leg with a family of curves of the chart

The ribbon of a leg of a coupon is spliced, between the times `δ` and `2 * δ` after it has
reached the coupon, with the image under the chart of the tail of the coupon of a curve of the
chart that starts at the point of attachment with the speed of the leg across the base. For a
smooth family of such curves, numbered by `u ∈ [0, 1]`, one window serves all the curves and
all small widths: the spliced curves cross the base of the coupon monotonically in the window,
their spliced framings are not tangent to them on the arc of the splice, and they stay near the
point of attachment.

* `RibbonGraphB.deriv_prodMk_eq_fderiv`: the velocity of a curve of a smooth family.
* `RibbonGraphB.exists_pos_forall_mem_Icc_of_eventually`: one size for all parameters of
  `[0, 1]`, from sizes that serve the parameters near each point.
* `RibbonGraphB.Diagram.TailSystem.exists_window_mono_frame_of_chartFamily`: the window.
* `RibbonGraphB.Diagram.TailSystem.exists_window_dist_lt_of_chartFamily`: the spliced curves
  stay near the point of attachment.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The velocity of the curve `t ↦ F (u, t)` of a smooth family is the derivative of the family
in the second direction. -/
theorem deriv_prodMk_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (u t : ℝ) :
    deriv (fun t => F (u, t)) t = fderiv ℝ F (u, t) (0, 1) := by
  have h1 : HasFDerivAt F (fderiv ℝ F (u, t)) (u, t) :=
    (hF.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => ((u, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  exact (h1.comp_hasDerivAt t h2).deriv

/-- The velocities of the curves of a smooth family depend continuously on the curve and the
time. -/
theorem continuous_deriv_prodMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    Continuous fun z : ℝ × ℝ => deriv (fun t => F (z.1, t)) z.2 := by
  have h : (fun z : ℝ × ℝ => deriv (fun t => F (z.1, t)) z.2) =
      fun z : ℝ × ℝ => fderiv ℝ F z (0, 1) := by
    funext z
    exact deriv_prodMk_eq_fderiv hF z.1 z.2
  rw [h]
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

/-- **One size for all parameters of `[0, 1]`.** If a property of a positive size and a
parameter passes to smaller sizes, and every parameter of `[0, 1]` has a size that serves all
parameters near it, then one size serves all parameters of `[0, 1]`. -/
theorem exists_pos_forall_mem_Icc_of_eventually {P : ℝ → ℝ → Prop}
    (hmono : ∀ u η η', 0 < η' → η' ≤ η → P η u → P η' u)
    (h : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ᶠ u in 𝓝 u₀, P η u) :
    ∃ η > 0, ∀ u ∈ Icc (0 : ℝ) 1, P η u := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ η > 0, ∀ u ∈ S, P η u)
    ⟨1, one_pos, fun u hu => absurd hu (notMem_empty u)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨η, hη, hT⟩
    exact ⟨η, hη, fun u hu => hT u (hST hu)⟩
  · rintro S T ⟨η, hη, hS⟩ ⟨η', hη', hT⟩
    refine ⟨min η η', lt_min hη hη', fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact hmono u η _ (lt_min hη hη') (min_le_left _ _) (hS u hu)
    · exact hmono u η' _ (lt_min hη hη') (min_le_right _ _) (hT u hu)
  · intro u₀ hu₀
    obtain ⟨η, hη, hev⟩ := h u₀ hu₀
    exact ⟨{u | P η u}, mem_nhdsWithin_of_mem_nhds hev, η, hη, fun u hu => hu⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {W : Diagram A B}

namespace TailSystem

variable (τ : W.TailSystem)

/-- The ribbon of a leg reaches the coupon at the image of the point of attachment under the
chart of the tail. -/
theorem legPath_zero_eq_chart (ℓ : W.graph.Leg) :
    W.legPath ℓ 0 = (τ ℓ.coupon).chart (W.legBase ℓ) := by
  rw [W.legPath_zero, W.strand_legEnd, (τ ℓ.coupon).chart_eq_plaque (W.legBase_mem_unitSquare ℓ)]

/-- The velocity at the time `0` of the image under the chart of a curve of the chart that
starts at the point of attachment of a leg with the speed of the leg across the base. -/
theorem deriv_chart_comp_zero (ℓ : W.graph.Leg) {κ : ℝ → ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (h0 : κ 0 = W.legBase ℓ) (h1 : (deriv κ 0).2 = -outward ℓ.top * τ.legSpeed ℓ) :
    deriv (fun t => (τ ℓ.coupon).chart (κ t)) 0 =
      (deriv κ 0).1 • fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0) +
        (-outward ℓ.top * τ.legSpeed ℓ) • fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1) := by
  have hK : HasFDerivAt (τ ℓ.coupon).chart (fderiv ℝ (τ ℓ.coupon).chart (κ 0)) (κ 0) :=
    ((τ ℓ.coupon).chart_contDiff.differentiable (by simp) _).hasFDerivAt
  have hd : HasDerivAt κ (deriv κ 0) 0 := (hκ.differentiable (by simp) 0).hasDerivAt
  have hc : HasDerivAt (fun t => (τ ℓ.coupon).chart (κ t))
      (fderiv ℝ (τ ℓ.coupon).chart (κ 0) (deriv κ 0)) 0 := hK.comp_hasDerivAt 0 hd
  rw [hc.deriv, h0, fderiv_apply_eq_partials, h1]

/-- The value of the form of a leg on a tangent vector of the chart at the point of attachment
with the speed of the leg across the base. -/
theorem legForm_partials (ℓ : W.graph.Leg) (a : ℝ) :
    τ.legForm ℓ (a • fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0) +
      (-outward ℓ.top * τ.legSpeed ℓ) • fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1)) =
      τ.legSpeed ℓ * det3 (fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1)) (τ.legNormal ℓ) := by
  have ho := outward_mul_self ℓ.top
  rw [τ.legForm_apply]
  generalize fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0) = K₁
  generalize fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1) = K₂
  generalize τ.legNormal ℓ = N
  have e1 : det3 K₁ (a • K₁ + (-outward ℓ.top * τ.legSpeed ℓ) • K₂) N =
      -outward ℓ.top * τ.legSpeed ℓ * det3 K₁ K₂ N := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e1]
  linear_combination (τ.legSpeed ℓ * det3 K₁ K₂ N) * ho

/-- The form of a leg takes the same value on the velocity with which the ribbon of the leg
reaches the coupon. -/
theorem legForm_deriv_legPath_zero (ℓ : W.graph.Leg) :
    τ.legForm ℓ (deriv (W.legPath ℓ) 0) =
      τ.legSpeed ℓ * det3 (fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1)) (τ.legNormal ℓ) := by
  obtain ⟨-, a, ha⟩ := τ.legSpeed_spec ℓ
  have hg0 := (W.hasDerivAt_legPath ℓ 0).deriv
  rw [mul_zero, add_zero, ha] at hg0
  rw [hg0, τ.legForm_partials ℓ a]

/-- **One window for the ribbon of a leg spliced with a family of curves of the chart.** Let
`Ĉ (u, ·)` be a smooth family of curves of the chart of the tail of the coupon of the leg `ℓ`
that, for `u ∈ [0, 1]`, start at the point of attachment of the leg with the speed of the leg
across the base. Then there is a window `η₁` such that for all `u ∈ [0, 1]` and all widths `δ`
with `2 * δ ≤ η₁`, the ribbon of the leg spliced with the image of `Ĉ (u, ·)` under the chart
crosses the base of the coupon monotonically in the window, and on the arc of the splice the
framing of the ribbon spliced with the normal vector of the chart is not tangent to it. -/
theorem exists_window_mono_frame_of_chartFamily (ℓ : W.graph.Leg) {Ĉ : ℝ × ℝ → ℝ × ℝ}
    (hĈ : ContDiff ℝ ∞ Ĉ) (h0 : ∀ u ∈ Icc (0 : ℝ) 1, Ĉ (u, 0) = W.legBase ℓ)
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1,
      (deriv (fun t => Ĉ (u, t)) 0).2 = -outward ℓ.top * τ.legSpeed ℓ) :
    ∃ η₁ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ η₁ →
      (∀ t ∈ Icc (-η₁) η₁, 0 < τ.legForm ℓ (deriv (spliced δ (W.legPath ℓ)
        (fun t => (τ ℓ.coupon).chart (Ĉ (u, t)))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ
        ![deriv (spliced δ (W.legPath ℓ) (fun t => (τ ℓ.coupon).chart (Ĉ (u, t)))) t,
          spliced δ (W.legFramePath ℓ)
            (fun t => chartNormal (τ ℓ.coupon).chart (Ĉ (u, t))) t] := by
  have hK := (τ ℓ.coupon).chart_contDiff
  have hKĈ : ContDiff ℝ ∞ fun z : ℝ × ℝ => (τ ℓ.coupon).chart (Ĉ z) := hK.comp hĈ
  have hNĈ : Continuous fun z : ℝ × ℝ => chartNormal (τ ℓ.coupon).chart (Ĉ z) :=
    ((contDiff_chartNormal hK).comp hĈ).continuous
  have hgd : Continuous (deriv (W.legPath ℓ)) :=
    (W.contDiff_legPath ℓ).continuous_deriv (by simp)
  have hgF : Continuous (W.legFramePath ℓ) := (W.contDiff_legFramePath ℓ).continuous
  have hcd := continuous_deriv_prodMk hKĈ
  have hĈu : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => Ĉ (u, t) := fun u =>
    hĈ.comp (contDiff_const.prodMk contDiff_id)
  set φ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (τ.legForm ℓ) with hφ
  set ψ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (det3Last (fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0))
      (fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1))) with hψ
  -- the velocity of the curves of the family at the time `0`
  have hc0 : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun t => (τ ℓ.coupon).chart (Ĉ (u, t))) 0 =
      (deriv (fun t => Ĉ (u, t)) 0).1 • fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0) +
        (-outward ℓ.top * τ.legSpeed ℓ) •
          fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1) := fun u hu =>
    τ.deriv_chart_comp_zero ℓ (hĈu u) (h0 u hu) (h1 u hu)
  have key : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 →
      ∀ δ, 0 < δ → 2 * δ ≤ η →
      (∀ t ∈ Icc (-η) η, 0 < τ.legForm ℓ (deriv (spliced δ (W.legPath ℓ)
        (fun t => (τ ℓ.coupon).chart (Ĉ (u, t)))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ
        ![deriv (spliced δ (W.legPath ℓ) (fun t => (τ ℓ.coupon).chart (Ĉ (u, t)))) t,
          spliced δ (W.legFramePath ℓ)
            (fun t => chartNormal (τ ℓ.coupon).chart (Ĉ (u, t))) t] := by
    intro u₀ hu₀
    obtain ⟨η₁, hη₁, hev⟩ := eventually_spliced_mono_frame (X := ℝ) (x₀ := u₀)
      (g := fun _ => W.legPath ℓ) (c := fun u t => (τ ℓ.coupon).chart (Ĉ (u, t)))
      (gF := fun _ => W.legFramePath ℓ)
      (cF := fun u t => chartNormal (τ ℓ.coupon).chart (Ĉ (u, t)))
      (φ := fun _ => φ) (ψ := fun _ => ψ)
      ((φ.continuous.comp (hgd.comp continuous_snd)).continuousAt)
      ((φ.continuous.comp hcd).continuousAt)
      ((ψ.continuous.comp (hgd.comp continuous_snd)).continuousAt)
      ((ψ.continuous.comp hcd).continuousAt)
      ((ψ.continuous.comp (hgF.comp continuous_snd)).continuousAt)
      ((ψ.continuous.comp hNĈ).continuousAt)
      ((φ.continuous.comp (hgF.comp continuous_snd)).continuousAt)
      ((φ.continuous.comp hNĈ).continuousAt)
      (τ.legForm_deriv_zero ℓ).1
      (by
        show τ.legForm ℓ _ = τ.legForm ℓ _
        rw [hc0 u₀ hu₀, τ.legForm_partials, τ.legForm_deriv_legPath_zero])
      (det3_deriv_zero τ ℓ).1
      (by
        show det3 _ _ _ = 0
        rw [hc0 u₀ hu₀]
        generalize fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (1, 0) = K₁
        generalize fderiv ℝ (τ ℓ.coupon).chart (W.legBase ℓ) (0, 1) = K₂
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring)
      (det3_frame_zero_pos τ ℓ).1
      (by
        show 0 < det3 _ _ (chartNormal (τ ℓ.coupon).chart (Ĉ (u₀, 0)))
        rw [h0 u₀ hu₀]
        exact τ.det3_legNormal_pos ℓ)
    refine ⟨η₁, hη₁, ?_⟩
    filter_upwards [hev] with u hu hu01 δ hδ h2δ
    exact hu ((W.contDiff_legPath ℓ).differentiable (by simp))
      ((hK.comp (hĈu u)).differentiable (by simp))
      (by rw [h0 u hu01]; exact τ.legPath_zero_eq_chart ℓ) δ hδ h2δ
  obtain ⟨η, hη, hall⟩ := exists_pos_forall_mem_Icc_of_eventually
    (P := fun η u => u ∈ Icc (0 : ℝ) 1 → ∀ δ, 0 < δ → 2 * δ ≤ η →
      (∀ t ∈ Icc (-η) η, 0 < τ.legForm ℓ (deriv (spliced δ (W.legPath ℓ)
        (fun t => (τ ℓ.coupon).chart (Ĉ (u, t)))) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ), LinearIndependent ℝ
        ![deriv (spliced δ (W.legPath ℓ) (fun t => (τ ℓ.coupon).chart (Ĉ (u, t)))) t,
          spliced δ (W.legFramePath ℓ)
            (fun t => chartNormal (τ ℓ.coupon).chart (Ĉ (u, t))) t])
    (fun u η η' hη' hle hP hu δ hδ h2δ =>
      ⟨fun t ht => (hP hu δ hδ (h2δ.trans hle)).1 t
        ⟨by linarith [ht.1], ht.2.trans hle⟩, (hP hu δ hδ (h2δ.trans hle)).2⟩) key
  exact ⟨η, hη, fun u hu => hall u hu hu⟩

/-- **The spliced curves stay near the point of attachment.** For a smooth family `Ĉ (u, ·)` of
curves of the chart that start, for `u ∈ [0, 1]`, at the point of attachment of the leg `ℓ`,
the ribbon of the leg spliced with the image of `Ĉ (u, ·)` under the chart is as near to the
end of the ribbon as wanted, for all small times, all `u ∈ [0, 1]` and all widths. -/
theorem exists_window_dist_lt_of_chartFamily (ℓ : W.graph.Leg) {Ĉ : ℝ × ℝ → ℝ × ℝ}
    (hĈ : ContDiff ℝ ∞ Ĉ) (h0 : ∀ u ∈ Icc (0 : ℝ) 1, Ĉ (u, 0) = W.legBase ℓ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η₂ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ t : ℝ, |t| ≤ η₂ →
      dist (spliced δ (W.legPath ℓ) (fun t => (τ ℓ.coupon).chart (Ĉ (u, t))) t)
        (W.legPath ℓ 0) < ε := by
  have hK := (τ ℓ.coupon).chart_contDiff
  have hKĈ : Continuous fun z : ℝ × ℝ => (τ ℓ.coupon).chart (Ĉ z) := (hK.comp hĈ).continuous
  have hg : Continuous (W.legPath ℓ) := (W.contDiff_legPath ℓ).continuous
  have key : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ᶠ u in 𝓝 u₀, ∀ δ t : ℝ, |t| ≤ η →
      dist (spliced δ (W.legPath ℓ) (fun t => (τ ℓ.coupon).chart (Ĉ (u, t))) t)
        (W.legPath ℓ 0) < ε := by
    intro u₀ hu₀
    exact eventually_dist_spliced_lt (X := ℝ) (x₀ := u₀) (g := fun _ => W.legPath ℓ)
      (c := fun u t => (τ ℓ.coupon).chart (Ĉ (u, t))) (p := W.legPath ℓ 0)
      (hg.comp continuous_snd).continuousAt hKĈ.continuousAt rfl
      (by rw [h0 u₀ hu₀]; exact (τ.legPath_zero_eq_chart ℓ).symm) hε
  exact exists_pos_forall_mem_Icc_of_eventually
    (P := fun η u => ∀ δ t : ℝ, |t| ≤ η →
      dist (spliced δ (W.legPath ℓ) (fun t => (τ ℓ.coupon).chart (Ĉ (u, t))) t)
        (W.legPath ℓ 0) < ε)
    (fun u η η' _ hle hP δ t ht => hP δ t (ht.trans hle)) key

end TailSystem

end Diagram

end RibbonGraphB

end

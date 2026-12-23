/-
The ribbons of a cut diagram along the static curves of a system of tails.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves
import Canon.Lemmas.RibbonGraph.TailIndep.SweepCut

/-!
# The cut ribbons along the static curves

The static curves of a system of tails are the ribbons of the diagram and the continuations of
the legs, run until they come down to the part of the tail of a coupon `c` that a sweep moves.
Away from the ends of their parameter intervals, the ribbons of the diagram cut along the tails
run along these curves: near every interior point of a static curve, a ribbon of the cut diagram
is the static curve in an affine change of the parameter, with a framing that does not depend on
the splicing width, for all small splicing widths. The parameters of the cut ribbon there are
not loose, so the same holds for the diagram cut along every system of a sweep of the tail of
`c`.

## Main results

* `RibbonGraphB.Diagram.TailSystem.exists_cutStrand_eq_staticCurve`: the ribbon of the cut
  diagram along a static curve.
* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_cutStrand_system_eq_staticCurve`: the ribbons
  cut along the systems of a sweep, along a static curve.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- **The cut ribbon along a static curve.** Near an interior point `t` of the parameter
interval of a static curve of a system of tails, a ribbon `r` of the diagram cut along the tails
runs along the static curve: there are an affine change `u ↦ α * u + β` of the parameter, which
maps an interior parameter `u₀` of the cut ribbon to `t`, and a smooth framing `ν'` along the
static curve, transverse to it at `t`, such that for all splicing widths below a bound `δ₂` and
all parameters `u` within `η₁` of `u₀`, the ribbon `r` of the cut diagram is the static curve at
`α * u + β`, its framing is `ν'` there, and the parameter is not loose for the coupon `c`. -/
theorem exists_cutStrand_eq_staticCurve (τ : D.TailSystem) (c : Fin D.graph.coupons) (m : ℝ)
    {z₁ : ℝ} (h0 : 0 ≤ z₁) (i : Fin D.graph.ribbons ⊕ D.graph.Leg) {t : ℝ}
    (ht : t ∈ Ioo 0 (τ.staticEnd c z₁ i)) :
    ∃ (r : Fin D.graph.ribbons) (α β u₀ η₁ δ₂ : ℝ) (ν' : ℝ → ℝ × ℝ × ℝ),
      α ≠ 0 ∧ u₀ ∈ Ioo (0 : ℝ) 1 ∧ α * u₀ + β = t ∧ 0 < η₁ ∧ 0 < δ₂ ∧ ContDiff ℝ ∞ ν' ∧
      LinearIndependent ℝ ![deriv (τ.staticCurve i) t, ν' t] ∧
      ∀ δ ∈ Ioo 0 δ₂, ∀ u : ℝ, |u - u₀| < η₁ →
        α * u + β ∈ Ioo 0 (τ.staticEnd c z₁ i) ∧
        ¬τ.IsLooseAt c m z₁ r (τ.cutParam r u) ∧
        τ.cutStrand δ r u = τ.staticCurve i (α * u + β) ∧
        τ.cutFraming δ r u = ν' (α * u + β) := by
  rcases i with r | ℓ
  · -- a ribbon of the diagram
    rw [staticEnd_inl] at ht
    have hk := τ.cutScale_pos r
    have hL := τ.endLead_nonneg (r, false)
    have hL' := τ.endLead_nonneg (r, true)
    have hkdef : τ.cutScale r = 1 + τ.endLead (r, false) + τ.endLead (r, true) := rfl
    have hpar : ∀ u : ℝ, τ.cutParam r u = τ.cutScale r * u + -τ.endLead (r, false) := by
      intro u
      rw [cutParam, hkdef]
      ring
    have hd : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.2 ht.2)
    refine ⟨r, τ.cutScale r, -τ.endLead (r, false), (t + τ.endLead (r, false)) / τ.cutScale r,
      min t (1 - t) / τ.cutScale r, 1, D.framing r, hk.ne',
      ⟨div_pos (by linarith [ht.1]) hk, ?_⟩, ?_,
      div_pos hd hk, one_pos, D.framing_contDiff r, ?_, ?_⟩
    · rw [div_lt_one hk]
      linarith [ht.2]
    · field_simp
      ring
    · exact D.framing_independent r t ⟨ht.1.le, ht.2.le⟩
    · intro δ hδ u hu
      have hmem : τ.cutScale r * u + -τ.endLead (r, false) ∈ Ioo (0 : ℝ) 1 := by
        have h1 : τ.cutScale r * (u - (t + τ.endLead (r, false)) / τ.cutScale r) =
            τ.cutScale r * u + -τ.endLead (r, false) - t := by
          field_simp
          ring
        have h2 : |τ.cutScale r * (u - (t + τ.endLead (r, false)) / τ.cutScale r)| <
            min t (1 - t) := by
          rw [abs_mul, abs_of_pos hk]
          calc τ.cutScale r * |u - (t + τ.endLead (r, false)) / τ.cutScale r|
              < τ.cutScale r * (min t (1 - t) / τ.cutScale r) :=
                mul_lt_mul_of_pos_left hu hk
            _ = min t (1 - t) := by field_simp
        rw [h1, abs_lt] at h2
        have h3 := min_le_left t (1 - t)
        have h4 := min_le_right t (1 - t)
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      refine ⟨by rwa [staticEnd_inl], ?_, ?_, ?_⟩
      · rintro ⟨ℓ, -, t', ht', -, -, hu'⟩
        rw [hpar] at hu'
        rw [hu'] at hmem
        cases h : (D.graph.legEnd ℓ).2
        · rw [h] at hmem
          simp only [level, outward, Bool.false_eq_true, if_false] at hmem
          linarith [hmem.1]
        · rw [h] at hmem
          simp only [level, outward, if_true] at hmem
          linarith [hmem.2]
      · rw [staticCurve_inl, cutStrand, hpar]
        exact τ.cutPath_eq_strand hδ.1 r (by linarith [hmem.1, hδ.1]) (by linarith [hmem.2, hδ.1])
      · rw [cutFraming, hpar]
        exact τ.cutFramePath_eq_framing hδ.1 r (by linarith [hmem.1, hδ.1])
          (by linarith [hmem.2, hδ.1])
  · -- the continuation of a leg
    have hend := τ.staticEnd_inr_le c h0 ℓ
    have hv := τ.legSpeed_pos ℓ
    have hk := τ.cutScale_pos (D.graph.legEnd ℓ).1
    have hoo := outward_mul_self (D.graph.legEnd ℓ).2
    have hvl := τ.legSpeed_mul_lead ℓ
    have hlead : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
      τ.endLead_legEnd ℓ
    -- the time after the end of the ribbon at the parameter `u` of the cut ribbon
    set T : ℝ → ℝ := fun u => τ.lead ℓ + outward (D.graph.legEnd ℓ).2 *
      (τ.cutScale (D.graph.legEnd ℓ).1 * (u - level (D.graph.legEnd ℓ).2)) with hT
    have hpar : ∀ u : ℝ, τ.cutParam (D.graph.legEnd ℓ).1 u =
        level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * T u := by
      intro u
      rw [τ.cutParam_eq _ (D.graph.legEnd ℓ).2, hlead, hT]
      simp only
      rw [mul_add, ← mul_assoc (outward _) (outward _), hoo, one_mul]
      ring
    set α : ℝ := τ.legSpeed ℓ * outward (D.graph.legEnd ℓ).2 *
      τ.cutScale (D.graph.legEnd ℓ).1 with hα
    set β : ℝ := τ.legTime ℓ - α * level (D.graph.legEnd ℓ).2 with hβ
    have hstat : ∀ u : ℝ, τ.legSpeed ℓ * T u = α * u + β := by
      intro u
      rw [hT, hα, hβ]
      simp only
      rw [mul_add, hvl]
      ring
    set q : ℝ := (τ.legTime ℓ - t) / (τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1) with hq
    have hvk : 0 < τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 := mul_pos hv hk
    have hq0 : 0 < q := div_pos (by linarith [ht.2]) hvk
    have hq1 : q < 1 := by
      rw [hq, div_lt_one hvk]
      have h1 := τ.endLead_nonneg ((D.graph.legEnd ℓ).1, false)
      have h2 := τ.endLead_nonneg ((D.graph.legEnd ℓ).1, true)
      have h3 : τ.legTime ℓ ≤ τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 := by
        have hkdef : τ.cutScale (D.graph.legEnd ℓ).1 = 1 +
            τ.endLead ((D.graph.legEnd ℓ).1, false) + τ.endLead ((D.graph.legEnd ℓ).1, true) :=
          rfl
        have h4 : τ.lead ℓ ≤ τ.cutScale (D.graph.legEnd ℓ).1 := by
          rw [hkdef, ← hlead]
          cases (D.graph.legEnd ℓ).2 <;> linarith
        calc τ.legTime ℓ = τ.legSpeed ℓ * τ.lead ℓ := hvl.symm
          _ ≤ τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 :=
            mul_le_mul_of_nonneg_left h4 hv.le
      linarith [ht.1]
    set u₀ : ℝ := level (D.graph.legEnd ℓ).2 - outward (D.graph.legEnd ℓ).2 * q with hu₀
    have hαu₀ : α * u₀ + β = t := by
      have h1 : α * u₀ + β = τ.legTime ℓ -
          (outward (D.graph.legEnd ℓ).2 * outward (D.graph.legEnd ℓ).2) *
            (τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 * q) := by
        rw [hu₀, hβ, hα]
        ring
      rw [h1, hoo, one_mul, hq, mul_div_cancel₀ _ hvk.ne']
      ring
    have hαabs : |α| = τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 := by
      rw [hα, abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hk]
      cases (D.graph.legEnd ℓ).2 <;> simp [outward]
    set d : ℝ := min t (τ.staticEnd c z₁ (.inr ℓ) - t) / 2 with hd
    have hd0 : 0 < d := half_pos (lt_min ht.1 (sub_pos.2 ht.2))
    have hdt : d ≤ t / 2 := by
      rw [hd]
      linarith [min_le_left t (τ.staticEnd c z₁ (.inr ℓ) - t)]
    have hde : d ≤ (τ.staticEnd c z₁ (.inr ℓ) - t) / 2 := by
      rw [hd]
      linarith [min_le_right t (τ.staticEnd c z₁ (.inr ℓ) - t)]
    refine ⟨(D.graph.legEnd ℓ).1, α, β, u₀,
      d / (τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1), t / (4 * τ.legSpeed ℓ),
      fun x => chartNormal (τ ℓ.coupon).chart (τ.legCurve ℓ x), ?_, ?_, hαu₀, div_pos hd0 hvk,
      div_pos ht.1 (by positivity),
      (contDiff_chartNormal (τ ℓ.coupon).chart_contDiff).comp (τ.contDiff_legCurve ℓ), ?_, ?_⟩
    · rw [hα]
      exact mul_ne_zero (mul_ne_zero hv.ne' (outward_ne_zero _)) hk.ne'
    · rw [hu₀]
      cases (D.graph.legEnd ℓ).2
      · simp only [level, outward, Bool.false_eq_true, if_false]
        exact ⟨by linarith, by linarith⟩
      · simp only [level, outward, if_true]
        exact ⟨by linarith, by linarith⟩
    · exact linearIndependent_deriv_chartNormal (K := (τ ℓ.coupon).chart) (σ := τ.legCurve ℓ)
        ((τ ℓ.coupon).chart_contDiff.differentiable (by simp) _)
        ((τ ℓ.coupon).chart_immersion _
          (τ.legCurve_mem_region ℓ ⟨ht.1.le, ht.2.le.trans hend⟩))
        ((τ.contDiff_legCurve ℓ).differentiable (by simp) _) (τ.deriv_legCurve_ne_zero ℓ t)
    · intro δ hδ u hu
      -- the parameter of the static curve stays within `d` of `t`
      have hnear : |α * u + β - t| < d := by
        have h1 : α * u + β - t = α * (u - u₀) := by
          rw [← hαu₀]
          ring
        rw [h1, abs_mul, hαabs]
        calc τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 * |u - u₀|
            < τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1 *
                (d / (τ.legSpeed ℓ * τ.cutScale (D.graph.legEnd ℓ).1)) :=
              mul_lt_mul_of_pos_left hu hvk
          _ = d := by field_simp
      rw [abs_lt] at hnear
      have hmem : α * u + β ∈ Ioo 0 (τ.staticEnd c z₁ (.inr ℓ)) :=
        ⟨by linarith [hnear.1], by linarith [hnear.2]⟩
      -- the time after the end of the ribbon is after the splice
      have hTpos : 2 * δ ≤ T u := by
        have h1 : t / 2 < τ.legSpeed ℓ * T u := by
          rw [hstat]
          linarith [hnear.1]
        have h2 : 2 * δ < t / (2 * τ.legSpeed ℓ) := by
          have := hδ.2
          have e : t / (2 * τ.legSpeed ℓ) = 2 * (t / (4 * τ.legSpeed ℓ)) := by
            field_simp
            ring
          rw [e]
          linarith
        have h3 : t / (2 * τ.legSpeed ℓ) < T u := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        linarith
      have hT0 : 0 < T u := lt_of_lt_of_le (by linarith [hδ.1]) hTpos
      refine ⟨hmem, ?_, ?_, ?_⟩
      · rintro ⟨ℓ', hℓ', t', ht', hlev, hr, hu'⟩
        rw [hpar] at hu'
        by_cases he : (D.graph.legEnd ℓ').2 = (D.graph.legEnd ℓ).2
        · obtain rfl : ℓ' = ℓ := D.graph.legEnd_injective (Prod.ext hr he)
          have htt : T u = t' := by
            have h1 := congrArg (fun x => outward (D.graph.legEnd ℓ').2 * x)
              (add_left_cancel hu')
            rwa [← mul_assoc, ← mul_assoc, hoo, one_mul, one_mul] at h1
          have hz : τ.legLevel ℓ' t' ≤ z₁ := hlev.2
          rw [legLevel, ← htt, hstat, τ.staticEnd_inr_of_eq hℓ'] at *
          linarith [hmem.2]
        · cases h1 : (D.graph.legEnd ℓ').2 <;> cases h2 : (D.graph.legEnd ℓ).2
          · exact he (h1.trans h2.symm)
          · rw [h1, h2] at hu'
            simp only [level, outward, Bool.false_eq_true, if_false, if_true] at hu'
            linarith
          · rw [h1, h2] at hu'
            simp only [level, outward, Bool.false_eq_true, if_false, if_true] at hu'
            linarith
          · exact he (h1.trans h2.symm)
      · rw [cutStrand, hpar, τ.cutPath_eq_splice hδ.1 ℓ (by linarith), τ.splice_of_ge hδ.1 ℓ hTpos,
          staticCurve_inr, cont, hstat]
      · rw [cutFraming, hpar, τ.cutFramePath_eq_spliceFrame hδ.1 ℓ (by linarith),
          τ.spliceFrame_of_ge hδ.1 ℓ hTpos, contFrame, hstat]

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- **The ribbons cut along the systems of a sweep, along a static curve.** Near an interior
point `t` of the parameter interval of a static curve of the system of tails of a sweep, a
ribbon `r` of the diagrams cut along the systems of the sweep runs along the static curve, at
all times and for all squeeze factors: there are an affine change `u ↦ α * u + β` of the
parameter, which maps an interior parameter `u₀` of the cut ribbon to `t`, and a smooth framing
`ν'` along the static curve, transverse to it at `t`, such that for all splicing widths below a
bound `δ₂` and all parameters `u` within `η₁` of `u₀`, the ribbon `r` cut along any system of
the sweep is the static curve at `α * u + β`, with the framing `ν'` there. -/
theorem exists_cutStrand_system_eq_staticCurve (i : Fin D.graph.ribbons ⊕ D.graph.Leg) {t : ℝ}
    (ht : t ∈ Ioo 0 (τ.staticEnd c S.z₁ i)) :
    ∃ (r : Fin D.graph.ribbons) (α β u₀ η₁ δ₂ : ℝ) (ν' : ℝ → ℝ × ℝ × ℝ),
      α ≠ 0 ∧ u₀ ∈ Ioo (0 : ℝ) 1 ∧ α * u₀ + β = t ∧ 0 < η₁ ∧ 0 < δ₂ ∧ ContDiff ℝ ∞ ν' ∧
      LinearIndependent ℝ ![deriv (τ.staticCurve i) t, ν' t] ∧
      ∀ δ ∈ Ioo 0 δ₂, ∀ μ₀ s u : ℝ, |u - u₀| < η₁ →
        α * u + β ∈ Ioo 0 (τ.staticEnd c S.z₁ i) ∧
        ¬τ.IsLooseAt c S.a S.z₁ r (τ.cutParam r u) ∧
        (S.system μ₀ s).cutStrand δ r u = τ.staticCurve i (α * u + β) ∧
        (S.system μ₀ s).cutFraming δ r u = ν' (α * u + β) := by
  obtain ⟨r, α, β, u₀, η₁, δ₂, ν', hα, hu₀, hαu₀, hη₁, hδ₂, hν', hli, h⟩ :=
    τ.exists_cutStrand_eq_staticCurve c S.a
      (S.a_pos.le.trans (S.a_lt.le.trans (S.b_lt.le.trans S.z₀_lt.le))) i ht
  refine ⟨r, α, β, u₀, η₁, δ₂, ν', hα, hu₀, hαu₀, hη₁, hδ₂, hν', hli, fun δ hδ μ₀ s u hu => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h δ hδ u hu
  exact ⟨h1, h2, (S.cutStrand_system μ₀ s hδ.1 h2).trans h3,
    (S.cutFraming_system μ₀ s hδ.1 h2).trans h4⟩

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end

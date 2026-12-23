/-
Near the bases of the coupons, small splicing widths are fine.
-/
import Canon.Lemmas.RibbonGraph.Tail.Near
import Canon.Lemmas.RibbonGraph.Tail.Step

/-!
# Small splicing widths near the bases

For every leg of a ribbon diagram with a system of tails there is a window around the end of the
ribbon of the leg in which, for all small splicing widths, the spliced curve crosses the base of
the coupon monotonically, is framed, lies in the open cube and meets the ribbons of the diagram
only in the ribbon of the leg near its end
(`RibbonGraphB.Diagram.TailSystem.exists_window_local`). The window and the widths serve all
systems of tails of the diagram at once, since the spliced curves do not depend on the tails
near the bases. The spliced curves stay near the end of the ribbon
(`RibbonGraphB.Diagram.TailSystem.eventually_dist_splice_lt`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

/-- The end of the ribbon of a leg lies in the open cube. -/
theorem legPath_zero_mem_openCube (D : Diagram A B) (ℓ : D.graph.Leg) :
    D.legPath ℓ 0 ∈ openCube := by
  rw [D.legPath_zero, D.strand_legEnd]
  exact D.plaque_mem_openCube _ _ (D.legBase_mem_unitSquare ℓ)

/-- The ribbons of a diagram pass near the end of the ribbon of a leg only by that ribbon, near
that end. -/
theorem exists_dist_strand (D : Diagram A B) (ℓ : D.graph.Leg) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ q : ℝ × ℝ × ℝ, dist q (D.legPath ℓ 0) < ε → ∀ r u, u ∈ Icc (0 : ℝ) 1 →
      D.strand r u = q →
        r = (D.graph.legEnd ℓ).1 ∧ |u - level (D.graph.legEnd ℓ).2| ≤ η := by
  have hS : ∀ r, IsCompact {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧
      (r ≠ (D.graph.legEnd ℓ).1 ∨ η ≤ |u - level (D.graph.legEnd ℓ).2|)} := by
    intro r
    have hcl : IsClosed {u : ℝ | r ≠ (D.graph.legEnd ℓ).1 ∨
        η ≤ |u - level (D.graph.legEnd ℓ).2|} := by
      by_cases hr : r = (D.graph.legEnd ℓ).1
      · have : {u : ℝ | r ≠ (D.graph.legEnd ℓ).1 ∨ η ≤ |u - level (D.graph.legEnd ℓ).2|} =
            {u : ℝ | η ≤ |u - level (D.graph.legEnd ℓ).2|} := by
          ext u
          simp [hr]
        rw [this]
        exact isClosed_le continuous_const (by fun_prop)
      · have : {u : ℝ | r ≠ (D.graph.legEnd ℓ).1 ∨ η ≤ |u - level (D.graph.legEnd ℓ).2|} =
            univ := by
          ext u
          simp [hr]
        rw [this]
        exact isClosed_univ
    exact isCompact_Icc.inter_right hcl
  have hK : IsCompact (⋃ r, D.strand r '' {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧
      (r ≠ (D.graph.legEnd ℓ).1 ∨ η ≤ |u - level (D.graph.legEnd ℓ).2|)}) :=
    isCompact_iUnion fun r => (hS r).image (D.strand_contDiff r).continuous
  have hp : D.legPath ℓ 0 ∉ ⋃ r, D.strand r '' {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧
      (r ≠ (D.graph.legEnd ℓ).1 ∨ η ≤ |u - level (D.graph.legEnd ℓ).2|)} := by
    intro h
    obtain ⟨r, u, ⟨hu, hbad⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨rfl, h2⟩ := D.strand_injective r _ u _ hu (level_mem_Icc _)
      (he.trans (D.legPath_zero ℓ))
    rcases h2 with rfl | ⟨ha, -⟩
    · rcases hbad with hbad | hbad
      · exact hbad rfl
      · rw [sub_self, abs_zero] at hbad
        linarith
    · rw [D.graph.annular_legEnd ℓ] at ha
      exact Bool.false_ne_true ha
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hp
  refine ⟨ε, hε, fun q hq r u hu h => ?_⟩
  by_contra hcon
  refine hsub (Metric.mem_ball.2 hq) (mem_iUnion.2 ⟨r, u, ⟨hu, ?_⟩, h⟩)
  by_cases hr : r = (D.graph.legEnd ℓ).1
  · exact Or.inr (le_of_lt (not_le.1 fun hle => hcon ⟨hr, hle⟩))
  · exact Or.inl hr

namespace TailSystem

variable (τ : D.TailSystem)

/-- Around the end of the ribbon of a leg there is a window in which, for all small splicing
widths, the spliced curve crosses the base of the coupon monotonically, and on the arc of the
splice its framing is not tangent to it. -/
theorem exists_window_mono_frame (ℓ : D.graph.Leg) :
    ∃ η₁ > 0, ∀ δ, 0 < δ → 2 * δ ≤ η₁ →
      (∀ t ∈ Icc (-η₁) η₁, 0 < τ.legForm ℓ (deriv (τ.splice δ ℓ) t)) ∧
      ∀ t ∈ Icc 0 (2 * δ),
        LinearIndependent ℝ ![deriv (τ.splice δ ℓ) t, τ.spliceFrame δ ℓ t] := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothStep_le
  obtain ⟨hsp, a, ha⟩ := τ.legSpeed_spec ℓ
  have hdet := τ.det3_legNormal_pos ℓ
  have hleg : 0 < det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
      (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1))
      (D.framing (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2)) := by
    rw [τ.fderiv_chart_legBase]
    exact (D.isLegAt_leg ℓ).2.2
  have hc0 := (τ.hasDerivAt_cont_zero ℓ).deriv
  have hg0 := (D.hasDerivAt_legPath ℓ 0).deriv
  rw [mul_zero, add_zero, ha] at hg0
  have hcF0 := τ.contFrame_zero ℓ
  have hgF0 : D.legFramePath ℓ 0 =
      D.framing (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) := by
    rw [legFramePath, mul_zero, add_zero]
  have hφ := τ.legForm_apply ℓ
  have ho := outward_mul_self ℓ.top
  have h00 : D.legPath ℓ 0 = τ.cont ℓ 0 := by rw [D.legPath_zero, τ.cont_zero]
  have hgD : Differentiable ℝ (D.legPath ℓ) := (D.contDiff_legPath ℓ).differentiable (by simp)
  have hcD : Differentiable ℝ (τ.cont ℓ) := (τ.contDiff_cont ℓ).differentiable (by simp)
  have hgd : Continuous (deriv (D.legPath ℓ)) :=
    (D.contDiff_legPath ℓ).continuous_deriv (by simp)
  have hcd : Continuous (deriv (τ.cont ℓ)) := (τ.contDiff_cont ℓ).continuous_deriv (by simp)
  have hgF : Continuous (D.legFramePath ℓ) := (D.contDiff_legFramePath ℓ).continuous
  have hcF : Continuous (τ.contFrame ℓ) := (τ.contDiff_contFrame ℓ).continuous
  -- the two partial derivatives of the chart at the leg, and the two forms
  generalize fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0) = K₁ at hdet hleg hc0 hg0 hφ
  generalize fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1) = K₂ at hdet hleg hc0 hg0
  rw [← hgF0] at hleg
  rw [← hcF0] at hdet
  set φ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (τ.legForm ℓ) with hφdef
  set ψ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (det3Last K₁ K₂) with hψdef
  have hφ' : ∀ w, φ w = -outward ℓ.top * det3 K₁ w (τ.legNormal ℓ) := hφ
  have hψ' : ∀ w, ψ w = det3 K₁ K₂ w := fun w => rfl
  -- the values of the forms at the time `0`
  set m : ℝ := τ.legSpeed ℓ * det3 K₁ K₂ (τ.legNormal ℓ) / 4 with hm
  have hm0 : 0 < m := by
    rw [hcF0] at hdet
    positivity
  have hφK₁ : φ K₁ = 0 := by rw [hφ', det3_self_left, mul_zero]
  have hφg0 : φ (deriv (D.legPath ℓ) 0) = 4 * m := by
    rw [hg0, map_add, map_smul, map_smul, hφK₁, hφ', hm]
    simp only [smul_eq_mul, mul_zero, zero_add]
    linear_combination (τ.legSpeed ℓ * det3 K₁ K₂ (τ.legNormal ℓ)) * ho
  have hφc0 : φ (deriv (τ.cont ℓ) 0) = 4 * m := by
    rw [hc0, map_smul, hφ', hm]
    simp only [smul_eq_mul]
    linear_combination (τ.legSpeed ℓ * det3 K₁ K₂ (τ.legNormal ℓ)) * ho
  have hψg0 : ψ (deriv (D.legPath ℓ) 0) = 0 := by
    rw [hg0, map_add, map_smul, map_smul, hψ', hψ', det3_self_outer, det3_self_right]
    simp
  have hψc0 : ψ (deriv (τ.cont ℓ) 0) = 0 := by
    rw [hc0, map_smul, hψ', det3_self_right]
    simp
  have hP1 : 0 < ψ (D.legFramePath ℓ 0) := hleg
  have hP2 : 0 < ψ (τ.contFrame ℓ 0) := hdet
  -- the constants
  set ψ₀ : ℝ := min (ψ (D.legFramePath ℓ 0)) (ψ (τ.contFrame ℓ 0)) with hψ₀
  have hψ₀0 : 0 < ψ₀ := lt_min hP1 hP2
  set F₀ : ℝ := max |φ (D.legFramePath ℓ 0)| |φ (τ.contFrame ℓ 0)| + 1 with hF₀
  have hF₀0 : 0 < F₀ := by positivity
  set ε₁ : ℝ := ψ₀ * m / (2 * (1 + 4 * M) * F₀) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  -- the window
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), 3 * m < φ (deriv (D.legPath ℓ) t) :=
    ((φ.continuous.comp hgd).tendsto 0).eventually_const_lt
      (show 3 * m < φ (deriv (D.legPath ℓ) 0) by rw [hφg0]; linarith)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), 3 * m < φ (deriv (τ.cont ℓ) t) :=
    ((φ.continuous.comp hcd).tendsto 0).eventually_const_lt
      (show 3 * m < φ (deriv (τ.cont ℓ) 0) by rw [hφc0]; linarith)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ),
      |φ (deriv (τ.cont ℓ) t) - φ (deriv (D.legPath ℓ) t)| < m / (2 * M) := by
    have hcont : Continuous fun t => |φ (deriv (τ.cont ℓ) t) - φ (deriv (D.legPath ℓ) t)| :=
      ((φ.continuous.comp hcd).sub (φ.continuous.comp hgd)).abs
    refine (hcont.tendsto 0).eventually_lt_const ?_
    rw [hφc0, hφg0, sub_self, abs_zero]
    positivity
  have e4 : ∀ᶠ t in 𝓝 (0 : ℝ), |ψ (deriv (D.legPath ℓ) t)| < ε₁ := by
    refine ((ψ.continuous.comp hgd).abs.tendsto 0).eventually_lt_const ?_
    simp only [Function.comp_apply]
    rw [hψg0, abs_zero]
    exact hε₁0
  have e5 : ∀ᶠ t in 𝓝 (0 : ℝ), |ψ (deriv (τ.cont ℓ) t)| < ε₁ := by
    refine ((ψ.continuous.comp hcd).abs.tendsto 0).eventually_lt_const ?_
    simp only [Function.comp_apply]
    rw [hψc0, abs_zero]
    exact hε₁0
  have e6 : ∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ / 2 < ψ (D.legFramePath ℓ t) :=
    ((ψ.continuous.comp hgF).tendsto 0).eventually_const_lt
      (show ψ₀ / 2 < ψ (D.legFramePath ℓ 0) from
        lt_of_lt_of_le (half_lt_self hψ₀0) (min_le_left _ _))
  have e7 : ∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ / 2 < ψ (τ.contFrame ℓ t) :=
    ((ψ.continuous.comp hcF).tendsto 0).eventually_const_lt
      (show ψ₀ / 2 < ψ (τ.contFrame ℓ 0) from
        lt_of_lt_of_le (half_lt_self hψ₀0) (min_le_right _ _))
  have e8 : ∀ᶠ t in 𝓝 (0 : ℝ), |φ (D.legFramePath ℓ t)| < F₀ := by
    refine ((φ.continuous.comp hgF).abs.tendsto 0).eventually_lt_const ?_
    simp only [Function.comp_apply]
    linarith [le_max_left |φ (D.legFramePath ℓ 0)| |φ (τ.contFrame ℓ 0)|]
  have e9 : ∀ᶠ t in 𝓝 (0 : ℝ), |φ (τ.contFrame ℓ t)| < F₀ := by
    refine ((φ.continuous.comp hcF).abs.tendsto 0).eventually_lt_const ?_
    simp only [Function.comp_apply]
    linarith [le_max_right |φ (D.legFramePath ℓ 0)| |φ (τ.contFrame ℓ 0)|]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and e9))))))))
  have hwin : ∀ t : ℝ, |t| ≤ ε / 2 → _ := fun t ht =>
    hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith)
  refine ⟨ε / 2, by positivity, fun δ hδ h2δ => ?_⟩
  have hS : τ.splice δ ℓ = fun t => D.legPath ℓ t +
      smoothStep δ (2 * δ) t • (τ.cont ℓ t - D.legPath ℓ t) := rfl
  have hsub : ∀ s ∈ Icc 0 (2 * δ), |s| ≤ ε / 2 := fun s hs => by
    rw [abs_of_nonneg hs.1]
    linarith [hs.2]
  -- the form `φ` on the velocity of the spliced curve
  have keyφ : ∀ t : ℝ, |t| ≤ ε / 2 → 2 * m ≤ φ (deriv (τ.splice δ ℓ) t) := by
    intro t ht
    have h := abs_form_deriv_spliced_sub_le hM hgD hcD h00 φ hδ (ε := m / (2 * M))
      (fun s hs => (hwin s (hsub s hs)).2.2.1.le) t
    rw [← hS] at h
    have hmix := le_mean (smoothStep_nonneg δ (2 * δ) t) (smoothStep_le_one δ (2 * δ) t)
      (hwin t ht).1.le (hwin t ht).2.1.le
    have e : 2 * M * (m / (2 * M)) = m := by field_simp
    rw [e] at h
    linarith [(abs_le.1 h).1]
  refine ⟨fun t ht => lt_of_lt_of_le (by linarith) (keyφ t (abs_le.2 ht)), fun t ht => ?_⟩
  -- the two forms separate the velocity and the framing
  have htw := hsub t ht
  have hρ0 := smoothStep_nonneg δ (2 * δ) t
  have hρ1 := smoothStep_le_one δ (2 * δ) t
  have hv := keyφ t htw
  have hψv : |ψ (deriv (τ.splice δ ℓ) t)| ≤ (1 + 4 * M) * ε₁ := by
    have h := abs_form_deriv_spliced_sub_le hM hgD hcD h00 ψ hδ (ε := 2 * ε₁)
      (fun s hs => by
        have h4 := (hwin s (hsub s hs)).2.2.2.1
        have h5 := (hwin s (hsub s hs)).2.2.2.2.1
        exact (abs_sub _ _).trans (by linarith)) t
    rw [← hS] at h
    have hmix := abs_mean_le hρ0 hρ1 (hwin t htw).2.2.2.1.le (hwin t htw).2.2.2.2.1.le
    have h3 := abs_sub_abs_le_abs_sub (ψ (deriv (τ.splice δ ℓ) t))
      ((1 - smoothStep δ (2 * δ) t) * ψ (deriv (D.legPath ℓ) t) +
        smoothStep δ (2 * δ) t * ψ (deriv (τ.cont ℓ) t))
    linarith
  have hf : τ.spliceFrame δ ℓ t = D.legFramePath ℓ t +
      smoothStep δ (2 * δ) t • (τ.contFrame ℓ t - D.legFramePath ℓ t) := rfl
  have hψf : ψ₀ / 2 ≤ ψ (τ.spliceFrame δ ℓ t) := by
    have hmix := le_mean hρ0 hρ1 (hwin t htw).2.2.2.2.2.1.le (hwin t htw).2.2.2.2.2.2.1.le
    rw [hf, map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  have hφf : |φ (τ.spliceFrame δ ℓ t)| ≤ F₀ := by
    have hmix := abs_mean_le hρ0 hρ1 (hwin t htw).2.2.2.2.2.2.2.1.le
      (hwin t htw).2.2.2.2.2.2.2.2.le
    rw [hf, map_add, map_smul, map_sub, smul_eq_mul]
    have e : φ (D.legFramePath ℓ t) + smoothStep δ (2 * δ) t *
        (φ (τ.contFrame ℓ t) - φ (D.legFramePath ℓ t)) =
        (1 - smoothStep δ (2 * δ) t) * φ (D.legFramePath ℓ t) +
          smoothStep δ (2 * δ) t * φ (τ.contFrame ℓ t) := by ring
    rw [e]
    exact hmix
  have hlt : ψ (deriv (τ.splice δ ℓ) t) * φ (τ.spliceFrame δ ℓ t) <
      ψ (τ.spliceFrame δ ℓ t) * φ (deriv (τ.splice δ ℓ) t) := by
    have h1 : ψ (deriv (τ.splice δ ℓ) t) * φ (τ.spliceFrame δ ℓ t) ≤
        (1 + 4 * M) * ε₁ * F₀ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hψv hφf (abs_nonneg _) (by positivity)
    have h2 : (1 + 4 * M) * ε₁ * F₀ = ψ₀ * m / 2 := by
      rw [hε₁]
      field_simp
    have h3 : ψ₀ / 2 * (2 * m) ≤ ψ (τ.spliceFrame δ ℓ t) * φ (deriv (τ.splice δ ℓ) t) :=
      mul_le_mul hψf hv (by positivity) (by linarith)
    nlinarith [mul_pos hψ₀0 hm0]
  exact linearIndependent_of_forms (τ.legForm ℓ) (det3Last K₁ K₂) hlt.ne

/-- For small times, whatever the splicing width, the spliced curve of a leg is near the end of
the ribbon of the leg. -/
theorem exists_window_dist_lt (ℓ : D.graph.Leg) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₂ > 0, ∀ δ t : ℝ, |t| ≤ η₂ → dist (τ.splice δ ℓ t) (D.legPath ℓ 0) < ε := by
  have hg : Continuous (D.legPath ℓ) := (D.contDiff_legPath ℓ).continuous
  have hc : Continuous (τ.cont ℓ) := (τ.contDiff_cont ℓ).continuous
  have h00 : τ.cont ℓ 0 = D.legPath ℓ 0 := by rw [D.legPath_zero, τ.cont_zero]
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (D.legPath ℓ t) (D.legPath ℓ 0) < ε :=
    (hg.tendsto 0).eventually (Metric.ball_mem_nhds _ hε)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (τ.cont ℓ t) (D.legPath ℓ 0) < ε := by
    have := (hc.tendsto 0).eventually (Metric.ball_mem_nhds _ hε)
    rw [h00] at this
    exact this
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨η / 2, by positivity, fun δ t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [dist_eq_norm] at h1 h2 ⊢
  exact lt_of_le_of_lt (norm_spliced_sub_le _ _ _ (smoothStep_nonneg _ _ _)
    (smoothStep_le_one _ _ _)) (max_lt h1 h2)

/-- The continuation of a leg runs straight during half the straight time. -/
theorem legSpeed_mul_lt_turnSize (ℓ : D.graph.Leg) {t : ℝ}
    (ht : t ≤ (τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) :
    τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize := by
  have hsp := τ.legSpeed_pos ℓ
  have hd := (τ ℓ.coupon).turnSize_pos
  have h1 : τ.legSpeed ℓ * t ≤ τ.legSpeed ℓ * ((τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) :=
    mul_le_mul_of_nonneg_left ht hsp.le
  have e : τ.legSpeed ℓ * ((τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) =
      (τ ℓ.coupon).turnSize / 2 := by
    field_simp
  linarith

include τ in
/-- For small splicing widths the arc of the splice of a leg stays near the end of the ribbon of
the leg, for all systems of tails at once. -/
theorem eventually_dist_splice_lt (ℓ : D.graph.Leg) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ' : D.TailSystem, ∀ t ∈ Icc 0 (2 * δ),
      dist (τ'.splice δ ℓ t) (D.legPath ℓ 0) < ε := by
  obtain ⟨η₂, hη₂, h2⟩ := τ.exists_window_dist_lt ℓ hε
  have ht₀ : 0 < (τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2 :=
    half_pos (div_pos (τ ℓ.coupon).turnSize_pos (τ.legSpeed_pos ℓ))
  have hpos : 0 < min η₂ ((τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) / 2 :=
    half_pos (lt_min hη₂ ht₀)
  filter_upwards [Ioc_mem_nhdsGT hpos] with δ hδ τ' t ht
  have h2δ : 2 * δ ≤ min η₂ ((τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) := by linarith [hδ.2]
  rw [← τ.splice_congr τ' hδ.1 ℓ (τ.legSpeed_mul_lt_turnSize ℓ
    (ht.2.trans (h2δ.trans (min_le_right _ _))))]
  exact h2 δ t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans (h2δ.trans (min_le_left _ _)))

include τ in
/-- Around the end of the ribbon of a leg there is a window in which, for all small splicing
widths and all systems of tails, the spliced curve crosses the base of the coupon monotonically,
and its arc of the splice meets the ribbons of the diagram only in the ribbon of the leg inside
the window, is framed and lies in the open cube. The window is shorter than the continuation of
the leg. -/
theorem exists_window_local (ℓ : D.graph.Leg) :
    ∃ η₀ > 0, η₀ ≤ 1 ∧ (∀ τ' : D.TailSystem, η₀ ≤ τ'.lead ℓ) ∧ ∀ η, 0 < η → η ≤ η₀ →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ' : D.TailSystem,
        (∀ t ∈ Icc (-η) η, 0 < τ'.legForm ℓ (deriv (τ'.splice δ ℓ) t)) ∧
        (∀ t ∈ Icc 0 (2 * δ), ∀ r u, u ∈ Icc (0 : ℝ) 1 → D.strand r u = τ'.splice δ ℓ t →
          r = (D.graph.legEnd ℓ).1 ∧ |u - level (D.graph.legEnd ℓ).2| ≤ η) ∧
        (∀ t ∈ Icc 0 (2 * δ),
          LinearIndependent ℝ ![deriv (τ'.splice δ ℓ) t, τ'.spliceFrame δ ℓ t]) ∧
        ∀ t ∈ Icc 0 (2 * δ), τ'.splice δ ℓ t ∈ openCube := by
  obtain ⟨η₁, hη₁, h1⟩ := τ.exists_window_mono_frame ℓ
  have ht₀ : 0 < (τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2 :=
    half_pos (div_pos (τ ℓ.coupon).turnSize_pos (τ.legSpeed_pos ℓ))
  refine ⟨min η₁ (min ((τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) 1),
    lt_min hη₁ (lt_min ht₀ one_pos), (min_le_right _ _).trans (min_le_right _ _), ?_, ?_⟩
  · intro τ'
    have h3 : (τ ℓ.coupon).turnSize / τ.legSpeed ℓ < τ'.lead ℓ := by
      rw [τ.legSpeed_congr τ']
      exact τ'.turnSize_div_lt_lead ℓ
    have h4 := (min_le_right η₁ (min ((τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2) 1)).trans
      (min_le_left _ _)
    linarith
  · intro η hη hηle
    have hη₁' : η ≤ η₁ := hηle.trans (min_le_left _ _)
    have hηt : η ≤ (τ ℓ.coupon).turnSize / τ.legSpeed ℓ / 2 :=
      hηle.trans ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨ε₄, hε₄, h4⟩ := D.exists_dist_strand ℓ hη
    have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) := by
      have h : openCube = (fun p : ℝ × ℝ × ℝ => p.1) ⁻¹' Ioo 0 1 ∩
          ((fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Ioo 0 1 ∩
            (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo 0 1) := by
        ext p
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, mem_inter_iff,
          mem_preimage]
        tauto
      rw [h]
      exact (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
    obtain ⟨ε₃, hε₃, h3⟩ := Metric.isOpen_iff.1 hopen _ (D.legPath_zero_mem_openCube ℓ)
    have hpos : 0 < η / 2 := half_pos hη
    filter_upwards [τ.eventually_dist_splice_lt ℓ (lt_min hε₄ hε₃), Ioc_mem_nhdsGT hpos]
      with δ hdist hδ τ'
    have hδ0 : 0 < δ := hδ.1
    have h2δη : 2 * δ ≤ η := by linarith [hδ.2]
    obtain ⟨hmono, hframe⟩ := h1 δ hδ0 (h2δη.trans hη₁')
    have hd : ∀ t, t ≤ η → deriv (τ'.splice δ ℓ) t = deriv (τ.splice δ ℓ) t := fun t ht =>
      (τ.deriv_splice_congr τ' hδ0 ℓ (τ.legSpeed_mul_lt_turnSize ℓ (ht.trans hηt))).symm
    refine ⟨fun t ht => ?_, fun t ht r u hu h => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [← τ.legForm_congr τ', hd t ht.2]
      exact hmono t ⟨by linarith [ht.1], ht.2.trans hη₁'⟩
    · exact h4 _ ((hdist τ' t ht).trans_le (min_le_left _ _)) r u hu h
    · rw [hd t (ht.2.trans h2δη), ← τ.spliceFrame_congr τ' hδ0 ℓ
        (τ.legSpeed_mul_lt_turnSize ℓ (ht.2.trans (h2δη.trans hηt)))]
      exact hframe t ht
    · exact h3 (Metric.mem_ball.2 ((hdist τ' t ht).trans_le (min_le_right _ _)))

end TailSystem

end Diagram

end RibbonGraphB

end

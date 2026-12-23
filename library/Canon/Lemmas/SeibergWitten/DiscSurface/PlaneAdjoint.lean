/-
Solutions of the adjoints of equations of order one on the plane.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneDisc
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneEdge
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneStrip

/-!
# Solutions of adjoint equations on the plane

The adjoint of an elliptic operator is elliptic, and the adjoint of an operator with walls has the
same walls. So the adjoint equations can be solved on small discs, on strips between two edges, and
along an edge.

## Main results

* `SeibergWitten.DiscSurface.IsPlaneTest.integral_inner_planeAdjoint`: integration by parts.
* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_planeAdjoint_of_disc`
* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_planeAdjoint_of_strip`
* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_planeAdjoint_of_edge`
-/

open Complex FloerAnalysis MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

/-- **Integration by parts** for an operator of order one and its adjoint. -/
theorem IsPlaneTest.integral_inner_planeAdjoint {U : Set ℂ} (hU : IsOpen U)
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U)
    (hC : ContDiffOn ℝ ∞ C U) {w g : ℂ → ℂ} (hw : IsPlaneTest U w) (hg : ContDiffOn ℝ ∞ g U) :
    ∫ z, ⟪planeAdjoint A A' C w z, g z⟫ = ∫ z, ⟪w z, planeOperator A A' C g z⟫ := by
  have hw0 {z : ℂ} (hz : z ∉ tsupport w) : w z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hwc := hw.contDiff.continuous.continuousOn (s := U)
  have hd (v : ℂ) : ContinuousOn (fun z => fderiv ℝ g z v) U :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  -- the products with a derivative
  have key {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A U) (v : ℂ) :
      (Integrable fun z => ⟪fderiv ℝ (fun x => (A x).adjoint (w x)) z v, g z⟫) ∧
      (Integrable fun z => ⟪w z, A z (fderiv ℝ g z v)⟫) ∧
      ∫ z, ⟪fderiv ℝ (fun x => (A x).adjoint (w x)) z v, g z⟫ =
        -∫ z, ⟪w z, A z (fderiv ℝ g z v)⟫ := by
    have h1 : ContDiff ℝ ∞ fun x => (A x).adjoint (w x) :=
      hw.contDiff_clm_apply hU (contDiffOn_adjoint hA)
    have h2 {z : ℂ} (hz : z ∉ tsupport w) : (fun x => (A x).adjoint (w x)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
      rw [hx, Pi.zero_apply, map_zero]
    have h3 {z : ℂ} (hz : z ∉ tsupport w) :
        (fun x => ⟪(A x).adjoint (w x), g x⟫) =ᶠ[𝓝 z] fun _ => 0 :=
      (h2 hz).mono fun x hx => (congrArg (⟪·, g x⟫) hx).trans (inner_zero_left _)
    have i1 := hw.integrable hU (f := fun z => ⟪fderiv ℝ (fun x => (A x).adjoint (w x)) z v, g z⟫)
      ((((h1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).inner
        hg.continuousOn) fun z hz => by simp [(h2 hz).fderiv_eq]
    have i2 := hw.integrable hU (f := fun z => ⟪w z, A z (fderiv ℝ g z v)⟫)
      (hwc.inner (hA.continuousOn.clm_apply (hd v))) fun z hz => by simp [hw0 hz]
    refine ⟨i1, i2, ?_⟩
    have h4 : ContDiff ℝ 1 fun x => ⟪(A x).adjoint (w x), g x⟫ := by
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport w
      · exact (h1.contDiffAt.inner ℝ (hg.contDiffAt (hU.mem_nhds (hw.tsupport_subset hz)))).of_le
          (by simp)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h3 hz)
    have h5 := integral_fderiv_apply_eq_zero h4 (hw.hasCompactSupport.mono fun z hz h => hz (by
      simp [h])) v
    rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h5]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport w
    · beta_reduce
      rw [fderiv_inner_apply ℝ (h1.differentiable (by simp) z)
        ((hg.contDiffAt (hU.mem_nhds (hw.tsupport_subset hz))).differentiableAt (by simp)),
        ContinuousLinearMap.adjoint_inner_left, add_comm]
    · beta_reduce
      rw [(h3 hz).fderiv_eq, (h2 hz).fderiv_eq]
      simp [hw0 hz]
  obtain ⟨i1, i2, h1⟩ := key hA 1
  obtain ⟨i3, i4, h2⟩ := key hA' I
  have i5 := hw.integrable hU (f := fun z => ⟪w z, C z (g z)⟫)
    (hwc.inner (hC.continuousOn.clm_apply hg.continuousOn)) fun z hz => by simp [hw0 hz]
  simp only [planeAdjoint, planeOperator, inner_sub_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left]
  have h3 := integral_sub (i5.sub i1) i3
  have h4 := integral_add (i2.add i4) i5
  simp only [Pi.sub_apply, Pi.add_apply] at h3 h4
  rw [h3, h4, integral_sub i5 i1, integral_add i2 i4, h1, h2]
  ring

/-- **Small discs**: near a point the adjoint of an elliptic equation can be solved up to finitely
many values. -/
theorem exists_isPlaneSolvable_planeAdjoint_of_disc {W : Set ℂ} (hW : IsOpen W)
    {A A' Q : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A W) (hA' : ContDiffOn ℝ ∞ A' W)
    (hQ : ContDiffOn ℝ ∞ Q W) (hAA' : IsPlaneElliptic A A' W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) :
    ∃ ρ > 0, ∃ b : ℂ → ℂ →L[ℝ] ℂ, closedBall z₀ (2 * ρ) ⊆ W ∧ ContDiff ℝ ∞ b ∧
      tsupport b ⊆ {z | ρ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 / 2 * ρ} ∧ ∀ ε > 0, ∃ T : Set (ℂ → ℂ),
      T.Finite ∧ (∀ f ∈ T, IsPlaneTest (ball z₀ (2 * ρ)) f) ∧
      IsPlaneSolvable (planeAdjoint A A' Q) (closedBall z₀ ρ) (closedBall z₀ (3 / 2 * ρ)) 2
        (16 * ε) {h | ∃ f ∈ T, ∀ z, h z = b z (f z)} := by
  obtain ⟨ρ, hρ, b, h1, h2, h3, h⟩ := exists_isPlaneSolvable_of_disc hW
    (contDiffOn_adjoint hA).neg (contDiffOn_adjoint hA').neg (contDiffOn_adjointTerm hW hA hA' hQ)
    hAA'.adjoint hz₀
  refine ⟨ρ, hρ, b, h1, h2, h3, fun ε hε => ?_⟩
  obtain ⟨T, h4, h5, h⟩ := h ε hε
  refine ⟨T, h4, h5, fun f hf hfX hf1 => ?_⟩
  obtain ⟨s, hs, g, hg, hg1, hg2⟩ := h f hf hfX hf1
  refine ⟨s, hs, g, hg, hg1, ?_⟩
  have h6 := funext ((hg.mono ((closedBall_subset_closedBall (by linarith)).trans
    h1)).planeAdjoint_eq hW (hA.differentiableOn (by simp)) (hA'.differentiableOn (by simp))
      (C := Q))
  rwa [h6]

/-- Solutions of the adjoint equation from an operator with the same walls. -/
private theorem IsWallOperator.exists_isPlaneSolvable {K κ ℓ r τ : ℝ} {p q : ℂ} {B : Set ℝ}
    {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q univ B m c A A' Q)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r) : ∃ A₂ A₂' Q₂ : ℂ → ℂ →L[ℝ] ℂ,
      IsWallOperator (2 * K) κ ℓ r (-τ) p q univ B m c A₂ A₂' Q₂ ∧
      (∀ z : ℂ, z.re ∈ Icc 0 ℓ → Q₂ z = (Q z).adjoint) ∧ ∀ {X X' : Set ℂ} {C δ : ℝ}
        {T : Set (ℂ → ℂ)}, IsPlaneSolvable (planeOperator A₂ A₂' Q₂) X X' C δ T →
          IsPlaneSolvable (planeAdjoint A A' Q) X X' (2 * C) δ T := by
  obtain ⟨M, A₂, A₂', Q₂, hM, hM1, h2, h3, h4⟩ := h.exists_adjoint isOpen_univ hK hκ hr
  refine ⟨A₂, A₂', Q₂, h2, fun z hz => (h3 z (mem_univ z) hz).2,
    fun {X X' C δ T} h f hf hfX hf1 => ?_⟩
  obtain ⟨s, hs, g, hg, hg1, hg2⟩ := h f hf hfX hf1
  have hM0 (z : ℂ) : M z ≠ 0 := fun h => by
    have h5 := hM1 z (mem_univ z)
    rw [h, norm_zero] at h5
    linarith
  have hw : IsPlaneTest X' fun z => (M z)⁻¹ • ContinuousLinearMap.id ℝ ℂ (g z) :=
    IsPlaneTest.clm_apply (a := fun z => (M z)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
      (((contDiffOn_univ.1 hM).inv hM0).smul contDiff_const) hg
  refine ⟨s, hs, _, hw, ?_, ?_⟩
  · have h5 : ∫ z, ‖(M z)⁻¹ • ContinuousLinearMap.id ℝ ℂ (g z)‖ ^ 2 ≤ ∫ z, 2 ^ 2 * ‖g z‖ ^ 2 := by
      refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
        ((integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport).const_mul _)
        (.of_forall fun z => ?_)
      beta_reduce
      rw [← mul_pow, norm_smul, norm_inv]
      gcongr
      · exact inv_le_of_inv_le₀ two_pos (by linarith [hM1 z (mem_univ z)])
      · rfl
    rw [integral_const_mul] at h5
    exact h5.trans (by rw [mul_pow]; gcongr)
  · rw [h4 _ (hw.mono (subset_univ _))]
    simpa [hM0] using hg2

/-- **Strips with two edges**: if the directions at the edges differ, and the walls behind them end
behind barriers, the adjoint equation can be solved up to a small error. -/
theorem exists_isPlaneSolvable_planeAdjoint_of_strip {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ →
      ∃ r₀ > 0, ∀ {r τ x₀ x₁ x₂ x₃ : ℝ} {p q : ℂ} {S : Set ℝ} {m c : ℂ → ℝ}
        {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {β : ℝ → ℝ}, 0 < r → r ≤ r₀ →
        IsWallOperator K κ ℓ r τ p q univ S m c A A' Q → θ ≤ ‖p - q‖ →
        IsBarrier a r univ S m x₀ x₁ →
        IsBarrier a r univ {x | ℓ - x ∈ S} (fun z => m (ℓ - conj z)) x₃ x₂ →
        ContDiff ℝ ∞ β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) →
          IsPlaneSolvable (planeAdjoint A A' Q) {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ - x₃)}
            {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (x₁ - r) (ℓ - x₂ + r)} C (C * ε) {0} := by
  obtain ⟨c₀, hc₀, C, hC, h⟩ := exists_isPlaneSolvable_of_strip (mul_pos two_pos hK) hθ
  refine ⟨c₀, hc₀, 2 * C, by positivity, fun ε hε => ?_⟩
  obtain ⟨a, h⟩ := h ε hε
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := h κ ℓ hκ hℓ hℓ1 hκℓ
  refine ⟨r₀, hr₀, fun {r τ x₀ x₁ x₂ x₃ p q S m c A A' Q β} hr hrr hW hpq hb hb' hβ hβ' => ?_⟩
  obtain ⟨A₂, A₂', Q₂, hW₂, -, hsol⟩ := hW.exists_isPlaneSolvable hK.le hκ hr
  exact (hsol (h hr hrr hW₂ hpq hb hb' hβ hβ')).mono (by positivity) le_rfl (by positivity)
    (by nlinarith) Subset.rfl Subset.rfl Subset.rfl

/-- **Strips along an edge**: the adjoint equation can be solved up to finitely many values in the
page, and a small error. The set of the values depends only on the equation in the page. -/
theorem exists_isPlaneSolvable_planeAdjoint_of_edge {K : ℝ} (hK : 0 < K) : ∃ c₀ > 0, ∃ C : ℝ,
    0 ≤ C ∧ ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ → ∀ {τ : ℝ} {J : Set ℝ}
      {S₀ : ℂ → ℂ →L[ℝ] ℂ} {β : ℝ → ℝ}, |τ| = 1 → IsOpen J →
      ContDiffOn ℝ ∞ S₀ {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ} → ContDiff ℝ ∞ β →
      HasCompactSupport β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) → tsupport β ⊆ J →
      ∃ (b : ℂ → ℂ →L[ℝ] ℂ) (T : Set (ℂ → ℂ)), ContDiff ℝ ∞ b ∧
        tsupport b ⊆ {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (ℓ / 4) (ℓ / 2)} ∧ T.Finite ∧
        (∀ f ∈ T, IsPlaneTest {z | z.im ∈ J ∧ z.re ∈ Ioo (3 / 16 * ℓ) (3 / 4 * ℓ)} f) ∧ ∃ r₀ > 0,
        ∀ {r t x₀ x₁ : ℝ} {p : ℂ} {S : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, 0 < r →
          r ≤ r₀ → |t| ≤ ℓ / 16 → IsWallOperator K κ ℓ r τ p (-p) univ S m c A A' Q →
          IsBarrier a r univ S m x₀ x₁ →
          (∀ z, z.im ∈ J → z.re ∈ Ioo (ℓ / 8) (7 / 8 * ℓ) → Q z = S₀ (z + t)) →
            IsPlaneSolvable (planeAdjoint A A' Q) {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ / 8)}
              {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (x₁ - r) (5 / 8 * ℓ)} C (C * ε)
              {h | ∃ f ∈ T, ∀ z, h z = b (z + t) (f (z + t))} := by
  obtain ⟨c₀, hc₀, C, hC, h⟩ := exists_isPlaneSolvable_of_edge (mul_pos two_pos hK)
  refine ⟨c₀, hc₀, 2 * C, by positivity, fun ε hε => ?_⟩
  obtain ⟨a, h⟩ := h ε hε
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ τ J S₀ β hτ hJ hS₀ hβ hβc hβ' hβJ => ?_⟩
  obtain ⟨b, T, hb, hbs, hT, hTJ, r₀, hr₀, h⟩ := h κ ℓ hκ hℓ hℓ1 hκℓ (τ := -τ) (by rwa [abs_neg]) hJ
    (contDiffOn_adjoint hS₀) hβ hβc hβ' hβJ
  refine ⟨b, T, hb, hbs, hT, hTJ, r₀, hr₀,
    fun {r t x₀ x₁ p S m c A A' Q} hr hrr ht hW hbar hQ => ?_⟩
  obtain ⟨A₂, A₂', Q₂, hW₂, hQ₂, hsol⟩ := hW.exists_isPlaneSolvable hK.le hκ hr
  refine (hsol (h hr hrr ht hW₂ hbar fun z hz hzℓ => ?_)).mono (by positivity) le_rfl
    (by positivity) (by nlinarith) Subset.rfl Subset.rfl Subset.rfl
  rw [hQ₂ z ⟨by linarith [hzℓ.1], by linarith [hzℓ.2]⟩, hQ z hz hzℓ]

end SeibergWitten.DiscSurface

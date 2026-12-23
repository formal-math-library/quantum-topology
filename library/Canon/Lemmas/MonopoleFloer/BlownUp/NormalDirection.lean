/-
Trajectories in the boundary of the blow-up that are regular inside the boundary.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights

/-!
# The direction normal to the boundary of the blow-up

Along a trajectory in the boundary of the blow-up the linearised equation splits: the component `τ`
normal to the boundary solves `τ' + Λ τ = g` for the rate `Λ`.  This equation has solutions that
decay at both ends, except from a boundary stable to a boundary unstable point.

## Main result

* `MonopoleFloer.IsRegularWithin.univ_of_boundary`: regular inside the boundary implies regular.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FurtherNotions.MongeAmpere (contDiff_integral)

noncomputable section

namespace MonopoleFloer

/-- The equation `τ' + Λ τ = g` has a solution that tends to zero at both ends if `Λ` has a positive
limit at `+∞`. -/
private theorem exists_tendsto_zero {Λ g : ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hg : ContDiff ℝ ∞ g)
    {R : ℝ} (hR : ∀ t, R ≤ |t| → g t = 0) {r : ℝ} (hr : 0 < r) (h : Tendsto Λ atTop (𝓝 r)) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, deriv τ t + Λ t * τ t = g t) ∧
      Tendsto τ atBot (𝓝 0) ∧ Tendsto τ atTop (𝓝 0) := by
  obtain ⟨hL, hL'⟩ := contDiff_integral hΛ 0
  set L : ℝ → ℝ := fun t => ∫ x in 0..t, Λ x
  have hf : ContDiff ℝ ∞ fun t => Real.exp (L t) * g t := (Real.contDiff_exp.comp hL).mul hg
  obtain ⟨hK, hK'⟩ := contDiff_integral hf (-|R|)
  set K : ℝ → ℝ := fun t => ∫ x in (-|R|)..t, Real.exp (L x) * g x
  have hK0 {a b : ℝ} (h : ∀ x ∈ uIcc a b, R ≤ |x|) : K b = K a := by
    rw [← sub_eq_zero, intervalIntegral.integral_interval_sub_left (hf.continuous.intervalIntegrable
      _ _) (hf.continuous.intervalIntegrable _ _), ← intervalIntegral.integral_zero]
    exact intervalIntegral.integral_congr fun x hx => by simp [hR x (h x hx)]
  refine ⟨fun t => Real.exp (-L t) * K t, (Real.contDiff_exp.comp hL.neg).mul hK, fun t => ?_,
    ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => Real.exp (-L t) * K t) _ t :=
      (hL.differentiable (by simp) t).hasDerivAt.neg.exp.mul
        (hK.differentiable (by simp) t).hasDerivAt
    rw [h1.deriv, hL', hK', ← mul_assoc, ← Real.exp_add, Pi.neg_apply, neg_add_cancel,
      Real.exp_zero]
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-|R|)] with t ht
    have h1 : K t = 0 := (hK0 fun x hx => ?_).trans intervalIntegral.integral_same
    · rw [h1, mul_zero]
    · rw [uIcc_of_ge ht] at hx
      linarith [le_abs_self R, neg_abs_le x, hx.2]
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually_const_le (half_lt_self hr))
    have h1 : Tendsto L atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (L T)
        ((tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop (half_pos hr)))
      filter_upwards [eventually_ge_atTop T] with t ht
      have h2 := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv hL.continuous.continuousOn
        (hL.differentiable (by simp)).differentiableOn (fun x hx => (hT x ?_).trans_eq
          (congrFun hL' x).symm) T self_mem_Ici t ht ht
      · simp only [id]
        linarith
      · exact interior_subset hx
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const (K |R|)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop |R|] with t ht
    refine congrArg (_ * ·) (hK0 fun x hx => ?_).symm
    rw [uIcc_of_le ht] at hx
    linarith [le_abs_self R, le_abs_self x, hx.1]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Trajectories in the boundary of the blow-up** that are regular in the boundary are regular,
outside the boundary obstructed case. -/
theorem IsRegularWithin.univ_of_boundary [ConnectedSpace Y]
    {a b : CriticalClass he u q} (hc : ∀ c, a.IsRepresentedBy he u q c ∨
      b.IsRepresentedBy he u q c → IsNondegenerate he u q c)
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hab : ¬ (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q))
    (h : IsRegularWithin he u q boundaryVariations γ) : IsRegularWithin he u q univ γ := by
  obtain ⟨hs, hγs, -, ⟨c, ha, hca⟩, d, hb, hdb⟩ := hγ
  have hr' {l : Filter ℝ} [l.NeBot] {c : BlownUp Y} (h : TendsToPoint e l γ c) : c.radius = 0 :=
    tendsto_nhds_unique h.2.1 (by simp [hr])
  have hΛ := contDiff_rate hu hu0 hq hs
  have hlim {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {c : BlownUp Y}
      (hcc : IsNondegenerate he u q c) (h : TendsToPoint e l γ c) : rate he u q c ≠ 0 ∧
        Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
    refine ⟨?_, tendsto_rate hu hu0 hq (fun t => (hγs t).1) (fun t => (hr t).ge) hcc.1.1.1
      (hr' h) h⟩
    have h1 : c = ⟨c.form, 0, c.spinor⟩ := BlownUp.ext rfl (hr' h) rfl
    rw [h1] at hcc ⊢
    exact ((isNondegenerate_reducible_iff hu hu0 hq hcc.1).1 hcc).2.1
  rintro w - hw ⟨R, hR⟩
  obtain ⟨v, -, hv, hvw⟩ := h (fun t => ((w t).1, 0, (w t).2.2)) (fun _ => rfl)
    ⟨⟨hw.1.1, contDiff_const⟩, hw.2⟩ ⟨R, fun t ht => by rw [hR t ht]; rfl⟩
  obtain ⟨τ, hτ, hτ', h1, h2⟩ : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
      (∀ t, deriv τ t + rate he u q (γ t) * τ t = (w t).2.1) ∧
        Tendsto τ atBot (𝓝 0) ∧ Tendsto τ atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := hlim (hc d (.inr hb)) hdb
    rcases h1.lt_or_gt with h1 | h1
    · obtain ⟨h3, h4⟩ := hlim (hc c (.inl ha)) hca
      have h5 : rate he u q c < 0 := h3.lt_of_le (not_lt.1 fun h5 =>
        hab ⟨⟨c, ha, hr' hca, h5⟩, d, hb, hr' hdb, h1⟩)
      obtain ⟨τ, hτ, hτ', h6, h7⟩ := exists_tendsto_zero (hΛ.comp contDiff_neg).neg
        (hw.1.2.comp contDiff_neg).neg (R := R) (fun t ht => by simp [hR (-t) (by rwa [abs_neg])])
          (neg_pos.2 h5) (h4.comp tendsto_neg_atTop_atBot).neg
      refine ⟨fun t => τ (-t), hτ.comp contDiff_neg, fun t => ?_, h7.comp tendsto_neg_atBot_atTop,
        h6.comp tendsto_neg_atTop_atBot⟩
      have h8 := hτ' (-t)
      rw [deriv_comp_neg]
      simp only [Function.comp_apply, neg_neg] at h8
      linarith
    · exact exists_tendsto_zero hΛ hw.1.2 (fun t ht => by rw [hR t ht]; rfl) h1 h2
  refine ⟨fun t => ((v t).1, τ t, (v t).2.2), mem_univ _, ⟨⟨⟨hv.1.1.1, hτ⟩, hv.1.2⟩, ?_, ?_⟩,
    funext fun t => ?_⟩
  · obtain ⟨c, z, h3, ⟨f, hf, rfl⟩, h4⟩ := hv.2.1
    exact ⟨c, _, h3, ⟨f, hf, rfl⟩, h4.1, h1, h4.2.2⟩
  · obtain ⟨c, z, h3, ⟨f, hf, rfl⟩, h4⟩ := hv.2.2
    exact ⟨c, _, h3, ⟨f, hf, rfl⟩, h4.1, h2, h4.2.2⟩
  · have h3 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
    have h4 := hessian_boundary hu hu0 hq (hγs t).1.1 (hv.1.2 t).1.1 (hγs t).1.2 (hv.1.2 t).1.2
    rw [← h3] at h4
    have h5 := congrFun hvw t
    have h6 : hessian he u q (γ t) (v t) = _ := h4 (v t).2.1
    rw [linearisedFlow, h6] at h5
    rw [linearisedFlow, h4]
    exact Prod.ext (congrArg Prod.fst h5 :) (Prod.ext (hτ' t) (congrArg (fun v => v.2.2) h5 :))

end MonopoleFloer

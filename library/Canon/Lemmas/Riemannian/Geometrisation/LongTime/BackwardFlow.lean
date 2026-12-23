/-
The backward flow around a point whose ball survives with bounded curvature.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.HamiltonIvey.Relative
import Canon.Lemmas.Riemannian.PositiveRicci.ImprovedPinching
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.Surgery.Compactness.DerivativeBounds
import Canon.Lemmas.Riemannian.Surgery.Existence.LimitNonneg
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.RescaledFlow
import Canon.Lemmas.Riemannian.Surgery.Metric.PinchingPullback

/-!
# Backward flows at the scale of the curvature

Let the scalar curvature along the trajectories of the ball of radius `3 / √R` about a point be at
most `L R` back for the time `τ / R`.  Then every immersed piece of the ball of radius `1 / √R`
carries a flow for the time `τ / (2 R)` back with all derivatives of curvature bounded at the scale
`R` by constants of `L` and `τ` alone.  Pinching makes its Ricci curvature almost non-negative when
`R (1 + t)` is large.

* `Riemannian.Surgery.contMDiffOn_opens_of_comp`: a map into an open set is smooth with its
  composite.
* `Riemannian.Surgery.History.exists_backwardFlow`: the backward flows.

Route: Shi's estimates for the rescaled flow on the open ball.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A map into an open set is smooth where its composite with the inclusion is. -/
theorem contMDiffOn_opens_of_comp {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] {W : TopologicalSpace.Opens M} {f : Space n → W}
    {U : Set (Space n)} (h : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (Subtype.val ∘ f) U) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ f U := fun y hy => by
  have h' := contMDiffWithinAt_iff_target.1 (h y hy)
  exact contMDiffWithinAt_iff_target.2
    ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h'.1, h'.2⟩

namespace History

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S}

/-- **Backward flows at the scale of the curvature.** Where the scalar curvature along the
trajectories of the ball of radius `3 / √R` is at most `L R` for the time `τ / R`, the immersions
into the ball of radius `1 / √R` carry flows for the time `τ / (2 R)`, with
`|∇ᵐ Rm|² ≤ B m R^(m+2)` and, by pinching, `Ric ≥ -η` for every `η` above
`ε L R + exp (3 + 1/ε) / (1 + t - τ/R)`. -/
theorem exists_backwardFlow {L τ : ℝ} (hL : 2 ≤ L) (hτ : 0 < τ) :
    ∃ B : ℕ → ℝ, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S},
      H.IsBubblingOff P → ∀ {z : S.space.carrier} {R : ℝ}, 0 < R → τ / R ≤ S.finish →
      1 ≤ R * (1 + (S.finish - τ / R)) →
      (∀ w ∈ ball (S.metric S.finish) z (3 / √R),
        H.ScalLEBack (S.finish - τ / R) (fun _ => L * R) w) →
      ∀ (χ : Space 3 → S.space.carrier) (U : Set (Space 3)), IsOpen U →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ U →
        (∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) χ y)) →
        MapsTo χ U (ball (S.metric S.finish) z (1 / √R)) →
        ∃ G, Coord.IsFlowOn G (Icc (-(τ / 2 / R)) 0) U ∧
          (∀ y ∈ U, G 0 y = pullback (S.metric S.finish) χ y) ∧
          ∀ t ∈ Icc (-(τ / 2 / R)) 0, ∀ y ∈ U,
            (∀ m, Coord.derivSq (G t) m y ≤ B m * R ^ (m + 2)) ∧
            ∀ ε > 0, ∀ η, ε * (L * R) + Real.exp (3 + ε⁻¹) / (1 + (S.finish - τ / R)) ≤ η →
              (Coord.ricMatrix (G t) y + η • Coord.gram (G t) y).PosSemidef := by
  set L₀ := (36 + 6 * Real.exp 4) * (L / 2) with hL₀
  choose B hB using fun m => Shi.exists_derivSq_le_region.{u} 3 (L₀ ^ 2) (b := -(τ / 2)) (T := 0)
    (τ := τ / 2) (half_pos hτ) m
  refine ⟨B, fun {P S H} h {z R} hR hs hQ hscal χ U hU hχ hinj hmaps => ?_⟩
  set g₀ := S.metric S.finish
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hz : z ∈ ball g₀ z (3 / √R) := mem_ball_self _ z (by positivity)
  let W : TopologicalSpace.Opens S.space.carrier :=
    ⟨ball g₀ z (3 / √R), isOpen_ball _ z _⟩
  obtain ⟨G, A, Φ, hG, hslice, hinner, hscalG⟩ := h.exists_rescaledFlow hR hτ hs W
    fun x hx => (hscal x hx).isUnscathed
  have hne' : Nonempty W := ⟨⟨z, hz⟩⟩
  have hUW : ∀ y ∈ U, χ y ∈ W := fun y hy =>
    ball_subset_ball (div_le_div_of_nonneg_right (by norm_num) hsR.le) (hmaps hy)
  -- the immersion into the ball
  classical
  set ψ : Space 3 → W := fun y => if hy : χ y ∈ W then ⟨χ y, hy⟩ else ⟨z, hz⟩ with hψ
  have hval : ∀ y ∈ U, (ψ y : S.space.carrier) = χ y := fun y hy => by simp [hψ, hUW y hy]
  have hψs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U := contMDiffOn_opens_of_comp (hχ.congr hval)
  have hdval : ∀ y ∈ U, ∀ v, mfderiv (𝓡 3) (𝓡 3) χ y v =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → S.space.carrier) (ψ y)
        (mfderiv (𝓡 3) (𝓡 3) ψ y v) := fun y hy v => by
    have he : χ =ᶠ[𝓝 y] Subtype.val ∘ ψ :=
      eventually_of_mem (hU.mem_nhds hy) fun w hw => (hval w hw).symm
    rw [he.mfderiv_eq, mfderiv_comp y ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt hne)
      ((hψs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt hne)]
    rfl
  have hψi : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) := fun y hy v w hvw =>
    hinj y hy (by rw [hdval y hy, hdval y hy, hvw])
  -- the flow
  have hflow : IsRicciFlowOn (fun t => scaleMetric (G (R * t)) R⁻¹) (Icc (-(τ / 2 / R)) 0) := by
    refine (hG.rescale hR).mono (fun t ht => ?_) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (neg_nonpos.2 (by positivity)))
        (right_mem_Icc.2 (neg_nonpos.2 (by positivity))) (neg_ne_zero.2 (by positivity)))
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hR.le ht.2⟩
    have := mul_le_mul_of_nonneg_left ht.1 hR.le
    rw [mul_neg, mul_div_cancel₀ _ hR.ne'] at this
    linarith
  refine ⟨fun t => pullback (scaleMetric (G (R * t)) R⁻¹) ψ,
    hflow.isFlowOn_pullback hU hψs hψi, fun y hy => ?_, fun t ht y hy => ?_⟩
  · ext v w
    have h0 := (hinner (ψ y) (mfderiv (𝓡 3) (𝓡 3) ψ y v) (mfderiv (𝓡 3) (𝓡 3) ψ y w)).symm.trans
      (scaleMetric_inner hR _ _ _)
    show (scaleMetric (G (R * 0)) R⁻¹).inner (ψ y) _ _ = g₀.inner (χ y) _ _
    rw [mul_zero, ← hval y hy]
    refine (scaleMetric_inner (inv_pos.2 hR) _ _ _).trans ?_
    refine (congrArg (R⁻¹ * ·) h0).trans ((inv_mul_cancel_left₀ hR.ne' _).trans ?_)
    exact (congrArg₂ (fun a b => g₀.inner (ψ y : S.space.carrier) a b) (hdval y hy v)
      (hdval y hy w)).symm
  have hu : R * t ∈ Icc (-(τ / 2)) 0 := by
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hR.le ht.2⟩
    have := mul_le_mul_of_nonneg_left ht.1 hR.le
    rwa [mul_neg, mul_div_cancel₀ _ hR.ne'] at this
  have hu' : R * t ∈ Icc (-τ) 0 := ⟨by linarith [hu.1], hu.2⟩
  have hLR : ∀ u ∈ Icc (-τ) 0, ∀ x : W, Global.scal (G u) x ≤ L := fun u hu x => by
    have := (hscalG x _).1 (hscal x x.2) u hu
    rw [mul_comm L R] at this
    exact le_of_mul_le_mul_left this hR
  obtain ⟨hA, -, ⟨H', hH', -⟩, -, hΦ, hiso, -⟩ := hslice (R * t) hu'
  have hfin : S.finish + R * t / R = S.finish + t := by rw [mul_div_cancel_left₀ _ hR.ne']
  rw [hfin] at hA hiso
  refine ⟨fun m => ?_, fun ε hε η hη => ?_⟩
  · -- Shi's estimate for the rescaled flow
    rw [derivSq_pullback_of_contMDiffOn _ hU hψs hψi hy m,
      Global.derivSq_scaleMetric (inv_pos.2 hR), inv_pow, inv_inv, add_comm 2 m,
      mul_comm (B m)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set K : Set W := Subtype.val ⁻¹' {x | (letI : RiemannianBundle (fun x : S.space.carrier =>
        TangentSpace (𝓡 3) x) := ⟨g₀.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) z x) ≤ ENNReal.ofReal (2 / √R)}
    have hK : IsCompact K := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' ?_ fun x hx => ⟨⟨x, ?_⟩, rfl⟩
      · exact isCompact_setOf_riemannianEDist_le g₀ (IsComplete.of_compactSpace _) z _
      · exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (div_lt_div_of_pos_right (by norm_num) hsR))
    have hball : ball (G 0) (ψ y) 1 ⊆ K := by
      intro q hq
      have h2 := riemannianEDist_map_le (g := G 0) (h := g₀)
        (Φ := W.openPartialHomeomorphSubtypeCoe hne') (p := ψ y) (C := (√R)⁻¹)
        (R := ENNReal.ofReal 1) (contMDiff_subtype_val (n := ∞)).contMDiffOn (by positivity)
        (fun x _ v => by
          rw [Global.comapForm_apply, ← hinner x v v, scaleMetric_inner hR, inv_pow,
            Real.sq_sqrt hR.le]
          exact (inv_mul_cancel_left₀ hR.ne' _).ge)
        (fun x _ => mem_univ x) (q := q) hq
      let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨g₀.toRiemannianMetric⟩
      refine (Manifold.riemannianEDist_triangle (y := χ y)).trans ?_
      rw [show χ y = (ψ y : S.space.carrier) from (hval y hy).symm]
      have hm1 := hmaps hy
      rw [← hval y hy] at hm1
      refine (add_le_add (le_of_lt hm1)
        (h2.trans (mul_le_mul' le_rfl hq.le))).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), mul_one, ← one_div]
      exact ENNReal.ofReal_le_ofReal (by rw [← add_div]; norm_num)
    have hL2 : ∀ u ∈ Icc (-(τ / 2) - τ / 2) 0, ∀ x ∈ K, Global.derivSq (G u) 0 x ≤ L₀ ^ 2 :=
      fun u hu x _ => by
        have hu'' : u ∈ Icc (-τ) 0 := ⟨by linarith [hu.1], hu.2⟩
        obtain ⟨hmem, -, ⟨H', hH', -⟩, hemb, hsm, hiso, -⟩ := hslice u hu''
        set Ψ := hemb.toOpenPartialHomeomorph (fun z : W => Φ u z)
        have hx := hLR u hu'' x
        rw [Global.scal_comp_eq (Φ := Ψ) hsm.contMDiffOn (fun z _ v w => hiso z v w) (mem_univ x),
          Global.scal_scaleMetric hR, inv_mul_le_iff₀ hR] at hx
        rw [Geometrisation.derivSq_comp_eq (Φ := Ψ) hsm.contMDiffOn (fun z _ v w => hiso z v w)
          (mem_univ x) 0, Global.derivSq_scaleMetric hR, inv_mul_le_iff₀ (by positivity)]
        have hτu : -(τ / R) ≤ u / R := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hu''.1 hR.le
        refine ((hH'.isValid.pinched _ hmem).derivSq_zero_le_of_scal_le (Q := L / 2 * R)
          (by linarith) (hQ.trans ?_) (hx.trans_eq (by ring))).trans_eq (by rw [hL₀]; ring)
        exact mul_le_mul (le_mul_of_one_le_left hR.le (by linarith)) (by linarith) (by linarith)
          (by positivity)
    exact hB m G 0 (ψ y) K (hG.mono (fun u hu => ⟨by linarith [hu.1], hu.2⟩) ordConnected_Icc
        (nontrivial_of_lt (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
          (by linarith))) (right_mem_Icc.2 (by linarith)) hK hball hL2 m le_rfl (R * t) hu
  · -- pinching in the slice
    set g₁ := scaleMetric (G (R * t)) R⁻¹
    set Ψ : Space 3 → (A (R * t)).space.carrier := (fun x : W => Φ (R * t) x) ∘ ψ
    have hΨd : ∀ w ∈ U, mfderiv (𝓡 3) (𝓡 3) Ψ w =
        (mfderiv (𝓡 3) (𝓡 3) (fun x : W => Φ (R * t) x) (ψ w)).comp
          (mfderiv (𝓡 3) (𝓡 3) ψ w) := fun w hw =>
      mfderiv_comp w ((hΦ (ψ w)).mdifferentiableAt hne)
        ((hψs.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt hne)
    have hΨ : ∀ w ∈ U, ∀ a b, pullback g₁ ψ w a b =
        pullback ((A (R * t)).metric (S.finish + t)) Ψ w a b := fun w hw a b => by
      show (scaleMetric (G (R * t)) R⁻¹).inner (ψ w) _ _ =
        ((A (R * t)).metric (S.finish + t)).inner (Ψ w) (mfderiv (𝓡 3) (𝓡 3) Ψ w a)
          (mfderiv (𝓡 3) (𝓡 3) Ψ w b)
      rw [hΨd w hw]
      refine (scaleMetric_inner (inv_pos.2 hR) _ _ _).trans ?_
      refine (congrArg (R⁻¹ * ·) ((hiso _ _ _).symm.trans (scaleMetric_inner hR _ _ _))).trans ?_
      exact inv_mul_cancel_left₀ hR.ne' _
    have hm := isMetricOn_pullback_of_injective_mfderiv g₁ hU hψs hψi
    have hΨs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ U := hΦ.comp_contMDiffOn hψs
    have hΨi : ∀ w ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Ψ w) := fun w hw a b hab => by
      by_contra hne
      have := hm.pos w hw (a - b) (sub_ne_zero.2 hne)
      refine (this.trans_eq (hΨ w hw _ _)).ne' ?_
      show ((A (R * t)).metric (S.finish + t)).inner (Ψ w) _ (mfderiv (𝓡 3) (𝓡 3) Ψ w (a - b)) = 0
      rw [map_sub, hab, sub_self, map_zero]
    have ht0 : 0 ≤ S.finish + t := by
      have : τ / 2 / R ≤ τ / R := div_le_div_of_nonneg_right (half_le_self hτ.le) hR.le
      linarith [ht.1]
    have hp : HamiltonIvey.IsPinchedIn (pullback g₁ ψ) y (S.finish + t) := by
      refine (HamiltonIvey.isPinchedIn_pullsBack_iff (τ := id) hm
        (isMetricOn_pullback_of_injective_mfderiv _ hU hΨs hΨi) hy hy contDiffAt_id ?_ ht0).2
        ((hH'.isValid.pinched _ hA).isPinchedIn_pullback ht0 hU hΨs hΨi hy)
      filter_upwards [hU.mem_nhds hy] with w hw
      intro u v
      simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply]
      exact hΨ w hw u v
    have hsc : Coord.scal (pullback g₁ ψ) y ≤ L * R := by
      rw [scal_pullback_of_contMDiffOn _ hU hψs hψi hy,
        Global.scal_scaleMetric (inv_pos.2 hR), inv_inv, mul_comm L R]
      exact mul_le_mul_of_nonneg_left (hLR _ hu' _) hR.le
    have hone : 1 ≤ (1 + (S.finish - τ / R))⁻¹ * (1 + (S.finish + t)) := by
      rw [inv_mul_eq_div, one_le_div (by linarith)]
      have : τ / 2 / R ≤ τ / R := div_le_div_of_nonneg_right (half_le_self hτ.le) hR.le
      linarith [ht.1]
    have hsemi := Coord.posSemidef_ricMatrix_sub hm hy (c := -η) fun v => by
      refine le_trans ?_ (hp.neg_le_ricci_of_one_le ht0 hm hy hε hone v)
      refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) ?_
      · refine le_trans ?_ hη
        rw [div_eq_mul_inv]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (max_le hsc (by positivity)) hε.le) le_rfl
      · rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (hm.pos y hy v hv).le
    simpa [sub_eq_add_neg] using hsemi

end History

end Riemannian.Surgery

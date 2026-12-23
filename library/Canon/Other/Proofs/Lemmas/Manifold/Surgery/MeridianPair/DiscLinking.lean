import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian

/-!
# Linking numbers of the edge of a disc

The edge of a disc does not link a loop that misses the disc, and a field along the edge that
leaves the disc everywhere has linking number zero.

## Main results

* `Canon.gaussLinkingIntegral_eq_zero_of_disc`
* `Canon.hasPushOffLinking_rim_zero`
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology unitInterval

namespace Canon

variable {η : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The edge of a disc does not link a loop that misses the disc. -/
theorem gaussLinkingIntegral_eq_zero_of_disc (hη : ContDiff ℝ ∞ η)
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : ContDiff ℝ 1 δ) (hδp : Periodic δ 1)
    (hmiss : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t, η z ≠ δ t) :
    gaussLinkingIntegral (fun t => η (rimPoint t)) δ = 0 := by
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => η (q.1 • rimPoint q.2)
  have hF : ContDiff ℝ ∞ F := hη.comp (contDiff_fst.smul (contDiff_rimPoint.comp contDiff_snd))
  let Γ : unitInterval → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => F ((u : ℝ), t)
  have hd : Continuous fun q : unitInterval × ℝ => deriv (Γ q.1) q.2 := by
    have e : (fun q : unitInterval × ℝ => deriv (Γ q.1) q.2) =
        fun q => fderiv ℝ F ((q.1 : ℝ), q.2) (0, 1) :=
      funext fun q => ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 (q.1 : ℝ)).prodMk (hasDerivAt_id q.2))).deriv
    rw [e]
    exact ((hF.continuous_fderiv (by simp)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).clm_apply
        continuous_const
  have hΓ : ∀ u : unitInterval, AreDisjointLoops (Γ u) δ := fun u =>
    ⟨(hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hδ,
      fun t => by simp [Γ, F, periodic_rimPoint t], hδp, fun s t => hmiss _ (by
        simpa [norm_rimPoint, abs_of_nonneg u.2.1] using u.2.2) t⟩
  have h := gaussLinkingIntegral_eq_of_homotopy (Γ := Γ) (Δ := fun _ => δ)
    (hF.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) hd
    (hδ.continuous.comp continuous_snd) ((hδ.continuous_deriv le_rfl).comp continuous_snd) hΓ 1 0
  rw [show (fun t => η (rimPoint t)) = Γ 1 by funext t; simp [Γ, F], h,
    show Γ 0 = fun _ => η 0 by funext t; simp [Γ, F]]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]

/-- A field along the edge of an embedded disc that is never tangent to the disc has linking
number zero. -/
theorem hasPushOffLinking_rim_zero (hη : ContDiff ℝ ∞ η)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ η z))
    (hinj : InjOn η (closedBall 0 1)) {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v)
    (hvp : Periodic v 1) (hout : ∀ t w, fderiv ℝ η (rimPoint t) w ≠ v t) :
    HasPushOffLinking (fun t => η (rimPoint t)) v 0 := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1, ε ≠ 0 →
      η p.1 ≠ η (rimPoint p.2) + ε • v p.2 := by
    refine ((isCompact_closedBall _ _).prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun ⟨z₀, t₀⟩ ⟨hz₀, _⟩ => ?_
    by_cases he : η z₀ = η (rimPoint t₀)
    · obtain rfl := hinj hz₀ (rimPoint_mem t₀) he
      set A := fderiv ℝ η (rimPoint t₀)
      set T : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        A.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
          (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (v t₀)
      have hT : Injective T := (injective_iff_map_eq_zero _).2 fun ⟨w, e⟩ h => by
        simp [T, sub_eq_zero] at h
        rcases eq_or_ne e 0 with rfl | he0
        · simp only [zero_smul] at h
          simpa using himm _ hz₀ (h.trans (map_zero A).symm)
        · exact absurd (by rw [map_smul, h, inv_smul_smul₀ he0]) (hout t₀ (e⁻¹ • w))
      obtain ⟨κ, hκ, hκT⟩ := T.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT)
      have hκ' : (0 : ℝ) < κ := hκ
      set c : ℝ := 1 / (4 * κ)
      have hc : 0 < c := by positivity
      have h1 := ((hη.contDiffAt (x := rimPoint t₀)).hasStrictFDerivAt (by simp)).isLittleO.def hc
      have hcont : Continuous fun q : ℝ × ℂ × ℝ => (q.2.1, rimPoint q.2.2) :=
        continuous_snd.fst.prodMk (contDiff_rimPoint.continuous.comp continuous_snd.snd)
      filter_upwards
        [(hcont.tendsto' (0, rimPoint t₀, t₀) (rimPoint t₀, rimPoint t₀) rfl).eventually
          h1, (((hv.continuous.comp continuous_snd.snd).tendsto' ((0 : ℝ), rimPoint t₀, t₀)
            (v t₀) rfl).eventually (closedBall_mem_nhds _ hc))] with ⟨ε, a, t⟩ ha hb hε e
      simp only [comp_apply, dist_eq_norm] at ha hb
      have h2 := hκT.le_mul_dist (a - rimPoint t, ε) 0
      have h3 : T (a - rimPoint t, ε) = -(η a - η (rimPoint t) - A (a - rimPoint t)) +
          ε • (v t - v t₀) := by
        simp [T, e, smul_sub]
      simp only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe, h3] at h2
      have h4 : ‖-(η a - η (rimPoint t) - A (a - rimPoint t)) + ε • (v t - v t₀)‖ ≤
          c * ‖a - rimPoint t‖ + |ε| * c := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        exact add_le_add ha (mul_le_mul_of_nonneg_left hb (abs_nonneg ε))
      have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 hκ'.le)
      have h6 := le_max_left ‖a - rimPoint t‖ |ε|
      have h7 := le_max_right ‖a - rimPoint t‖ |ε|
      simp only [Prod.norm_def, Real.norm_eq_abs] at h5
      have h8 : (κ : ℝ) * (c * ‖a - rimPoint t‖ + |ε| * c) = (‖a - rimPoint t‖ + |ε|) / 4 := by
        simp only [c]
        field_simp
      rw [h8] at h5
      linarith [abs_pos.2 hε, norm_nonneg (a - rimPoint t)]
    · have hc : Continuous fun q : ℝ × ℂ × ℝ => η (rimPoint q.2.2) + q.1 • v q.2.2 :=
        ((hη.continuous.comp (contDiff_rimPoint.continuous.comp continuous_snd.snd))).add
          (continuous_fst.smul (hv.continuous.comp continuous_snd.snd))
      filter_upwards [(isOpen_ne_fun (hη.continuous.comp continuous_snd.fst) hc).mem_nhds
        (show ((0 : ℝ), z₀, t₀) ∈ _ by simpa using he)] with q hq _ using hq
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0
  rw [Int.cast_zero]
  refine gaussLinkingIntegral_eq_zero_of_disc hη
    (((hη.comp contDiff_rimPoint).add (hv.const_smul ε)).of_le (by simp))
    (fun t => by simp only [periodic_rimPoint t, hvp t]) fun z hz t e => ?_
  refine hε (z, Int.fract t) ⟨hz, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (ne_of_gt hε0) ?_
  show η z = η (rimPoint (Int.fract t)) + ε • v (Int.fract t)
  rw [show Int.fract t = t - (⌊t⌋ : ℤ) * 1 by rw [Int.fract, mul_one],
    periodic_rimPoint.sub_int_mul_eq, hvp.sub_int_mul_eq, e]

end Canon

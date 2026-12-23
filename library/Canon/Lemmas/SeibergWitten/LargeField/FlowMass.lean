/-
The mass of a solution over an open set along a line of the field.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.SeibergWitten.LargeField.LocalMass
import Canon.Lemmas.SeibergWitten.LargeField.VortexArc

/-!
# The mass along a line of the field

Let `(a, φ)` be a solution with the perturbation `r v - b` over an open set `U` of a closed
three-manifold. The mass with a weight that is carried along by the flow of the field `v` changes
slowly: its derivative is bounded by its root. So the mass near a point of `U` is bounded by the
mass near each point before and after it on its line, as long as the line stays in `U`.

## Main results

* `SeibergWitten.LargeField.exists_sqrt_integral_flow_le`: the mass with a weight that is carried
  along by the flow.
* `SeibergWitten.LargeField.exists_mass_le_of_isMIntegralCurveOn`: the mass along a line of the
  field.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {Θ : ℝ → Y → Y}
  (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Θ p.1 p.2)
  (hΘ0 : ∀ y, Θ 0 y = y)
  (hΘ : ∀ y, IsMIntegralCurve (fun t => Θ t y) fun x => ∑ k, v x k • e k x)
  (hΘa : ∀ s t y, Θ (s + t) y = Θ s (Θ t y))

include hΘs hΘ0 hΘ hΘa in
/-- **The derivative of a function that is carried along by a flow.** -/
theorem hasDerivAt_comp_flow_neg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (s : ℝ) (y : Y) :
    HasDerivAt (fun s => f (Θ (-s) y))
      (-((fun k => frameDeriv e k (fun y => f (Θ (-s) y)) y) ⬝ᵥ v y)) s := by
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => f (Θ (-s) y) :=
    hf.comp (hΘs.comp (contMDiff_const.prodMk contMDiff_id))
  have h1 := hasDerivAt_comp_integralCurve (t := 0) (hΘ y) (hg.mdifferentiableAt (by simp))
  have h2 : HasDerivAt (fun σ => s - σ) (-1) s := (hasDerivAt_id s).const_sub s
  have h3 : HasDerivAt (fun σ => f (Θ (-s) (Θ (s - σ) y))) _ s :=
    HasDerivAt.scomp (g₁ := fun ε => f (Θ (-s) (Θ ε y))) s (by rwa [sub_self]) h2
  have h4 : (fun σ => f (Θ (-s) (Θ (s - σ) y))) = fun σ => f (Θ (-σ) y) := funext fun σ => by
    rw [← hΘa, neg_add_eq_sub, sub_sub_cancel_left]
  rw [h4, hΘ0] at h3
  refine h3.congr_deriv ?_
  rw [neg_one_smul]
  simp only [dotProduct, smul_eq_mul, mul_comm]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {U : Set Y}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hU : IsOpen U)
  (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
  (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0)

include hΘs hΘ0 hΘ hΘa hdir hn hv hv1 hb hU hv0 hb0 in
/-- **The mass with a weight that is carried along by the field** changes slowly. -/
theorem exists_sqrt_integral_flow_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) {S : ℝ} (hS : 0 < S) (hχS : tsupport χ ⊆ Ioo (-S) S) {ζ : Y → ℝ}
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (hζ0 : ∀ y, 0 ≤ ζ y) {L : ℝ}
    (hζU : ∀ s ∈ uIcc 0 L, tsupport (fun y => ζ (Θ (-s) y)) ⊆ U) {κ : ℝ} (hκ : 0 < κ) (D : ℝ) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, IsTamePathOn he u v b κ r D S U z →
      √(1 + ∫ t in (-S)..S, ∫ y in U, (χ t * ζ (Θ (-L) y)) ^ 2 *
        (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) ≤
      √(1 + ∫ t in (-S)..S, ∫ y in U, (χ t * ζ y) ^ 2 *
        (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) + C / 2 * |L| := by
  have hζs : IsSmoothFunctionFamily fun s y => ζ (Θ (-s) y) :=
    hζ.comp (hΘs.comp (contMDiff_fst.neg.prodMk contMDiff_snd))
  obtain ⟨N, hN⟩ := exists_isCutOff_mul (he := he) hχ hχc hχ0 hζs (fun _ _ => hζ0 _) (min 0 L)
    (max 0 L) S U
  obtain ⟨C, hC, h⟩ := exists_abs_integral_frameDeriv_le (he := he) hdir hn hv (fun y _ => hv1 y) hb
    hS hU hv0 hb0 hκ N D
  refine ⟨C, hC, fun r hr z hz => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hs := (hz.isPathAt 0 (by rwa [abs_zero]) y₀ hy₀).smooth
  have hα := (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs).continuous
  have hζ2 : IsSmoothFunctionFamily fun s y => ζ (Θ (-s) y) ^ 2 := hζs.pow 2
  have hd : Continuous fun p : ℝ × Y =>
      (fun k => frameDeriv e k (fun y => ζ (Θ (-p.1) y) ^ 2) p.2) ⬝ᵥ v p.2 :=
    continuous_finsetSum _ fun k _ => (hζ2.pathDeriv he (some k)).continuous.mul
      ((continuous_apply k).comp (hv.continuous.comp continuous_snd))
  have hp : Continuous fun p : ℝ × ℝ × Y => (p.1, p.2.2) := by fun_prop
  have hχ' : Continuous fun p : ℝ × ℝ × Y => χ p.2.1 := hχ.continuous.comp (by fun_prop)
  let G : C(ℝ × ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.2.1 p.2.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub ((hα.comp continuous_snd).norm.pow 2)).abs⟩
  let w : C(ℝ × ℝ × Y, ℝ) := ⟨fun p => (χ p.2.1 * ζ (Θ (-p.1) p.2.2)) ^ 2,
    (hχ'.mul (hζs.continuous.comp hp)).pow 2⟩
  let w' : C(ℝ × ℝ × Y, ℝ) := ⟨fun p => χ p.2.1 ^ 2 *
    -((fun k => frameDeriv e k (fun y => ζ (Θ (-p.1) y) ^ 2) p.2.2) ⬝ᵥ v p.2.2),
      (hχ'.pow 2).mul (hd.comp hp).neg⟩
  have h1 (s t : ℝ) (y : Y) : HasDerivAt (fun s => (w * G) (s, t, y)) ((w' * G) (s, t, y)) s := by
    refine (((hasDerivAt_comp_flow_neg hΘs hΘ0 hΘ hΘa (hζ.pow 2) s y).const_mul (χ t ^ 2)).mul_const
      (G (s, t, y))).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact congrArg (· * G (s, t, y)) (mul_pow _ _ _)
  have h2 := sqrt_one_add_le_of_hasDerivAt (a := 0) (b := L) (C := C)
    (fun s _ => hasDerivAt_slabIntegral_curry (he := he) (U := U) (a := -S) (b := S) h1 s)
    (fun s _ => slabIntegral_nonneg hU.measurableSet (by linarith) fun t _ y _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (hC.le.trans hr) (abs_nonneg _))) fun s hs => by
      have h3 := hN 0 (by simpa only [add_zero]) s hs (hζU s hs)
      simp only [add_zero] at h3
      rw [← abs_neg, ← map_neg]
      refine Eq.trans_le (congrArg abs (intervalIntegral.integral_congr fun t _ =>
        integral_congr_ae (.of_forall fun y => ?_))) (h _ h3 r hr z hz)
      have h4 : (fun k => frameDeriv e k (fun y => (χ t * ζ (Θ (-s) y)) ^ 2) y) =
          χ t ^ 2 • fun k => frameDeriv e k (fun y => ζ (Θ (-s) y) ^ 2) y := by
        simp only [mul_pow]
        exact funext fun k => frameDeriv_clm_apply e k (χ t ^ 2 • ContinuousLinearMap.id ℝ ℝ)
          ((hζ2.contMDiff s).mdifferentiableAt (by simp))
      rw [h4, smul_dotProduct]
      change -(χ t ^ 2 * -_ * G (s, t, y)) = _
      rw [mul_neg, neg_mul, neg_neg]
      rfl
  rw [sub_zero] at h2
  refine h2.trans_eq (congrArg (fun x => √(1 + x) + C / 2 * |L|) ?_)
  refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
  change (χ t * ζ (Θ (-0) y)) ^ 2 * _ = _
  rw [neg_zero, hΘ0]
  rfl

include hdir hn hv hv1 hb hU hv0 hb0 in
/-- **The mass along a line of the field** is bounded by the mass at its beginning. -/
theorem exists_mass_le_of_isMIntegralCurveOn {γ : ℝ → Y} {L : ℝ}
    (hγ : IsMIntegralCurveOn γ (fun x => ∑ k, v x k • e k x) (uIcc 0 L))
    (hγU : MapsTo γ (uIcc 0 L) U) {V : Set Y} (hV : V ∈ 𝓝 (γ 0)) (D : ℝ) : ∃ C, 0 < C ∧
      ∃ W ∈ 𝓝 (γ L), ∀ r, C ≤ r → ∀ z, IsPathOn he u v b r D 3 U z →
        mass he u v r z 3 V ≤ D → mass he u v r z 1 W ≤ C := by
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, ∑ k, v x k • e k x⟩ : TangentBundle (𝓡 3) Y) :=
    .sum_section fun k _ => (contMDiff_pi_space.1 hv k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he k)
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘa, -⟩ := exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have hγΘ : ∀ s ∈ uIcc 0 L, γ s = Θ s (γ 0) := fun s hs =>
    eqOn_uIcc_of_isMIntegralCurveOn hX hγ ((hΘ _).isMIntegralCurveOn _) (hΘ0 _).symm hs
  have hΘc := hΘs.continuous
  have hN : ∀ᶠ y in 𝓝 (γ 0), ∀ s ∈ uIcc 0 L, Θ s y ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun s hs =>
      (hΘc.comp continuous_swap).continuousAt.eventually_mem (hU.mem_nhds
        (show Θ s (γ 0) ∈ U from hγΘ s hs ▸ hγU hs))
  obtain ⟨N, hNV, hNo, hγN⟩ := mem_nhds_iff.1 (Filter.inter_mem hV hN)
  obtain ⟨ζ, hζ0, hζ1, hζ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hNo.isClosed_compl isClosed_singleton (disjoint_compl_left_iff_subset.2
      (singleton_subset_iff.2 hγN))
  have hζN : tsupport ζ ⊆ N := fun y => not_imp_not.1 fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (hζ0.filter_mono (nhds_le_nhdsSet h))
  rw [nhdsSet_singleton] at hζ1
  -- the piece that the support sweeps out
  have hA : IsCompact ((fun p : ℝ × Y => Θ p.1 p.2) '' (uIcc 0 L ×ˢ tsupport ζ)) :=
    (isCompact_uIcc.prod (isClosed_tsupport ζ).isCompact).image hΘc
  obtain ⟨O, hO, hAO, hOU⟩ := hA.exists_isOpen_closure_subset (hU.mem_nhdsSet.2 (by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    exact (hNV (hζN hy)).2 s hs))
  have hOU' := subset_closure.trans hOU
  have hζO (s : ℝ) (hs : s ∈ uIcc 0 L) : tsupport (fun y => ζ (Θ (-s) y)) ⊆ O := fun y hy =>
    hAO ⟨(s, Θ (-s) y), ⟨hs, tsupport_comp_subset_preimage ζ (hΘc.comp (.prodMk_right (-s))) hy⟩, by
      change Θ s (Θ (-s) y) = y
      rw [← hΘa, add_neg_cancel, hΘ0]⟩
  obtain ⟨χ, hχ, hχc, hχS, hχ0, hχ1, hχ1'⟩ := exists_timeCutOff (S' := 1) (S := 2) one_lt_two
    two_pos
  obtain ⟨κ, hκ, ht⟩ := exists_isTamePathOn (he := he) hdir hn hv hv1 hb hU hOU (S := 3) (S' := 2)
    (by norm_num) (by norm_num)
  obtain ⟨C, hC, h⟩ := exists_sqrt_integral_flow_le (he := he) hΘs hΘ0 hΘ hΘa hdir hn hv hv1 hb hO
    (fun y hy => hv0 y (hOU' hy)) (fun y hy => hb0 y (hOU' hy)) hχ hχc hχ0 two_pos hχS ζ.contMDiff
    (fun y => (hζ y).1) hζO (zero_lt_one.trans_le hκ) D
  refine ⟨(√(1 + D) + C / 2 * |L|) ^ 2 + C + κ, by positivity, {y | ζ (Θ (-L) y) = 1} ∩ O,
    Filter.inter_mem ?_ ?_, fun r hr z hz hD => ?_⟩
  · refine (hΘc.comp (.prodMk_right (-L))).continuousAt.eventually (p := fun x => ζ x = 1) ?_
    change ∀ᶠ x in 𝓝 (Θ (-L) (γ L)), ζ x = 1
    rwa [hγΘ L right_mem_uIcc, ← hΘa, neg_add_cancel, hΘ0]
  · refine hO.mem_nhds (hAO ⟨(L, γ 0), ⟨right_mem_uIcc, subset_tsupport _ ?_⟩,
      (hγΘ L right_mem_uIcc).symm⟩)
    rw [Function.mem_support, hζ1.self_of_nhds]
    exact one_ne_zero
  have hE : 0 ≤ (√(1 + D) + C / 2 * |L|) ^ 2 := sq_nonneg _
  have hr0 : 0 ≤ r := by linarith
  have hs := (hz.isPathAt 0 (by simp) (γ 0) (hγU left_mem_uIcc)).smooth
  have hα := (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs).continuous
  let G : C(ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub (hα.norm.pow 2)).abs⟩
  have hG (p : ℝ × Y) : 0 ≤ G p := mul_nonneg hr0 (abs_nonneg _)
  let w (η : C(Y, ℝ)) : C(ℝ × Y, ℝ) := ⟨fun p => (χ p.1 * η p.2) ^ 2,
    ((hχ.continuous.comp continuous_fst).mul (η.continuous.comp continuous_snd)).pow 2⟩
  have h2 := h r (by linarith) z (ht r (by linarith) D z hz)
  have h3 := integral_le_slabIntegral_mul (he := he) (F := G)
    (w := w ⟨fun y => ζ (Θ (-L) y), ζ.contMDiff.continuous.comp (hΘc.comp (.prodMk_right (-L)))⟩)
    (U := O) (K := {y | ζ (Θ (-L) y) = 1} ∩ O) (a := -1) (b := 1) (c := -2) (d := 2) hG
    (fun _ => sq_nonneg _) hO.measurableSet inter_subset_right (by norm_num) (by norm_num)
    (by norm_num) fun t ht y hy => by
      change 1 ≤ (χ t * ζ (Θ (-L) y)) ^ 2
      rw [hχ1' t (abs_le.2 ht), show ζ (Θ (-L) y) = 1 from hy.1, one_mul, one_pow]
  have h4 := slabIntegral_mul_le_integral (he := he) (F := G) (w := w ⟨ζ, ζ.contMDiff.continuous⟩)
    (U := O) (K := V) (a := -2) (b := 2) (c := -2) (d := 2) hG
    (fun p => pow_le_one₀ (mul_nonneg (hχ0 _) (hζ _).1) (mul_le_one₀ (hχ1 _) (hζ _).1 (hζ _).2))
    hO.measurableSet le_rfl (by norm_num) le_rfl fun t y h => by
      have h5 : χ t * ζ y ≠ 0 := fun h5 =>
        h ((congrArg (· ^ 2) h5).trans (zero_pow two_ne_zero))
      exact ⟨Ioo_subset_Icc_self (hχS (subset_tsupport _ (left_ne_zero_of_mul h5))),
        (hNV (hζN (subset_tsupport _ (right_ne_zero_of_mul h5)))).1⟩
  have h5 := (Real.sqrt_le_iff.1 (h2.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right
    (h4.trans ((mass_mono hdir hv hs hr0 subset_rfl (by norm_num) (by norm_num)).trans hD)) 1))
      _))).2
  refine h3.trans (le_trans ?_ (by linarith :
    (√(1 + D) + C / 2 * |L|) ^ 2 ≤ (√(1 + D) + C / 2 * |L|) ^ 2 + C + κ))
  exact (le_add_of_nonneg_left zero_le_one).trans h5

end SeibergWitten.LargeField

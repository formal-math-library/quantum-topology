/-
The extended Hessians near hills as quadratic forms.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.LiftLimits
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# The extended Hessians near hills

Let critical points near smaller and smaller hills tend to a critical point on the boundary whose
rate is positive.  There the hill has a negative value.  So, as quadratic forms, the extended
Hessians at the pairs below are in the end at most the one at the limit plus a term in the direction
of its spinor, which is an eigenvector.

## Main results

* `MonopoleFloer.TendsToPair.eventually_inner_sliceOperator_le`: the extended Hessian depends
  continuously on the point.
* `MonopoleFloer.sliceOperator_spinor`: the spinor of a critical point on the boundary.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_inner_sliceOperator_le`: **the bound**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace Module
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open SeibergWitten (direction jetValue)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

include hu hu0

/-- The extended Hessians at the pairs below points which tend to a point, as quadratic forms. -/
theorem TendsToPair.eventually_inner_sliceOperator_le {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (h : TendsToPair e c c₀) (hc : ∀ᶠ n in atTop, IsConfiguration e (c n))
    (h₀ : IsConfiguration e c₀) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ (hx : IsSmoothField (c n).blowDown) (hx₀ : IsSmoothField c₀.blowDown)
        (v : FrameFields he SpinorPair), ⟪sliceOperator hn hq.isSmoothMap hx v, v⟫ ≤
          ⟪sliceOperator hn hq.isSmoothMap hx₀ v, v⟫ + ε * ‖v‖ ^ 2 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨δ, hδ, h1, hδx, hp, hρ⟩ := exists_isTendingFamily hu hu0 hT h₀ hc h
  obtain ⟨B, B', hB, hv⟩ := exists_tendsto_extension (comp_mem_tendingTerms
    (isSmoothTerm_pairTerm hu hu0 hn hq hT) (isTendingFamily_blowDown hu hu0 hδ hp hρ))
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_map'_iff.1 hB)).eventually_lt_const hε
  filter_upwards [h2, hδx] with n h3 h4 hx hx₀ v
  have key {c : BlownUp Y} (i : Option ℕ) (hi : δ i = c) (hx : IsSmoothField c.blowDown) :
      (sliceOperator hn hq.isSmoothMap hx v : Completion (FrameFields e.isFrame SpinorPair)) =
        B i v - freeOperator hn v := by
    subst hi
    have h5 := freeOperator_sub_pairTerm hn hq.isSmoothMap hx
    rw [(hv i).1, ← Completion.coe_sub, ← LinearMap.sub_apply, ← neg_sub, h5, neg_neg]
  have h6 := Completion.inner_coe (𝕜 := ℝ) (sliceOperator hn hq.isSmoothMap hx v) v
  have h7 := Completion.inner_coe (𝕜 := ℝ) (sliceOperator hn hq.isSmoothMap hx₀ v) v
  rw [key _ h4 hx, inner_sub_left] at h6
  rw [key _ h1 hx₀, inner_sub_left] at h7
  have h5 : ⟪(B (some n) - B none) (v : Completion (FrameFields e.isFrame SpinorPair)), v⟫ ≤
      ε * ‖v‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [Completion.norm_coe, pow_two, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (((B (some n) - B none).le_opNorm _).trans ?_) (norm_nonneg _)
    rw [Completion.norm_coe]
    exact mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
  rw [_root_.sub_apply, inner_sub_left] at h5
  linarith

omit hu hu0 [T2Space Y] [ConnectedSpace Y] in
/-- A radial change of the perturbation raises the extended Hessian at most in the direction of the
spinor, if it does not stretch the spinor. -/
theorem inner_sliceOperator_add_le {p : Field Y → Field Y} (hq : IsSmoothMap q) (hp : IsSmoothMap p)
    (hqp : IsSmoothMap (q + p)) {c : BlownUp Y} (hc : IsConfiguration e c) {k m : ℝ}
    (h1 : ∀ h, IsSmoothField h → fieldDerivative p ![h] c.blowDown = (0, k • h.2 +
      (m * ∫ y, ⟪c.blowDown.2 y, h.2 y⟫ ∂frameVolume e) • c.blowDown.2)) (hk : k ≤ 0)
    {φ : FrameFields he SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor))
    (hx : IsSmoothField c.blowDown) (v : FrameFields he SpinorPair) :
    ⟪sliceOperator hn hqp hx v, v⟫ ≤
      ⟪sliceOperator hn hq hx v, v⟫ + m * c.radius ^ 2 * ⟪φ, v⟫ ^ 2 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain rfl : φ = spinorField e hc.1.2 := FrameFields.ext' hφ
  have h2 : 0 ≤ ⟪spinorPart e v, v⟫ := by
    have h : ⟪spinorPart e v, v⟫ = ⟪spinorPart e v, spinorPart e v⟫ :=
      isSymmetric_spinorPart (spinorPart e v) v
    exact h ▸ real_inner_self_nonneg
  rw [sliceOperator_add hn hq hp hqp hc h1 hx]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, inner_add_left, real_inner_smul_left]
  have h3 := mul_nonpos_of_nonpos_of_nonneg hk h2
  linarith

omit hu hu0 [ConnectedSpace Y] in
/-- Bounds for quadratic forms on smooth sections are bounds for the parts of order zero. -/
theorem inner_le_of_isZeroPart
    {Z Z' : Lp SpinorPair 2 (frameVolume e) →L[ℝ] Lp SpinorPair 2 (frameVolume e)}
    {L L' : End ℝ (FrameFields he SpinorPair)} (hZ : IsZeroPart sliceSymbol Z L)
    (hZ' : IsZeroPart sliceSymbol Z' L') {φ : FrameFields he SpinorPair} {M ε : ℝ}
    (h : ∀ v, ⟪L v, v⟫ ≤ ⟪L' v, v⟫ + M * ⟪φ, v⟫ ^ 2 + ε * ‖v‖ ^ 2)
    (w : Lp SpinorPair 2 (frameVolume e)) :
    ⟪Z w, w⟫ ≤ ⟪Z' w, w⟫ + M * ⟪φ.toLp, w⟫ ^ 2 + ε * ‖w‖ ^ 2 := by
  have key {Z : Lp SpinorPair 2 (frameVolume e) →L[ℝ] Lp SpinorPair 2 (frameVolume e)}
      {L : End ℝ (FrameFields he SpinorPair)} (hZ : IsZeroPart sliceSymbol Z L)
      (v : FrameFields he SpinorPair) : ⟪Z v.toLp, v.toLp⟫ = ⟪L v, v⟫ -
        ⟪diracL he sliceSymbol _ isFrameChange_one (smoothJet he ⟨v, v.contMDiff⟩), v.toLp⟫ := by
    have h1 := hZ v
    rw [perturbed_apply, jetValue_smoothJet] at h1
    rw [← FrameFields.inner_toLp, ← h1, inner_add_left, add_sub_cancel_left]
  refine (denseRange_toLpIsometry (F := SpinorPair) (he := he)).induction_on w
    (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  have h4 : ‖v.toLp‖ = ‖v‖ := (toLpIsometry SpinorPair he).norm_map v
  change ⟪Z v.toLp, v.toLp⟫ ≤ ⟪Z' v.toLp, v.toLp⟫ + M * ⟪φ.toLp, v.toLp⟫ ^ 2 + ε * ‖v.toLp‖ ^ 2
  rw [key hZ, key hZ', FrameFields.inner_toLp, h4]
  linarith [h v]

omit hu hu0 [T2Space Y] [ConnectedSpace Y] in
/-- Perturbations whose derivatives vanish do not change the extended Hessian. -/
theorem sliceOperator_add_eq {p : Field Y → Field Y} (hq : IsSmoothMap q) (hp : IsSmoothMap p)
    (hqp : IsSmoothMap (q + p)) {c : BlownUp Y} (hc : IsConfiguration e c)
    (h1 : ∀ h, IsSmoothField h → fieldDerivative p ![h] c.blowDown = 0)
    (hx : IsSmoothField c.blowDown) : sliceOperator hn hqp hx = sliceOperator hn hq hx := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  rw [sliceOperator_add hn hq hp hqp hc (k := 0) (m := 0) (fun h hh => by
    rw [h1 h hh]; simp; rfl) hx]
  simp

include hq in
omit [ConnectedSpace Y] in
/-- The spinor of a critical point on the boundary is an eigenvector of the extended Hessian at the
pair below. -/
theorem sliceOperator_spinor {c : BlownUp Y} (hc : IsCriticalPoint he u q c) (hr : c.radius = 0)
    {φ : FrameFields he SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor))
    (hx : IsSmoothField c.blowDown) :
    sliceOperator hn hq.isSmoothMap hx φ = rate he u q c • φ := by
  obtain ⟨a, r, ψ⟩ := c
  obtain rfl : r = 0 := hr
  refine FrameFields.ext' ?_
  have h1 : BlownUp.blowDown (⟨a, 0, ψ⟩ : BlownUp Y) = (a, 0) := Prod.ext rfl (zero_smul ℝ ψ)
  have h2 : pairHessian he u q (a, 0) (0, 0, ψ) = rate he u q ⟨a, 0, ψ⟩ • (0, 0, ψ) := by
    have h3 := fieldDerivative_reducible_spinor hu hu0 hq hc.1.1.1 hc.1.1.2
    rw [hc.reducibleDirac_eq] at h3
    rw [pairHessian, h3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext y
      simp [orbitAdjoint, SeibergWitten.spinorSMul, FrameHodge.frameDeriv_constant]
    · funext y
      ext k
      have h4 : frameDeriv e k (0 : Y → ℝ) y = 0 := FrameHodge.frameDeriv_constant 0 k y
      simp [orbitDirection, h4]
    · funext y
      simp [orbitDirection, SeibergWitten.spinorSMul]
  rw [coe_sliceOperator, hφ, LinearEquiv.symm_apply_apply, h1, h2, map_smul, FrameFields.coe_smul,
    hφ]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- The extended Hessians near hills where the value of the profile is not positive. -/
theorem Push.inner_sliceOperator_le {C K : ℝ} (hk : IsHillProfile k C K) (P : D.Push p σ k) {n : ℕ}
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {c : BlownUp D.Slice} (hc : IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) c) {s : ℝ}
    (hs : s = c.radius ^ 2 / P.radius n ^ 2) (hks : k s ≤ 0)
    {φ : FrameFields D.isLocalFrameOn SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor))
    (hx : IsSmoothField c.blowDown) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ⟪sliceOperator hn (P.isTame n).isSmoothMap hx v, v⟫ ≤
      ⟪sliceOperator hn D.isTame.isSmoothMap hx v, v⟫ + 2 * s * deriv k s * ⟪φ, v⟫ ^ 2 := by
  have hδ := P.isPush.pos n
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hf := P.family.isTame (P.small n)
  have hq := isTame_add hu hu0 D.isTame hf
  have h1 := inner_sliceOperator_add_le (hn := hn) D.isTame.isSmoothMap hf.isSmoothMap
    hq.isSmoothMap hc.1 (k := 0) (m := 0) (fun h hh => by
      rw [P.fieldDerivative_family hc hh]; simp; rfl) le_rfl hφ hx v
  set κ : ℝ → ℝ := fun x => k (x / P.radius n ^ 2) with hκ
  have hκ' : ContDiff ℝ ∞ κ := hk.contDiff.comp (contDiff_id.div_const _)
  have hp := isTame_radialTerm (he := D.isLocalFrameOn) hu hu0 hκ' fun x hx =>
    hk.eq_zero _ ((one_le_div (pow_pos hδ 2)).2 hx)
  have h3 : ∫ y, ‖c.blowDown.2 y‖ ^ 2 ∂frameVolume D.frame = c.radius ^ 2 := by
    rw [← sqrt_integral_blowDown hc.1, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have h4 : deriv κ (c.radius ^ 2) * c.radius ^ 2 = s * deriv k s := by
    have h := (hk.contDiff.differentiable (by simp) s).hasDerivAt
    have h5 : deriv κ (c.radius ^ 2) = deriv k s * (1 / P.radius n ^ 2) :=
      (HasDerivAt.comp (h₂ := k) (c.radius ^ 2) (hs ▸ h)
        ((hasDerivAt_id _).div_const _)).deriv.trans (by rw [hs])
    rw [h5, hs]
    ring
  have key {q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq' : IsSmoothMap q')
      (h : q' = D.perturbation + P.family.map (P.small n) + radialTerm D.frame κ) :
      ⟪sliceOperator hn hq' hx v, v⟫ ≤ ⟪sliceOperator hn hq.isSmoothMap hx v, v⟫ +
        2 * deriv κ (c.radius ^ 2) * c.radius ^ 2 * ⟪φ, v⟫ ^ 2 := by
    subst h
    refine inner_sliceOperator_add_le (hn := hn) hq.isSmoothMap hp.isSmoothMap hq' hc.1 (k := k s)
      (fun h hh => ?_) hks hφ hx v
    rw [fieldDerivative_radialTerm_one D.isLocalFrameOn hκ' hx hh, radialDerivative, h3, hs,
      mul_left_comm, mul_assoc]
  have h5 := key (P.isTame n).isSmoothMap (P.hill_add_eq n)
  rw [mul_assoc 2, h4, ← mul_assoc] at h5
  linarith


/-- The extended Hessians near lifts of a stable class, as quadratic forms. -/
theorem Push.exists_inner_sliceOperator_le (hk : D.IsHillFor 0 k) (P : D.Push p σ k)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {c : ℕ → BlownUp D.Slice} {c₀ : BlownUp D.Slice} (h₀ : IsConfiguration D.frame c₀)
    (hΛ : 0 < rate D.isLocalFrameOn D.field D.perturbation c₀) (hc : TendsToPair D.frame c c₀)
    (hev : ∀ᶠ n in atTop, IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) (c n) ∧
      (c n).radius ^ 2 / P.radius n ^ 2 ∈ Ioo (1 / 4) (1 / 2))
    {φ₀ : FrameFields D.isLocalFrameOn SpinorPair}
    (hφ₀ : ⇑φ₀ = extendedSection (0, 0, c₀.spinor)) :
    ∃ M ≥ 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ (hx : IsSmoothField (c n).blowDown)
      (hx₀ : IsSmoothField c₀.blowDown) (v : FrameFields D.isLocalFrameOn SpinorPair),
        ⟪sliceOperator hn (P.isTame n).isSmoothMap hx v, v⟫ ≤
          ⟪sliceOperator hn D.isTame.isSmoothMap hx₀ v, v⟫ + M * ⟪φ₀, v⟫ ^ 2 + ε * ‖v‖ ^ 2 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  set s : ℕ → ℝ := fun n => (c n).radius ^ 2 / P.radius n ^ 2 with hs
  have hcc : ∀ᶠ n in atTop, IsConfiguration D.frame (c n) := hev.mono fun n hn => hn.1.1
  -- the value of the hill
  have h1 : ∀ᶠ n in atTop, k (s n) ≤ 0 := by
    filter_upwards [hev, (hc.tendsto_rate hu hu0 D.isTame hcc h₀).eventually_const_lt hΛ]
      with n hn h0
    have h1 : rate D.isLocalFrameOn D.field (P.hill n) (c n) * (c n).radius = 0 :=
      congrArg (fun v => v.2.1) hn.1.2
    have hr : (c n).radius ≠ 0 := fun h => by
      have h2 := hn.2.1
      rw [h] at h2
      norm_num at h2
    have h2 := (blownGradient_add_radialTerm hu hu0 D.isTame
      (hk'.contDiff.comp (contDiff_id.div_const (P.radius n ^ 2))) hn.1.1).1
    rw [P.isPush.eq_add] at h1
    have h3 := h2.symm.trans ((mul_eq_zero.1 h1).resolve_right hr)
    exact (neg_eq_of_add_eq_zero_right h3).ge.trans (neg_nonpos.2 h0.le)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_const.mul continuous_id).mul (hk'.contDiff.continuous_deriv (by simp)) :
      Continuous fun x : ℝ => 2 * x * deriv k x).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun ε hε => ?_⟩
  -- the spinors
  have hf (n : ℕ) : ∃ φ : FrameFields D.isLocalFrameOn SpinorPair,
      IsConfiguration D.frame (c n) → ⇑φ = extendedSection (0, 0, (c n).spinor) := by
    by_cases h : IsConfiguration D.frame (c n)
    · exact ⟨.mk _ _ (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, h.1.2⟩),
        fun _ => rfl⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose φ hφ using hf
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1
    (hc.tendsto_spinor hcc h₀ (hcc.mono fun n hn => hφ n hn) hφ₀)
  have h3 := (((h2.const_mul (2 * ‖φ₀‖)).add (h2.pow 2)).const_mul M).eventually_lt_const
    (show M * (2 * ‖φ₀‖ * 0 + 0 ^ 2) < ε / 2 by simpa using hε)
  filter_upwards [hev, h1, h3, hc.eventually_inner_sliceOperator_le hu hu0 D.isTame (hn := hn)
    hcc h₀ (half_pos hε)] with n hn' hks hη hle hx hx₀ v
  refine (P.inner_sliceOperator_le hk' hn'.1 rfl hks (hφ n hn'.1.1) hx v).trans ?_
  have h4 : 2 * s n * deriv k (s n) ≤ M :=
    (le_abs_self _).trans (hM _ ⟨by linarith [hn'.2.1], by linarith [hn'.2.2]⟩)
  have h5 : ⟪φ n, v⟫ ^ 2 ≤ ⟪φ₀, v⟫ ^ 2 +
      (2 * ‖φ₀‖ * ‖φ n - φ₀‖ + ‖φ n - φ₀‖ ^ 2) * ‖v‖ ^ 2 := by
    have h6 : ⟪φ n, v⟫ = ⟪φ₀, v⟫ + ⟪φ n - φ₀, v⟫ := by
      rw [inner_sub_left]
      ring
    have h7 := abs_real_inner_le_norm φ₀ v
    have h8 := abs_real_inner_le_norm (φ n - φ₀) v
    have h9 : ⟪φ₀, v⟫ * ⟪φ n - φ₀, v⟫ ≤ ‖φ₀‖ * ‖v‖ * (‖φ n - φ₀‖ * ‖v‖) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul h7 h8 (abs_nonneg _) (by positivity)))
    have h10 : ⟪φ n - φ₀, v⟫ ^ 2 ≤ (‖φ n - φ₀‖ * ‖v‖) ^ 2 :=
      sq_le_sq' (abs_le.1 h8).1 (abs_le.1 h8).2
    rw [h6, add_sq]
    linarith
  have h6 := hle hx hx₀ v
  rw [← Completion.coe_sub, Completion.norm_coe] at hη
  have h7 := mul_le_mul h4 h5 (sq_nonneg _) hM0
  have h8 := mul_le_mul_of_nonneg_right hη.le (sq_nonneg ‖v‖)
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum

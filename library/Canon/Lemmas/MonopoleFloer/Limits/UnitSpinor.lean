/-
The unit spinor of a line on the blow-up in the second order.
-/
import Canon.Lemmas.MonopoleFloer.Limits.NearReducible
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.MonopoleFloer.Limits.SpinorEquation
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The unit spinor in the second order

The vector field on the blow-up moves the unit spinor `φ` by a term that is linear in `φ`, with
coefficients that depend on the triple below.  Its part over the free operator is bounded by `φ` in
the second order of the scale, while the triple below is near a compact set.  Off the boundary this
is the mean value theorem for the gradient of pairs, divided by the radius.

## Main results

* `MonopoleFloer.exists_norm_spinorField_le`: **the bound** in the second order.
* `MonopoleFloer.exists_abs_rate_sub_le`: the rates of two members of a family of perturbations.
* `MonopoleFloer.exists_norm_spinorVelocity_le`: the velocity of the unit spinor of a line.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Near a compact set a smooth map changes by at most a multiple of the image under `S` when this
is taken away. -/
theorem exists_norm_sub_projection_le {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E × H → V} (hF : ContDiff ℝ 1 F) {K : Set H} (hK : IsCompact K) (S : H →L[ℝ] H) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ ε x, ‖ε‖ < ρ → (∃ y ∈ K, ‖x - y‖ < ρ) →
      ‖F (ε, x) - F (ε, x - S x)‖ ≤ C * ‖S x‖ := by
  have hS0 : 0 < 1 + ‖S‖ := by positivity
  let D (z : E × H) : H →L[ℝ] V := fderiv ℝ F z ∘L .inr ℝ E H
  have hD : Continuous D := (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hSc : IsCompact ((fun p : ℝ × H => p.2 - p.1 • S p.2) '' Icc (0 : ℝ) 1 ×ˢ K) :=
    (isCompact_Icc.prod hK).image (by fun_prop)
  have hc := (isCompact_singleton (x := (0 : E))).prod hSc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨δ, hδ, hδC⟩ := hc.exists_thickening_subset_open
    (isOpen_lt hD.norm (continuous_const (y := |C| + 1))) fun z hz =>
      (hC z hz).trans_lt ((le_abs_self C).trans_lt (lt_add_one _))
  refine ⟨|C| + 1, by positivity, δ / (1 + ‖S‖), by positivity, fun ε x hε ⟨y, hy, hxy⟩ => ?_⟩
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖D (ε, x - s • S x)‖ ≤ |C| + 1 := by
    refine (show _ < _ from hδC (Metric.mem_thickening_iff.2 ⟨(0, y - s • S y),
      ⟨mem_singleton _, ⟨(s, y), ⟨hs, hy⟩, rfl⟩⟩, ?_⟩)).le
    have h2 : x - s • S x - (y - s • S y) = x - y - s • S (x - y) := by
      rw [map_sub, smul_sub]
      abel
    rw [dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_mk, h2]
    refine max_lt (hε.trans_le (div_le_self hδ.le (le_add_of_nonneg_right (norm_nonneg S)))) ?_
    rw [lt_div_iff₀' hS0] at hxy
    refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hxy)
    rw [norm_smul, Real.norm_of_nonneg hs.1, add_mul, one_mul]
    exact add_le_add_right ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (S.le_opNorm _)) _
  have h3 (s : ℝ) : HasDerivAt (fun s : ℝ => F (ε, x - s • S x)) (D (ε, x - s • S x) (-S x)) s := by
    have h4 := (hF.differentiable (by simp) (ε, x - s • S x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s ε).prodMk (((hasDerivAt_id s).smul_const (S x)).const_sub x))
    refine h4.congr_deriv ?_
    simp [D]
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (h3 s).hasDerivWithinAt)
    (C := (|C| + 1) * ‖S x‖) fun s hs => ?_
  · rw [norm_sub_rev]
    simpa using h4
  · refine ((D _).le_opNorm _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_right (h1 s (Ico_subset_Icc_self hs)) (norm_nonneg _)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

/-- What the vector field of the unit spinor adds to the free operator, at a point off the
boundary. -/
theorem radius_smul_spinorField [MeasurableSpace Y] [BorelSpace Y] {p : Field Y → Field Y}
    {w w' φ g z : FrameFields e.isFrame SpinorPair} {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hr : c.radius ≠ 0)
    (hw : (extendedSection.symm ⇑w).2 = c.blowDown) (hφ : ⇑φ = extendedSection (0, 0, c.spinor))
    (hg : ⇑g = extendedSection (0, 0, fun y => spinorGradient e.isFrame u p c y +
      (extendedSection.symm ⇑w).1 y • spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y)))
    (hw' : ⇑w' = extendedSection (pairField e.isFrame u p (extendedSection.symm ⇑w)))
    (hz : ⇑z = extendedSection (0, 0, (extendedSection.symm ⇑(w' + freeOperator hn w)).2.2)) :
    z = c.radius • (g + freeOperator hn φ) := by
  have hφs : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.2⟩
  have h1 := fieldDerivative_gradient_zero (he := e.isFrame) (u := u) hφs
  have h2 : extendedSection.symm ⇑(w' + freeOperator hn w) =
      (fun _ => ∫ z, (extendedSection.symm ⇑w).1 z ∂frameVolume e.toFun,
        gradient e.isFrame u (fun _ => 0) 0 +
          quadraticTerm e.isFrame u (extendedSection.symm ⇑w) + p (extendedSection.symm ⇑w).2) := by
    rw [FrameFields.coe_add, hw', extendedSection_pairField, LinearEquiv.symm_apply_apply]
  refine FrameFields.ext' ?_
  rw [hz, h2, FrameFields.coe_smul, FrameFields.coe_add, hg, coe_freeOperator hn hφ, ← map_neg,
    ← map_add, ← map_smul]
  have h3 (y : Y) : spinorSMul (direction e.isFrame u y) Complex.I 0 = 0 := zero_mul _
  have h4 (k : Fin 3) (y : Y) : frameDeriv e.toFun k (0 : Y → ℝ) y = 0 :=
    frameDeriv_fun_const e.toFun k (0 : ℝ) y
  refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y =>
    funext fun k => ?_) (funext fun y => ?_)))
  · have h5 (k : Fin 3) : frameDeriv e.toFun k (fun _ : Y => (0 : ℝ)) y = 0 := h4 k y
    simp [pairHessian, orbitAdjoint, h3, h5]
  · simp [pairHessian, h1, gradient, orbitDirection, SeibergWitten.im_quadratic_eq_cliffordCLM,
      quadraticPart, h4]
  · have h5 : (quadraticTerm e.isFrame u (extendedSection.symm ⇑w)).2 y = -(c.radius •
        ((w y).fst * spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y))) := by
      refine (congrArg WithLp.snd (extendedSection_quadraticTerm (he := e.isFrame) (u := u)
        (extendedSection.symm ⇑w) y)).trans ?_
      simp [hw, BlownUp.blowDown, SeibergWitten.spinorSMul_smul]
    have h6 := diracOperator_add_sub e.isFrame u (extendedSection.symm ⇑w) 0 c.spinor y
    have h7 := diracOperator_smul (he := e.isFrame) (u := u) (0 : Y → Fin 3 → ℝ) 0 hc.2 y
    rw [hw] at h6
    simp only [BlownUp.blowDown, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, zero_smul, add_zero,
      LinearEquiv.apply_symm_apply, map_zero, sub_zero] at h6 h7
    simp [pairHessian, h1, gradient, orbitDirection, quadraticPart, h5, hw, h7, h3,
      spinorGradient, blownPerturbation, hr, BlownUp.blowDown]
    rw [← smul_neg, ← h6]
    module

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (Q : TameFamily e.isFrame u E)
include hu hu0 hq

/-- **The vector field of the unit spinor** is bounded in the second order by the spinor, while the
triple below is near a compact set. -/
theorem exists_norm_spinorField_le {K : Set (Completion (FrameFields e.isFrame SpinorPair))}
    (hK : IsCompact K) : ∃ C ≥ 0, ∃ ρ > 0, ∀ (ε : E) (w φ g : FrameFields e.isFrame SpinorPair)
      (c : BlownUp Y), ‖ε‖ < ρ → (∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) → IsConfiguration e.toFun c →
      (extendedSection.symm ⇑w).2 = c.blowDown → ⇑φ = extendedSection (0, 0, c.spinor) →
      ⇑g = extendedSection (0, 0, fun y => spinorGradient e.isFrame u (q + Q.map ε) c y +
        (extendedSection.symm ⇑w).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y)) →
      ‖hT.embed 2 (g + freeOperator hn φ)‖ ≤ C * ‖hT.embed 2 φ‖ := by
  obtain ⟨N, hN⟩ := exists_isPairFlow hu hu0 hq Q (hT := hT)
  obtain ⟨S, hS⟩ := exists_spinorProjection hu0 hT
  obtain ⟨C, hC, ρ, hρ, h⟩ := exists_norm_sub_projection_le ((hN.contDiff 0).of_le (by simp)) hK S
  -- the bound off the boundary
  have key (ε : E) (w φ g : FrameFields e.isFrame SpinorPair) (c : BlownUp Y) (hε : ‖ε‖ < ρ)
      (hw : ∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) (hc : IsSmoothField (c.form, c.spinor))
      (hr : 0 < c.radius) (hwc : (extendedSection.symm ⇑w).2 = c.blowDown)
      (hφ : ⇑φ = extendedSection (0, 0, c.spinor))
      (hg : ⇑g = extendedSection (0, 0, fun y => spinorGradient e.isFrame u (q + Q.map ε) c y +
        (extendedSection.symm ⇑w).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y))) :
      ‖hT.embed 2 (g + freeOperator hn φ)‖ ≤ ‖S‖ * C * ‖hT.embed 2 φ‖ := by
    have h1 := h ε (hT.embed 2 w) hε hw
    beta_reduce at h1
    have hw2 : (extendedSection.symm ⇑w).2.2 = c.radius • c.spinor := congrArg Prod.snd hwc
    have h2 : S (hT.embed 2 w) = c.radius • hT.embed 2 φ := by
      rw [hS w (c.radius • φ), map_smul]
      rw [FrameFields.coe_smul, hφ, hw2, ← map_smul]
      exact congrArg extendedSection (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl))
    have hs (v : FrameFields e.isFrame SpinorPair) : IsSmoothExtended
        ((0, 0, (extendedSection.symm ⇑v).2.2) : Extended Y) :=
      ⟨contMDiff_const, contMDiff_const, (isSmoothExtended_symm v.contMDiff).2.2⟩
    obtain ⟨w', hw', hNw⟩ := hN.exists_value ε w
    obtain ⟨w₀, hw₀, hNw₀⟩ := hN.exists_value ε (w - c.radius • φ)
    have h3 := hNw 0
    have h4 := hNw₀ 0
    rw [zero_add] at h3 h4
    rw [h2, ← map_smul, ← map_sub, h3, h4, ← map_sub] at h1
    have h5 : extendedSection.symm ⇑(w - c.radius • φ) =
        ((extendedSection.symm ⇑w).1, c.form, 0) := by
      rw [FrameFields.coe_sub, FrameFields.coe_smul, hφ, map_sub, map_smul,
        LinearEquiv.symm_apply_apply]
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp [hw2]))
      simp [hwc, BlownUp.blowDown]
    have h6 : (extendedSection.symm ⇑(w₀ + freeOperator hn (w - c.radius • φ))).2.2 = 0 := by
      rw [FrameFields.coe_add, hw₀, extendedSection_pairField, LinearEquiv.symm_apply_apply, h5]
      have h6 := apply_snd_eq_zero (isTame_add hu hu0 hq (Q.isTame ε)) hu0 hn hc.1
      refine funext fun y => ?_
      have h7 := diracOperator_smul (he := e.isFrame) (u := u) (0 : Y → Fin 3 → ℝ) 0 hc.2 y
      have h8 : spinorSMul (direction e.isFrame u y) Complex.I 0 = 0 := zero_mul _
      rw [zero_smul, zero_smul] at h7
      have h9 := congrFun h6 y
      simp only [Pi.add_apply, Prod.snd_add, Pi.zero_apply] at h9
      simpa [gradient, quadraticTerm, quadraticPart, h7, h8] using h9
    let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
      (contMDiff_extendedSection (hs (w' + freeOperator hn w)))
    have h7 := radius_smul_spinorField hc hr.ne' hwc hφ hg hw' (z := z) rfl
    have h8 := S.le_opNorm (hT.embed 2 (w' + freeOperator hn w -
      (w₀ + freeOperator hn (w - c.radius • φ))))
    rw [hS _ z (by
      rw [FrameFields.coe_sub, map_sub, Prod.snd_sub, Prod.snd_sub, h6, sub_zero]
      rfl), h7, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at h8
    rw [map_smul (hT.embed 2) c.radius φ, norm_smul, Real.norm_of_nonneg hr.le] at h1
    refine le_of_mul_le_mul_left (h8.trans ?_) hr
    linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg S)]
  refine ⟨‖S‖ * C, by positivity, ρ, hρ, fun ε w φ g c hε hw hc hwc hφ hg => ?_⟩
  rcases hc.2.1.lt_or_eq with hr | hr
  · exact key ε w φ g c hε hw hc.1 hr hwc hφ hg
  -- points on the boundary are limits of points off the boundary
  have hp := isTame_add hu hu0 hq (Q.isTame ε)
  have hξ := (isSmoothExtended_symm w.contMDiff).1
  have hG : FarTopology.InstantonClosed.IsSmoothFamily fun s : ℝ => extendedSection
      (0, 0, fun y => spinorGradient e.isFrame u (q + Q.map ε) ⟨c.form, s, c.spinor⟩ y +
        (extendedSection.symm ⇑w).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y)) := by
    refine isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, contMDiff_const, ?_⟩
    refine (contMDiff_spinorGradient_family hu hu0 hp (P := ℝ) (z := fun _ => (c.form, c.spinor))
      (isSmoothFamily_const hc.1) (r := fun s => s) contDiff_id).add ?_
    exact (hξ.smul (contMDiff_spinorSMul hn contMDiff_const hc.1.2)).comp contMDiff_snd
  let g' (s : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hG s)
  have hg' : g' 0 = g := FrameFields.ext' (by
    rw [hg, hr]
    rfl)
  have h1 : Continuous fun s => hT.embed 2 (g' s) :=
    (isJetScale_freeOperator hu hu0 hn hT).continuous_embed hG 2
  have h2 : Continuous fun s : ℝ => hT.embed 2 (w + s • φ) := by
    simp only [map_add, map_smul]
    fun_prop
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ y ∈ K, ‖hT.embed 2 (w + s • φ) - y‖ < ρ := by
    obtain ⟨y, hy, hwy⟩ := hw
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖hT.embed 2 (w + s • φ) - y‖ < ρ :=
      (h2.sub continuous_const).norm.continuousAt.eventually_lt_const (by simpa using hwy)
    filter_upwards [nhdsWithin_le_nhds h3] with s hs
    exact ⟨y, hy, hs⟩
  have h4 := ((h1.add continuous_const).norm.tendsto (f := fun s =>
    ‖hT.embed 2 (g' s) + hT.embed 2 (freeOperator hn φ)‖) 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hg', ← map_add] at h4
  refine le_of_tendsto h4 ?_
  filter_upwards [h3, self_mem_nhdsWithin] with s hs hs0
  rw [← map_add]
  have h5 : extendedSection.symm ⇑(w + s • φ) =
      ((extendedSection.symm ⇑w).1, c.form, s • c.spinor) := by
    rw [FrameFields.coe_add, FrameFields.coe_smul, hφ, map_add, map_smul,
      LinearEquiv.symm_apply_apply]
    refine Prod.ext (by simp) ?_
    rw [Prod.snd_add, hwc]
    exact Prod.ext (by simp [BlownUp.blowDown]) (by simp [BlownUp.blowDown, ← hr])
  exact key ε (w + s • φ) φ (g' s) ⟨c.form, s, c.spinor⟩ hε hs hc.1 hs0 (by rw [h5]; rfl) hφ
    (by rw [h5]; rfl)

/-- The rate changes by a bounded amount with the perturbation of the family, while the triple below
is near a compact set. -/
theorem exists_abs_rate_sub_le (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    {K : Set (Completion (FrameFields e.isFrame SpinorPair))} (hK : IsCompact K) :
    ∃ C, ∃ ρ > 0, ∀ (ε : E) (w : FrameFields e.isFrame SpinorPair) (c : BlownUp Y), ‖ε‖ < ρ →
      (∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) → IsConfiguration e.toFun c →
      (extendedSection.symm ⇑w).2 = c.blowDown →
      |rate e.isFrame u (q + Q.map ε) c - rate e.isFrame u q c| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_norm_spinorGradient_sub_le hu hu0 hq E (hT := hT) hK
    (a := 0) contMDiff_const (x := 0) (map_zero extendedSection).symm
  obtain ⟨ρ, hρ, h⟩ := h Q 1 one_pos
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  refine ⟨2 * (C * (ρ + B) + 1), ρ, hρ, fun ε w c hε hw hc hwc => ?_⟩
  let φ : FrameFields e.isFrame ℍ[ℝ] := .mk e.isFrame _ hc.1.2
  let D := reducibleOperator (he := e.isFrame) hu hu0 hq (a := 0) contMDiff_const
  have hφ : ‖φ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero, ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def, ← hc.2.2]
    exact integral_congr_ae (ae_of_all _ fun y => real_inner_self_eq_norm_sq (c.spinor y))
  have key (ε : E) (hε : ‖ε‖ < ρ) : ∃ η : FrameFields e.isFrame ℍ[ℝ],
      ⟪φ, D φ + η⟫ = rate e.isFrame u (q + Q.map ε) c ∧ ‖η‖ ≤ C * (ρ + B) + 1 := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorGradient e.isFrame u (q + Q.map ε) c y +
        (extendedSection.symm ⇑w).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y) :=
      (contMDiff_spinorGradient_of_isTame hu hu0 (isTame_add hu hu0 hq (Q.isTame ε)) hc.1).add
        ((isSmoothExtended_symm w.contMDiff).1.smul
          (contMDiff_spinorSMul hn contMDiff_const hc.1.2))
    let η : FrameFields e.isFrame ℍ[ℝ] := .mk e.isFrame _ h1 - D φ
    refine ⟨η, inner_add_eq_rate hu hu0 hq contMDiff_const _ rfl fun y => rfl,
      (h ε w hε hw c η hc hwc fun y => rfl).trans ?_⟩
    obtain ⟨y, hy, hwy⟩ := hw
    rw [map_zero, sub_zero]
    have h2 := norm_le_norm_add_norm_sub' (hT.embed 2 w) y
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith [hB y hy]) hC) _
  obtain ⟨η, hη, hη'⟩ := key ε hε
  obtain ⟨η₀, hη₀, hη₀'⟩ := key 0 (by rwa [norm_zero])
  rw [map_zero, add_zero] at hη₀
  rw [← hη, ← hη₀, ← inner_sub_right, add_sub_add_left_eq_sub]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hφ, one_mul, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hη' hη₀')

/-- **The velocity of the unit spinor** differs from the free operator by at most a multiple of the
spinor in the second order, while the line below is near a compact set and the rate is bounded. -/
theorem exists_norm_spinorVelocity_le {K : Set (Completion (FrameFields e.isFrame SpinorPair))}
    (hK : IsCompact K) (L : ℝ) : ∃ C, ∃ ρ > 0, ∀ (ε : E) (κ : ℝ → ℝ) (I : Set ℝ)
      (v w : ℝ → FrameFields e.isFrame SpinorPair), ‖ε‖ < ρ → ContDiff ℝ ∞ κ →
      IsLineOver u I (fun _ => q + Q.map ε + radialTerm e.toFun κ) v w →
      ∀ t ∈ I, ∀ φ' : FrameFields e.isFrame SpinorPair,
        (∀ y, HasDerivAt (fun s => (v s - w s) y) (φ' y) t) →
        (∃ y ∈ K, ‖hT.embed 2 (w t) - y‖ < ρ) →
        |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2)| ≤ L →
        ‖hT.embed 2 (φ' - freeOperator hn (v t - w t))‖ ≤ C * ‖hT.embed 2 (v t - w t)‖ := by
  obtain ⟨C, -, ρ, hρ, hC⟩ := exists_norm_spinorField_le hu hu0 hq Q (hT := hT) hK
  obtain ⟨C', ρ', hρ', hC'⟩ := exists_abs_rate_sub_le hu hu0 hq Q hT hK
  refine ⟨L + C' + C, min ρ ρ', lt_min hρ hρ', fun ε κ I v w hε hκ hv t ht φ' hd hy hL => ?_⟩
  have hp := isTame_add hu hu0 hq (Q.isTame ε)
  have h2 := hv.toIsSmoothLine.hasDerivAt_pairPoint hv.spinor_ne_zero ht
  let c (t : ℝ) : BlownUp Y := pairPoint e.toFun (extendedSection.symm ⇑(v t)).2
  have hc : IsConfiguration e.toFun (c t) := isConfiguration_pairPoint e.isFrame
    (isSmoothExtended_symm (v t).contMDiff).2 (hv.radius_nonneg t)
  have hφ (t : ℝ) : ⇑(v t - w t) = extendedSection (0, 0, (c t).spinor) := hv.coe_sub t
  have hw : (extendedSection.symm ⇑(w t)).1 = (extendedSection.symm ⇑(v t)).1 ∧
      (extendedSection.symm ⇑(w t)).2 = (c t).blowDown := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  let G (y : Y) : ℍ[ℝ] := spinorGradient e.isFrame u (q + Q.map ε) (c t) y +
    (extendedSection.symm ⇑(w t)).1 y •
      spinorSMul (direction e.isFrame u y) Complex.I ((c t).spinor y)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G :=
    (contMDiff_spinorGradient_of_isTame hu hu0 hp hc.1).add
      ((isSmoothExtended_symm (w t).contMDiff).1.smul
        (contMDiff_spinorSMul hn contMDiff_const hc.1.2))
  let g : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, 0, G))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hG⟩)
  set R := rate e.isFrame u (q + Q.map ε) (c t)
  have h3 : φ' = R • (v t - w t) - g := by
    refine FrameFields.ext' (funext fun y => (hd y).unique ?_)
    have h4 : ⇑(R • (v t - w t) - g) = extendedSection (0, 0, R • (c t).spinor - G) := by
      rw [FrameFields.coe_sub, FrameFields.coe_smul, hφ, ← map_smul]
      refine (map_sub extendedSection _ _).symm.trans (congrArg extendedSection ?_)
      simp
    simp only [h4, hφ]
    refine hasDerivAt_extendedSection_iff.2 ⟨hasDerivAt_const t _, hasDerivAt_const t _, ?_⟩
    refine (h2.2 y).2.congr_deriv ?_
    rw [(blownGradient_add_radialTerm hu hu0 hp hκ hc).2]
    simp [blownGradient, gaugeDirection, G, hw.1, R, c]
    abel
  have h4 := hC ε (w t) (v t - w t) g (c t) (hε.trans_le (min_le_left _ _))
    (hy.imp fun y hy => ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩) hc hw.2 (hφ t) rfl
  have h5 := hC' ε (w t) (c t) (hε.trans_le (min_le_right _ _))
    (hy.imp fun y hy => ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩) hc hw.2
  have h6 : |R| ≤ L + C' := by
    have h7 := abs_sub_abs_le_abs_sub R (rate e.isFrame u q (c t))
    linarith
  rw [h3, sub_sub, map_sub, map_smul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ h4)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)

end MonopoleFloer

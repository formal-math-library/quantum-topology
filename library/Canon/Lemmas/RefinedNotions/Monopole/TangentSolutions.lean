/-
The linearised equations at the critical points of the blow-up in every order.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Signs.GaugeAction
import Canon.Lemmas.RefinedNotions.Monopole.SmoothSolutions
import Canon.Lemmas.RefinedNotions.Monopole.TangentSpace

/-!
# Solutions of the linearised equations

At a critical point of the blow-up the derivative of the vector field is bounded from the Sobolev
norm of order `k + 1` to the one of order `k`.  A complex number which is not an eigenvalue modulo
gauge has an inverse which gains one order.  Complex variations are pairs of variations.

## Main results

* `RefinedNotions.Monopole.exists_tangentNorm_hessian_le`: the bound.
* `RefinedNotions.Monopole.exists_hessian_eq`: the solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Filter Set Manifold MeasureTheory Module MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (isScaleBounded_add isScaleBounded_smul)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace RefinedNotions.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y →
    MonopoleFloer.Field Y} {c : BlownUp Y}

section Frame

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **The gauge fixing of an infinitesimal gauge transformation** vanishes only for the zero
function. -/
theorem eq_zero_of_gaugeFixing (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu0 : ∀ x, u x ≠ 0) (hc : IsConfiguration e c) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : gaugeFixing he u c (orbitDirection he u (c.form, c.spinor) f) = 0) : f = 0 := by
  have hρ : Continuous fun y => ‖c.spinor y‖ ^ 2 := hc.1.2.continuous.norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_range hρ).bddAbove
  obtain ⟨K, hK, hle⟩ := exists_integral_sq_le_energy_add_sq he C
  have h1 := hle _ hρ (fun y => ⟨sq_nonneg _, hC (mem_range_self y)⟩) hc.2.2 f hf
  have h2 := integral_mul_gaugeFixing hn hc.1 (isSmoothField_orbitDirection hf hn hc.1) hf
  have h3 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y),
      (orbitDirection he u (c.form, c.spinor) f).2 y⟫ = ‖c.spinor y‖ ^ 2 * f y := by
    simp only [orbitDirection, real_inner_smul_right, real_inner_self_eq_norm_sq,
      SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I, mul_comm]
  simp only [h, h3, Pi.zero_apply, mul_zero, integral_zero] at h2
  have hx : IsSmoothField (c.form, c.radius ^ 2 • c.spinor) :=
    ⟨hc.1.1, (c.radius ^ 2 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have h4 : ∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e ≤ fieldInner e
      (orbitDirection he u (c.form, c.radius ^ 2 • c.spinor) f)
        (orbitDirection he u (c.form, c.spinor) f) := by
    refine integral_mono (integrable_frameVolume he (continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous.pow 2))
        (integrable_frameVolume he (continuous_fieldInner (isSmoothField_orbitDirection hf hn hx)
          (isSmoothField_orbitDirection hf hn hc.1))) fun y => ?_
    have h5 (n : Fin 3 → ℝ) (a r : ℝ) (v : ℍ[ℝ]) : 0 ≤ ⟪a • spinorSMul n Complex.I (r ^ 2 • v),
        a • spinorSMul n Complex.I v⟫ := by
      rw [show spinorSMul n Complex.I (r ^ 2 • v) = r ^ 2 • spinorSMul n Complex.I v from
        smul_mul_assoc _ _ _, smul_comm, real_inner_smul_left]
      exact mul_nonneg (sq_nonneg _) real_inner_self_nonneg
    refine le_add_of_nonneg_of_le (h5 _ _ _ _) (le_of_eq ?_)
    simp only [orbitDirection, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∫ y, f y ^ 2 ∂frameVolume e = 0 :=
    le_antisymm (h1.trans (mul_nonpos_of_nonneg_of_nonpos hK.le (by nlinarith)))
      (integral_nonneg fun y => sq_nonneg _)
  have := isOpenPosMeasure_frameVolume he
  have h6 := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y))
    (integrable_frameVolume he (hf.continuous.pow 2))).1 h5
  exact funext fun y => pow_eq_zero_iff two_ne_zero |>.1
    (congrFun (((hf.continuous.pow 2).ae_eq_iff_eq _ continuous_const).1 h6) y)

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- At a critical point the extended operator consists of the gauge fixing, the derivative of the
vector field and the gauge action. -/
theorem extendedHessian_eq (hc : IsCriticalPoint he u q c) (w : Extended Y) :
    extendedHessian he u q c w = (gaugeFixing he u c w.2, heldPair c
      (hessian he u q c (toTangent e c w.2) + gaugeDirection (e := e) he u c w.1)) :=
  Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [extendedHessian, hc.2, heldPair]))

end Frame

section Sections

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : IsTame e.isFrame u q) {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))

include hu hu0 hq

/-- On sections the operator of a point of the blow-up is a term which is bounded in every order
minus the free operator. -/
theorem exists_term_eq (hc : IsConfiguration e.toFun c) : ∃ Q ∈ adjointableTerms hT,
    ∀ v : FrameFields e.isFrame SpinorPair, extendedSection (extendedHessian e.isFrame u q c
      (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  obtain ⟨h1, K, h2, hK⟩ := blownTerm_mem_tendingTerms (ι := Unit) (l := ⊥) (z := ()) hu hu0
    (fun _ => hc) (fun _ => tendsto_bot) tendsto_bot hq hM
  have key {K : Unit → End ℝ (FrameFields e.isFrame SpinorPair)} (h : HasTendingLifts hT ⊥ () K)
      (n : ℕ) (hn : 2 ≤ n) : hT.IsScaleBounded n n (K ()) := by
    obtain ⟨L, -, hL⟩ := h n hn
    exact ⟨‖L ()‖, fun v => by
      rw [← hT.norm_embed, ← hT.norm_embed, ← hL]
      exact (L ()).le_opNorm _⟩
  refine ⟨_, ⟨K (), fun n => ⟨isScaleBounded_of_adjoint (key h1) (key h2) (hK ()) n,
    isScaleBounded_of_adjoint (key h2) (key h1) (fun v w => by
      rw [real_inner_comm, ← hK, real_inner_comm]) n⟩, hK ()⟩, fun v => ?_⟩
  rw [extendedSection_extendedHessian_eq hn hc hu hu0 h hq hM
    (extendedSection.apply_symm_apply _), blownOperator_eq _ _ _ _ hT.isSymmetric]
  rfl

omit hq [ConnectedSpace Y] in
/-- The norms of the variation held by a section. -/
theorem exists_tangentNorm_toTangent_le (hc : IsConfiguration e.toFun c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : FrameFields e.isFrame SpinorPair,
      tangentNorm e.toFun k (toTangent e.toFun c (extendedSection.symm ⇑V).2) ≤
        C * ‖hT.embed k V‖ := by
  obtain ⟨A, hA0, hA⟩ := exists_tangentNorm_le e.isFrame hc k
  obtain ⟨B, hB⟩ := exists_fieldNorm_symm_le e.isFrame k
  obtain ⟨C, hC⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_jetNorm_le k
  refine ⟨A * |B| * |C|, by positivity, fun V => ?_⟩
  have hx := (isSmoothExtended_symm V.contMDiff).2
  refine (hA _ (isTangent_toTangent e.isFrame hc hx)).trans ?_
  rw [heldPair_toTangent, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((hB _ V.contMDiff).trans (mul_le_mul_of_nonneg_right
    (le_abs_self B) (FarTopology.InstantonClosed.jetNorm_nonneg _ _))).trans
      (mul_le_mul_of_nonneg_left ((hC V).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (norm_nonneg _))) (abs_nonneg B))) hA0

omit hq [ConnectedSpace Y] in
/-- The norms of the section of a variation. -/
theorem exists_norm_embed_le (hc : IsConfiguration e.toFun c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Tangent Y) (hv : IsTangent e.toFun c v),
      ‖hT.embed k (pairSection e.isFrame (isSmoothField_heldPair hc hv))‖ ≤
        C * tangentNorm e.toFun k v := by
  obtain ⟨A, hA0, hA⟩ :=
    exists_norm_embed_pairSection_le (isJetScale_freeOperator hu hu0 hn hT) k
  obtain ⟨B, hB0, hB⟩ := exists_fieldNorm_heldPair_le e.isFrame hc k
  refine ⟨A * B, mul_nonneg hA0 hB0, fun v hv => (hA _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB v hv) hA0

include hn

omit hT [ConnectedSpace Y] in
/-- The equations behind the operator of a critical point on sections. -/
private theorem eq_of_apply_eq (hc : IsCriticalPoint e.isFrame u q c)
    {Q : End ℝ (FrameFields e.isFrame SpinorPair)} (hQ : ∀ v : FrameFields e.isFrame SpinorPair,
      extendedSection (extendedHessian e.isFrame u q c (extendedSection.symm ⇑v)) =
        ⇑(Q v - freeOperator hn v)) {m τ : ℝ} {V W V' : FrameFields e.isFrame SpinorPair}
    {v' : Tangent Y} (hv' : IsTangent e.toFun c v') (hV' : ⇑V' = extendedSection (0, heldPair c v'))
    (h : (Q - m • fieldMul e (contMDiff_const (c := pairValue))) V - freeOperator hn V +
      (τ • fieldMul e (contMDiff_const (c := pairValue))) W = V') :
    gaugeFixing e.isFrame u c (extendedSection.symm ⇑V).2 = 0 ∧
      hessian e.isFrame u q c (toTangent e.toFun c (extendedSection.symm ⇑V).2) +
        gaugeDirection (e := e.toFun) e.isFrame u c (extendedSection.symm ⇑V).1 -
          m • toTangent e.toFun c (extendedSection.symm ⇑V).2 +
            τ • toTangent e.toFun c (extendedSection.symm ⇑W).2 = v' := by
  have hV := isSmoothExtended_symm V.contMDiff
  have hW := isSmoothExtended_symm W.contMDiff
  have h1 := fieldMul_pairValue (extendedSection.apply_symm_apply ⇑V).symm
  have h2 := fieldMul_pairValue (extendedSection.apply_symm_apply ⇑W).symm
  have h3 := hQ V
  set w := extendedSection.symm ⇑V
  set w' := extendedSection.symm ⇑W
  have h4 : extendedHessian e.isFrame u q c w - m • (0, w.2) + τ • (0, w'.2) =
      (0, heldPair c v') := by
    refine extendedSection.injective ?_
    rw [← hV', ← h, map_add, map_sub, map_smul, map_smul, h3, ← h1, ← h2]
    simp only [FrameFields.coe_add, FrameFields.coe_sub, LinearMap.sub_apply, LinearMap.smul_apply,
      FrameFields.coe_smul]
    abel
  have hv := isTangent_toTangent e.isFrame hc.1 hV.2
  have hw := isTangent_toTangent e.isFrame hc.1 hW.2
  rw [extendedHessian_eq hc] at h4
  have h5 := congrArg Prod.fst h4
  have h6 : heldPair c (hessian e.isFrame u q c (toTangent e.toFun c w.2) +
      gaugeDirection (e := e.toFun) e.isFrame u c w.1) - m • w.2 + τ • w'.2 = heldPair c v' :=
    congrArg Prod.snd h4
  refine ⟨by simpa using h5, ?_⟩
  nth_rw 2 [← heldPair_toTangent (e := e.toFun) (c := c) w.2] at h6
  rw [← heldPair_toTangent (e := e.toFun) (c := c) w'.2, ← map_smul, ← map_smul, ← map_sub,
    ← map_add] at h6
  have hG := isTangent_of_isOrbitTangent hc.1 hn ⟨w.1, hV.1, rfl⟩
  have h7 := (tangentSpace e.isFrame hc.1).add_mem ((tangentSpace e.isFrame hc.1).sub_mem
    ((tangentSpace e.isFrame hc.1).add_mem (hc.isTangent_hessian hu hu0 hq hv) hG)
      ((tangentSpace e.isFrame hc.1).smul_mem m hv)) ((tangentSpace e.isFrame hc.1).smul_mem τ hw)
  rw [← toTangent_heldPair e.isFrame hc.1 h7, h6, toTangent_heldPair e.isFrame hc.1 hv']

/-- Complex solutions on sections are unique, if there is no eigenvector modulo gauge. -/
private theorem eq_zero_of_apply_eq (hc : IsCriticalPoint e.isFrame u q c)
    {Q : End ℝ (FrameFields e.isFrame SpinorPair)} (hQ : ∀ v : FrameFields e.isFrame SpinorPair,
      extendedSection (extendedHessian e.isFrame u q c (extendedSection.symm ⇑v)) =
        ⇑(Q v - freeOperator hn v)) {m τ : ℝ}
    (hz : ∀ v w, IsTangent e.toFun c v → IsTangent e.toFun c w →
      IsOrbitTangent (e := e.toFun) e.isFrame u c
        (hessian e.isFrame u q c v - m • v + τ • w) →
      IsOrbitTangent (e := e.toFun) e.isFrame u c
        (hessian e.isFrame u q c w - m • w - τ • v) →
      IsOrbitTangent (e := e.toFun) e.isFrame u c v ∧ IsOrbitTangent (e := e.toFun) e.isFrame u c w)
    {V W V' W' : FrameFields e.isFrame SpinorPair} {g g' : Tangent Y}
    (hg : IsOrbitTangent (e := e.toFun) e.isFrame u c g)
    (hg' : IsOrbitTangent (e := e.toFun) e.isFrame u c g')
    (hV' : ⇑V' = extendedSection (0, heldPair c g)) (hW' : ⇑W' = extendedSection (0, heldPair c g'))
    (h : (Q - m • fieldMul e (contMDiff_const (c := pairValue))) V - freeOperator hn V +
      (τ • fieldMul e (contMDiff_const (c := pairValue))) W = V')
    (h' : (Q - m • fieldMul e (contMDiff_const (c := pairValue))) W - freeOperator hn W -
      (τ • fieldMul e (contMDiff_const (c := pairValue))) V = W') :
    (extendedSection.symm ⇑V).2 = 0 ∧ (extendedSection.symm ⇑W).2 = 0 := by
  have hV := isSmoothExtended_symm V.contMDiff
  have hW := isSmoothExtended_symm W.contMDiff
  obtain ⟨h1, h2⟩ := eq_of_apply_eq hu hu0 hq hc hQ (isTangent_of_isOrbitTangent hc.1 hn hg) hV' h
  obtain ⟨h3, h4⟩ := eq_of_apply_eq hu hu0 hq hc hQ (m := m) (τ := -τ) (V := W) (W := V)
    (isTangent_of_isOrbitTangent hc.1 hn hg') hW' (by
      rw [← h', neg_smul, LinearMap.neg_apply, ← sub_eq_add_neg])
  have key {x : MonopoleFloer.Field Y} (h1 : gaugeFixing e.isFrame u c x = 0)
      (h2 : IsOrbitTangent (e := e.toFun) e.isFrame u c (toTangent e.toFun c x)) : x = 0 := by
    obtain ⟨f, hf, h2⟩ := h2
    have h3 : x = orbitDirection e.isFrame u (c.form, c.spinor) f := by
      rw [← heldPair_toTangent (e := e.toFun) (c := c) x, h2]
      exact Prod.ext rfl (by simp [heldPair, gaugeDirection, orbitDirection])
    rw [h3] at h1
    rw [h3, eq_zero_of_gaugeFixing hn hu0 hc.1 hf h1, orbitDirection_zero]
  have h5 := (orbitSpace e.isFrame u c).sub_mem hg ⟨_, hV.1, rfl⟩
  have h6 := (orbitSpace e.isFrame u c).sub_mem hg' ⟨_, hW.1, rfl⟩
  rw [← h2, add_sub_right_comm, add_sub_right_comm, add_sub_cancel_right] at h5
  rw [← h4, add_sub_right_comm, add_sub_right_comm, add_sub_cancel_right, neg_smul,
    ← sub_eq_add_neg] at h6
  obtain ⟨h7, h8⟩ := hz _ _ (isTangent_toTangent e.isFrame hc.1 hV.2)
    (isTangent_toTangent e.isFrame hc.1 hW.2) h5 h6
  exact ⟨key h1 h7, key h3 h8⟩

/-- There is no kernel on sections, if there is no eigenvector modulo gauge. -/
private theorem eq_zero_of_apply_eq_zero (hc : IsCriticalPoint e.isFrame u q c)
    {Q : End ℝ (FrameFields e.isFrame SpinorPair)} (hQ : ∀ v : FrameFields e.isFrame SpinorPair,
      extendedSection (extendedHessian e.isFrame u q c (extendedSection.symm ⇑v)) =
        ⇑(Q v - freeOperator hn v)) {m τ : ℝ} {V W : FrameFields e.isFrame SpinorPair}
    (hV : (extendedSection.symm ⇑V).2 = 0) (hW : (extendedSection.symm ⇑W).2 = 0)
    (h : (Q - m • fieldMul e (contMDiff_const (c := pairValue))) V - freeOperator hn V +
      (τ • fieldMul e (contMDiff_const (c := pairValue))) W = 0) : V = 0 := by
  have h0 : toTangent e.toFun c 0 = 0 := by
    have h := toTangent_heldPair e.isFrame hc.1 (tangentSpace e.isFrame hc.1).zero_mem
    rwa [map_zero] at h
  have h1 : hessian e.isFrame u q c 0 = 0 := by simpa using hessian_smul (q := q) c 0 0
  obtain ⟨-, h2⟩ := eq_of_apply_eq hu hu0 hq hc hQ (V' := 0)
    (tangentSpace e.isFrame hc.1).zero_mem (by
      rw [map_zero]
      exact (map_zero extendedSection).symm) h
  rw [hV, hW, h0, h1, smul_zero, smul_zero, sub_zero, add_zero, zero_add] at h2
  have h3 := eq_zero_of_orbitDirection_eq_zero (he := e.isFrame) (x := (c.form, c.spinor)) hu0
    (spinor_ne_zero hc.1) (isSmoothExtended_symm V.contMDiff).1
      (Prod.ext (congrArg (fun v : Tangent Y => v.1) h2)
        (congrArg (fun v : Tangent Y => v.2.2) h2))
  have h4 : extendedSection.symm ⇑V = 0 := Prod.ext h3 hV
  exact FrameFields.ext' (extendedSection.symm.injective
    (h4.trans (map_zero extendedSection.symm).symm))

end Sections

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The derivative of the vector field is an operator of first order.** -/
theorem exists_tangentNorm_hessian_le (hc : IsCriticalPoint he u q c) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v, IsTangent e c v → tangentNorm e k (hessian he u q c v) ≤ C * tangentNorm e (k + 1) v := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨Q, ⟨Q', hQ, -⟩, hQv⟩ := exists_term_eq hu hu0 hq hT hc.1
  obtain ⟨A, hA0, hA⟩ := exists_tangentNorm_toTangent_le hu hu0 hT hc.1 k
  obtain ⟨B, hB0, hB⟩ := exists_norm_embed_le hu hu0 hT hc.1 (k + 1)
  obtain ⟨C, hC⟩ : hT.IsScaleBounded (k + 1) k (Q - freeOperator hn) := by
    have h := (hQ k).1.comp (hT.isScaleBounded_id k.le_succ)
    rw [LinearMap.comp_id] at h
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    exact isScaleBounded_add h (isScaleBounded_smul (hT.isScaleBounded_self k) _)
  refine ⟨A * |C| * B, by positivity, fun v hv => ?_⟩
  set V := pairSection e.isFrame (isSmoothField_heldPair hc.1 hv) with hV
  have h0 : extendedSection.symm ⇑V = (0, heldPair c v) := extendedSection.symm_apply_apply _
  have h1 : hessian e.isFrame u q c v =
      toTangent e.toFun c (extendedSection.symm ⇑((Q - freeOperator hn) V)).2 := by
    rw [LinearMap.sub_apply, ← hQv, LinearEquiv.symm_apply_apply, h0, extendedHessian_eq hc,
      toTangent_heldPair e.isFrame hc.1 hv, gaugeDirection_zero, add_zero,
      toTangent_heldPair e.isFrame hc.1 (hc.isTangent_hessian hu hu0 hq hv)]
  have h2 := hC V
  rw [← hT.norm_embed, ← hT.norm_embed] at h2
  refine ((congrArg _ h1).trans_le (hA _)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (hB v hv) (abs_nonneg C))) hA0

/-- **The inverse gains one order.**  Let `m + i τ` have no smooth eigenvector modulo gauge at a
critical point.  Then the linearised equations have solutions modulo gauge, and their norms of order
`k + 1` are bounded by those of order `k` of the right-hand sides modulo gauge. -/
theorem exists_hessian_eq (hc : IsCriticalPoint he u q c) {m τ : ℝ}
    (hz : ∀ v w, IsTangent e c v → IsTangent e c w →
      IsOrbitTangent he u c (hessian he u q c v - m • v + τ • w) →
      IsOrbitTangent he u c (hessian he u q c w - m • w - τ • v) →
      IsOrbitTangent he u c v ∧ IsOrbitTangent he u c w) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v' w', IsTangent e c v' → IsTangent e c w' → ∃ v w,
      IsTangent e c v ∧ IsTangent e c w ∧
      IsOrbitTangent he u c (hessian he u q c v - m • v + τ • w - v') ∧
      IsOrbitTangent he u c (hessian he u q c w - m • w - τ • v - w') ∧
      ∀ g g', IsOrbitTangent he u c g → IsOrbitTangent he u c g' →
        tangentNorm e (k + 1) v ≤ C * (tangentNorm e k (v' - g) + tangentNorm e k (w' - g')) ∧
        tangentNorm e (k + 1) w ≤ C * (tangentNorm e k (v' - g) + tangentNorm e k (w' - g')) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨Q, hQm, hQ⟩ := exists_term_eq hu hu0 hq hT hc.1
  have hE := fieldMul_mem_adjointableTerms hJ (contMDiff_const (c := pairValue))
  obtain ⟨_, h1, -⟩ := (adjointableTerms hT).sub_mem hQm ((adjointableTerms hT).smul_mem hE m)
  obtain ⟨_, h2, -⟩ := (adjointableTerms hT).smul_mem hE τ
  obtain ⟨C, hC0, hC⟩ := exists_sub_eq (hasSmoothCore_freeOperator hu hu0 hn hT)
    (fun n => (h1 n).1) (fun n => (h2 n).1) (fun V W h h' => by
      have h0 : ⇑(0 : FrameFields e.isFrame SpinorPair) = extendedSection (0, heldPair c 0) := by
        rw [map_zero]
        exact (map_zero extendedSection).symm
      obtain ⟨h3, h4⟩ := eq_zero_of_apply_eq hu hu0 hq hc hQ hz (orbitSpace e.isFrame u c).zero_mem
        (orbitSpace e.isFrame u c).zero_mem h0 h0 h h'
      exact ⟨eq_zero_of_apply_eq_zero hu hu0 hq hc hQ h3 h4 h,
        eq_zero_of_apply_eq_zero hu hu0 hq hc hQ (m := m) (τ := -τ) h4 h3 (by
          rw [neg_smul, LinearMap.neg_apply, ← sub_eq_add_neg]
          exact h')⟩) k
  obtain ⟨A, hA0, hA⟩ := exists_tangentNorm_toTangent_le hu hu0 hT hc.1 (k + 1)
  obtain ⟨B, hB0, hB⟩ := exists_norm_embed_le hu hu0 hT hc.1 k
  refine ⟨A * (C * B), by positivity, fun v' w' hv' hw' => ?_⟩
  obtain ⟨V, W, h3, h4, -, -⟩ := hC (pairSection e.isFrame (isSmoothField_heldPair hc.1 hv'))
    (pairSection e.isFrame (isSmoothField_heldPair hc.1 hw'))
  have hV := isSmoothExtended_symm V.contMDiff
  have hW := isSmoothExtended_symm W.contMDiff
  obtain ⟨-, h5⟩ := eq_of_apply_eq hu hu0 hq hc hQ hv' rfl h3
  obtain ⟨-, h6⟩ := eq_of_apply_eq hu hu0 hq hc hQ (m := m) (τ := -τ) (V := W) (W := V)
    (V' := pairSection e.isFrame (isSmoothField_heldPair hc.1 hw')) hw' rfl
      (by rw [← h4, neg_smul, LinearMap.neg_apply, ← sub_eq_add_neg])
  rw [add_sub_right_comm, add_right_comm] at h5 h6
  have key {x y g : Tangent Y} (hg : IsOrbitTangent (e := e.toFun) e.isFrame u c g)
      (h : x + g = y) : IsOrbitTangent (e := e.toFun) e.isFrame u c (x - y) := by
    rw [← h, sub_add_cancel_left]
    exact (orbitSpace e.isFrame u c).neg_mem hg
  refine ⟨_, _, isTangent_toTangent e.isFrame hc.1 hV.2, isTangent_toTangent e.isFrame hc.1 hW.2,
    key ⟨_, hV.1, rfl⟩ h5, ?_, fun g g' hg hg' => ?_⟩
  · rw [neg_smul, ← sub_eq_add_neg] at h6
    exact key ⟨_, hW.1, rfl⟩ h6
  · have hg1 := (tangentSpace e.isFrame hc.1).sub_mem hv' (isTangent_of_isOrbitTangent hc.1 hn hg)
    have hg2 := (tangentSpace e.isFrame hc.1).sub_mem hw' (isTangent_of_isOrbitTangent hc.1 hn hg')
    obtain ⟨V₁, W₁, h7, h8, h9, h10⟩ :=
      hC (pairSection e.isFrame (isSmoothField_heldPair hc.1 hg1))
        (pairSection e.isFrame (isSmoothField_heldPair hc.1 hg2))
    have hs {v g : Tangent Y} (hv : IsTangent e.toFun c v) (hg : IsTangent e.toFun c (v - g)) :
        ⇑(pairSection e.isFrame (isSmoothField_heldPair hc.1 hv) -
          pairSection e.isFrame (isSmoothField_heldPair hc.1 hg)) =
            extendedSection (0, heldPair c g) := by
      rw [FrameFields.coe_sub]
      refine (map_sub extendedSection (0, heldPair c v) (0, heldPair c (v - g))).symm.trans ?_
      rw [Prod.mk_sub_mk, sub_zero, map_sub, sub_sub_cancel]
    obtain ⟨h11, h12⟩ := eq_zero_of_apply_eq hu hu0 hq hc hQ hz hg hg' (V := V - V₁) (W := W - W₁)
      (hs hv' hg1) (hs hw' hg2) (by
        rw [← h3, ← h7, map_sub, map_sub, map_sub]
        abel) (by
        rw [← h4, ← h8, map_sub, map_sub, map_sub]
        abel)
    rw [FrameFields.coe_sub, map_sub] at h11 h12
    have hb : C * (‖hT.embed k (pairSection e.isFrame (isSmoothField_heldPair hc.1 hg1))‖ +
        ‖hT.embed k (pairSection e.isFrame (isSmoothField_heldPair hc.1 hg2))‖) ≤
          C * (B * (tangentNorm e.toFun k (v' - g) + tangentNorm e.toFun k (w' - g'))) := by
      rw [mul_add B]
      exact mul_le_mul_of_nonneg_left (add_le_add (hB _ hg1) (hB _ hg2)) hC0
    rw [mul_assoc, mul_assoc, sub_eq_zero.1 h11, sub_eq_zero.1 h12]
    exact ⟨(hA V₁).trans (mul_le_mul_of_nonneg_left (h9.trans hb) hA0),
      (hA W₁).trans (mul_le_mul_of_nonneg_left (h10.trans hb) hA0)⟩

end RefinedNotions.Monopole

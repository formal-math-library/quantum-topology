/-
The rate of lines on the blow-up near irreducible pairs.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.BlownPerturbation
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow

/-!
# The rate off the reducible pairs

Off the boundary of the blow-up the rate is the product of the unit spinor with the gradient below,
divided by the radius.  The gradient and the radius depend continuously on the triple below in the
second order, so the rate is bounded near a compact set of irreducible triples.

## Main result

* `MonopoleFloer.exists_abs_rate_le`: **the bound**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Near a compact set, a continuous function is less than a multiple of a positive one. -/
theorem exists_lt_mul_near {H : Type*} [SeminormedAddCommGroup H] {K : Set H} (hK : IsCompact K)
    {f g : H → ℝ} (hf : Continuous f) (hg : Continuous g) (h0 : ∀ y ∈ K, 0 < g y) :
    ∃ C, ∃ ρ > 0, ∀ z, (∃ y ∈ K, ‖z - y‖ ≤ ρ) → f z < C * g z := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z => f z / g z)
    (hf.continuousOn.div hg.continuousOn fun y hy => (h0 y hy).ne')
  obtain ⟨ρ, hρ, h⟩ := hK.exists_thickening_subset_open
    (isOpen_lt hf (hg.const_mul (C + 1))) fun y hy => by
      rw [mem_ofPred_eq, ← div_lt_iff₀ (h0 y hy)]
      exact ((le_abs_self _).trans (hC y hy)).trans_lt (lt_add_one C)
  exact ⟨C + 1, ρ / 2, half_pos hρ, fun z ⟨y, hy, hz⟩ => h (Metric.mem_thickening_iff.2
    ⟨y, hy, by rw [dist_eq_norm]; exact hz.trans_lt (half_lt_self hρ)⟩)⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Off the boundary, the rate is at most the gradient on triples, divided by the radius. -/
theorem radius_mul_abs_rate_le {w v : FrameFields e.isFrame SpinorPair} {p : Field Y → Field Y}
    {c : BlownUp Y} (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)
    (hw : (extendedSection.symm ⇑w).2 = c.blowDown)
    (hv : ⇑v = extendedSection (pairField e.isFrame u p (extendedSection.symm ⇑w))) :
    c.radius * |rate e.isFrame u p c| ≤ ‖v‖ := by
  let φ : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, 0, c.spinor))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hc.1.2⟩)
  have h1 : ⟪φ, v⟫ = c.radius * rate e.isFrame u p c := by
    rw [FrameFields.inner_def, rate, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [hv, show ⇑φ = extendedSection (0, 0, c.spinor) from rfl, inner_extendedSection]
    simp only [pairField, hw, Prod.snd_add, Pi.add_apply, gradient_blowDown_snd hr hc.1.2]
    simp [orbitDirection, BlownUp.blowDown, inner_add_right, real_inner_smul_right,
      inner_spinorSMul_I, SeibergWitten.spinorSMul_smul]
  have h2 : ‖φ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero, ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def, ← hc.2.2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [show ⇑φ = extendedSection (0, 0, c.spinor) from rfl, inner_extendedSection]
    simp
  rw [← abs_of_nonneg hc.2.1, ← abs_mul, ← h1]
  exact (abs_real_inner_le_norm φ v).trans_eq (by rw [h2, one_mul])

variable [T2Space Y] [ConnectedSpace Y] (hu : ContMDiff (𝓡 3)
    ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {Q : TameFamily e.isFrame u E} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N)

include hu hu0 hq hF

/-- **The rate is bounded near irreducible pairs.** -/
theorem exists_abs_rate_le {K : Set (Completion (FrameFields e.isFrame SpinorPair))}
    (hK : IsCompact K) (hK0 : ∀ y ∈ K, J y ≠ 0) : ∃ C, ∃ ρ > 0, ∀ (p : ℝ → Field Y → Field Y)
      (I : Set ℝ) (v w : ℝ → FrameFields e.isFrame SpinorPair) (t : ℝ), IsLineOver u I p v w →
      (∃ y ∈ K, ‖hT.embed 2 (w t) - y‖ ≤ ρ) →
      |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2)| ≤ C := by
  obtain ⟨N, hN⟩ := exists_isPairFlow hu hu0 hq Q (hT := hT)
  let f (z : Completion (FrameFields e.isFrame SpinorPair)) : ℝ :=
    ‖(hT.inclusion ^ 2) (N 0 0 z) - hT.baseMap (hT.inclusion z)‖
  have hf : Continuous f := (((hT.inclusion ^ 2).continuous.comp
    ((hN.contDiff 0).continuous.comp (Continuous.prodMk_right 0))).sub
      (hT.baseMap.continuous.comp hT.inclusion.continuous)).norm
  obtain ⟨C, ρ, hρ, h⟩ := exists_lt_mul_near hK hf (g := fun z => ‖(hT.inclusion ^ 2) (J z)‖)
    ((hT.inclusion ^ 2).continuous.comp J.continuous).norm fun y hy =>
      norm_pos_iff.2 ((map_ne_zero_iff _ (hT.injective_inclusion_pow 2)).2 (hK0 y hy))
  refine ⟨C, ρ, hρ, fun p I v w t hv hy => ?_⟩
  have h1 := h _ hy
  obtain ⟨w', hw', hNw⟩ := hN.exists_value 0 (w t)
  have h2 : f (hT.embed 2 (w t)) = ‖w'‖ := by
    have h3 : N 0 0 (hT.embed 2 (w t)) = hT.embed 2 (w' + freeOperator hn (w t)) := hNw 0
    have h4 := hT.baseMap_embed 0 (w t)
    rw [zero_add, ← hT.inclusion_embed 1 (w t), hT.embed_zero] at h4
    simp only [f]
    rw [h3, h4, inclusion_pow_embed_self, Completion.coe_add, add_sub_cancel_right,
      Completion.norm_coe]
  have hc : IsConfiguration e.toFun (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) :=
    isConfiguration_pairPoint e.isFrame (isSmoothExtended_symm (v t).contMDiff).2
      (hv.radius_nonneg t)
  have hw : extendedSection.symm ⇑(w t) = ((extendedSection.symm ⇑(v t)).1,
      (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).blowDown) := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    rfl
  have h3 : ‖(hT.inclusion ^ 2) (J (hT.embed 2 (w t)))‖ =
      (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius := by
    rw [← phase_inclusion_pow hF.exists_phase, inclusion_pow_embed_self, ← hT.embed_zero,
      norm_phase hu0 hF.exists_phase, hw]
    simp only [BlownUp.blowDown, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, hc.2.2]
    rw [mul_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hc.2.1]
  rw [h2, h3] at h1
  have h4 : (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    exact h1.not_ge (norm_nonneg w')
  have h5 := (radius_mul_abs_rate_le (p := q) hc h4 (congrArg Prod.snd hw)
    (by rw [hw', map_zero, add_zero])).trans_lt h1
  rw [mul_comm] at h5
  exact (lt_of_mul_lt_mul_right h5 hc.2.1).le

end MonopoleFloer

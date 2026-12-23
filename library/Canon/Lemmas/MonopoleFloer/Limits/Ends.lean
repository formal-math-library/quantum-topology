/-
The ends of lines in Coulomb gauge.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GrowingSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.FormGrowth
import Canon.Lemmas.MonopoleFloer.Limits.SlabLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.HalfLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm

/-!
# The ends of lines

If the functional is Morse, a line of finite energy in Coulomb gauge converges at both ends,
exponentially in every order.  In temporal gauge the line is a trajectory of finite energy, so its
velocity decays.  The function of the line solves an equation of second order with this velocity on
the right side, so it decays too.

## Main definition

* `MonopoleFloer.extendedFunction e`: the function of a section, as a section.

## Main results

* `MonopoleFloer.exists_tendsToField_of_integral_le`: trajectories of finite energy.
* `MonopoleFloer.exists_norm_embed_function_le_exp`: the function of a line.
* `MonopoleFloer.IsFiniteLine.exists_limits`: **the ends of a line**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter UniformSpace Module
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Trajectory

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] {Ω : Set (Field Y)} (hM : IsMorse he u q Ω)

omit [ConnectedSpace Y] in
/-- The velocity of a path is bounded by the path near it. -/
theorem exists_fieldNorm_timeDeriv_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℝ → Field Y) (x : Field Y), IsSmoothFamily z → IsSmoothField x →
      ∀ t, fieldNorm e k (timeDeriv 1 z t) ≤
        C * pathNormNat e (k + 2) (fun s => z (t + s) - x) := by
  obtain ⟨C, hC, h⟩ := exists_fieldNorm_le_pathNormNat he k
  refine ⟨C, hC, fun z x hz hx t => ?_⟩
  have h1 : IsSmoothFamily fun s => z (t + s) - x := by
    have h2 := isSmoothFamily_shift hz t
    simp only [add_comm _ t] at h2
    exact ⟨h2.1.sub (hx.1.comp contMDiff_snd), h2.2.sub (hx.2.comp contMDiff_snd)⟩
  have h2 := h _ (isSmoothFamily_timeDeriv h1 1) 0 (by simp)
  have h3 : timeDeriv 1 (fun s => z (t + s) - x) 0 = timeDeriv 1 z t := by
    have h4 := timeDeriv_shift z t 0
    simp only [add_comm _ t, add_zero] at h4
    rw [← h4, timeDeriv_one, timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_sub_const _) (funext fun y => deriv_sub_const _)
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (pathNormNat_succ_le he h1 (k + 1)).2.1 hC)

include hu hu0 hq hM

/-- **Trajectories of finite energy** tend to zeros of the gradient at both ends, and their
velocities decay exponentially, if the functional is Morse near the ends. -/
theorem exists_tendsToField_of_integral_le {z : ℝ → Field Y}
    (hz : IsFlowOn he u (fun _ => q) univ z) (hΩ : ∀ᶠ t in atBot ⊔ atTop, z t ∈ Ω) {E : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) :
    ∃ x x', IsStationary he u q x ∧ IsStationary he u q x' ∧ TendsToField e atBot z x ∧
      TendsToField e atTop z x' ∧ ∃ δ > 0, ∀ k, ∃ C, ∀ t,
        fieldNorm e k (timeDeriv 1 z t) ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h⟩ := hM.exists_tendsToField_atBot hu hu0 hq
  obtain ⟨δ', hδ', h'⟩ := hM.exists_tendsToField_atTop hu hu0 hq
  obtain ⟨⟨b, hb⟩, a, ha⟩ := (eventually_sup.1 hΩ).imp eventually_atBot.1 eventually_atTop.1
  have hf (s t : ℝ) : IsFlowOn he u (fun _ => q) (Icc s t) z := hz.mono (subset_univ _)
  obtain ⟨x, hx, hzx, hk⟩ := h z (min b 1) E fun s hs =>
    ⟨⟨hf s _, fun t ht => hb t (ht.2.trans (min_le_left _ _))⟩, hE s _ hs⟩
  obtain ⟨x', hx', hzx', hk'⟩ := h' z (max a 0) E fun t ht =>
    ⟨⟨hf _ t, fun s hs => ha s ((le_max_left _ _).trans hs.1)⟩, hE _ t ht⟩
  refine ⟨x, x', hx, hx', hzx, hzx', min δ δ', lt_min hδ hδ', fun k => ?_⟩
  obtain ⟨D, hD, h1⟩ := exists_fieldNorm_timeDeriv_le he k
  obtain ⟨C, hC⟩ := hk (k + 2)
  obtain ⟨C', hC'⟩ := hk' (k + 2)
  -- the times between the ends
  have hc : Continuous fun t => fieldNorm e k (timeDeriv 1 z t) * Real.exp (min δ δ' * |t|) :=
    (continuous_fieldNorm_family he (isSmoothFamily_timeDeriv hz.1 1) k).mul (by fun_prop)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := min b 1 - 1) (b := max a 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max (D * |C|) (max (D * |C'|) K), fun t => ?_⟩
  have hle {B r s : ℝ} (hB : B ≤ max (D * |C|) (max (D * |C'|) K)) (hB0 : 0 ≤ B)
      (hrs : r ≤ s) : B * Real.exp r ≤ max (D * |C|) (max (D * |C'|) K) * Real.exp s :=
    mul_le_mul hB (Real.exp_le_exp.2 hrs) (Real.exp_nonneg _) (hB0.trans hB)
  rcases le_total t (min b 1 - 1) with ht | ht
  · refine ((h1 z x hz.1 hx.smooth t).trans (mul_le_mul_of_nonneg_left ((hC t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))) hD)).trans ?_
    rw [← mul_assoc]
    refine hle (le_max_left _ _) (by positivity) ?_
    rw [abs_of_nonpos (by linarith [min_le_right b 1])]
    nlinarith [min_le_left δ δ', min_le_right b 1]
  rcases le_total (max a 0) t with ht' | ht'
  · refine ((h1 z x' hz.1 hx'.smooth t).trans (mul_le_mul_of_nonneg_left ((hC' t ht').trans
      (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_nonneg _))) hD)).trans ?_
    rw [← mul_assoc]
    refine hle ((le_max_left _ _).trans (le_max_right _ _)) (by positivity) ?_
    rw [abs_of_nonneg ((le_max_right a 0).trans ht')]
    nlinarith [min_le_right δ δ', le_max_right a 0]
  · have h2 := (le_abs_self _).trans (hK t ⟨ht, ht'⟩)
    rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.exp_nonneg _))

end Trajectory

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

variable (e) in
/-- The function of a section, as a section. -/
def extendedFunction : End ℝ (FrameFields e.isFrame SpinorPair) :=
  fieldMul e (contMDiff_const (c := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    .inl ℝ ℝ _ ∘L .fst ℝ ℝ _ ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])))

/-- The values of the function of a section. -/
theorem coe_extendedFunction {w : Extended Y} {v : FrameFields e.isFrame SpinorPair}
    (h : ⇑v = extendedSection w) : ⇑(extendedFunction e v) = extendedSection (w.1, 0) := by
  funext y
  rw [extendedFunction, fieldMul_apply, h, extendedSection_eq]
  exact congrArg (fun p => extendedValue (p.1, 0))
    (extendedValue.symm_apply_apply (w.1 y, w.2.1 y, w.2.2 y))

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

/-- The free operator on functions. -/
theorem coe_freeOperator_function {f : Y → ℝ} {p : FrameFields e.isFrame SpinorPair}
    (hp : ⇑p = extendedSection (f, 0)) :
    ⇑(freeOperator hn p) = extendedSection (0, -orbitDirection e.isFrame u 0 f) := by
  have h1 : pairHessian e.isFrame u (fun _ => 0) 0 (f, 0) =
      (0, orbitDirection e.isFrame u 0 f) := by
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
      (funext fun y => ?_))
    · simp [pairHessian, orbitAdjoint, FrameHodge.frameDeriv_constant]
    · simp [pairHessian, fieldDerivative]
    · simp [pairHessian, fieldDerivative]
  rw [coe_freeOperator hn hp, h1, ← map_neg]
  exact congrArg extendedSection (Prod.ext neg_zero rfl)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
include hu hu0

/-- The square of the free operator on functions. -/
theorem coe_freeOperator_sq_function {f : Y → ℝ} {p : FrameFields e.isFrame SpinorPair}
    (hp : ⇑p = extendedSection (f, 0)) : ⇑(freeOperator hn (freeOperator hn p)) =
      extendedSection (orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 f), 0) := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have ht : IsTame e.isFrame u 0 := isTame_zero_of_frame hu hu0
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
    have h1 := (isSmoothExtended_symm p.contMDiff).1
    rwa [hp, LinearEquiv.symm_apply_apply] at h1
  have hS := isSmoothField_orbitDirection (he := e.isFrame) hf hn h0
  have h2 : pairHessian e.isFrame u (fun _ => 0) 0 (0, orbitDirection e.isFrame u 0 f) =
      (orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 f), 0) := by
    have h3 := fieldDerivative_gradient_orbitDirection (he := e.isFrame) hf hu hu0 ht h0
    rw [show (gradient e.isFrame u 0 0).2 = 0 from
      gradient_reducible_snd hu hu0 ht contMDiff_const] at h3
    refine Prod.ext rfl ((congrArg₂ (· + ·) h3 orbitDirection_zero).trans ((add_zero _).trans ?_))
    exact Prod.ext rfl (funext fun y => by simp [spinorSMul])
  have h4 := pairHessian_smul hn isSmoothMap_zero h0 (w := (0, orbitDirection e.isFrame u 0 f))
    ⟨contMDiff_const, hS⟩ (-1)
  rw [neg_one_smul, neg_one_smul, h2, Prod.neg_mk, neg_zero] at h4
  rw [coe_freeOperator hn (coe_freeOperator_function hp), h4, map_neg, neg_neg]

omit [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- Taking the function is bounded in every order. -/
theorem isScaleBounded_extendedFunction (hj : IsJetScale hT) (n : ℕ) :
    hT.IsScaleBounded n n (extendedFunction e) := by
  obtain ⟨_, h, -⟩ := fieldMul_mem_adjointableTerms (e := e) hj
    (contMDiff_const (c := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
      .inl ℝ ℝ _ ∘L .fst ℝ ℝ _ ∘L
        (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])))
  exact (h n).1

/-- **The function in Coulomb gauge** decays exponentially in every order with its velocity, if it
grows slowly and the velocity of the form before the change of the gauge decays. -/
theorem exists_norm_embed_function_le_exp {ξ : ℝ → Y → ℝ} {x h : ℝ → Field Y}
    (hξ : FarTopology.InstantonClosed.IsSmoothFamily ξ) (hx : IsSmoothFamily x)
    (hh : IsSmoothFamily h)
    (h1 : ∀ t y, HasDerivAt (fun s => ξ s y) (-orbitAdjoint e.isFrame u 0 (x t) y) t)
    (h2 : ∀ t y k, (timeDeriv 1 x t).1 y k = (h t).1 y k + 2 * frameDeriv e.toFun k (ξ t) y)
    (hm : ∀ t, ∫ y, ξ t y ∂frameVolume e.toFun = 0) {p w : ℝ → FrameFields e.isFrame SpinorPair}
    (hp : ∀ t, ⇑(p t) = extendedSection (ξ t, 0))
    (hw : ∀ t, ⇑(w t) = extendedSection (-orbitAdjoint e.isFrame u 0 (x t), 0)) {B : ℝ}
    (hB : ∀ t, ‖p t‖ ≤ B * (1 + |t|)) {δ : ℝ} (hδ : 0 < δ)
    (hk : ∀ k, ∃ C, ∀ t, fieldNorm e.toFun k (h t) ≤ C * Real.exp (-δ * |t|)) :
    ∃ μ > 0, ∀ n, ∃ C, ∀ t, ‖hT.embed n (p t)‖ ≤ C * Real.exp (-μ * |t|) ∧
      ‖hT.embed n (w t)‖ ≤ C * Real.exp (-μ * |t|) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hd (y : Y) : deriv (fun s => ξ s y) = fun t => -orbitAdjoint e.isFrame u 0 (x t) y :=
    funext fun t => (h1 t y).deriv
  have hps : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t) := by
    simp only [hp]
    exact isSmoothFamily_extendedSection_iff.2 ⟨hξ, contMDiff_const, contMDiff_const⟩
  have hws : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t) := by
    simp only [hw]
    refine isSmoothFamily_extendedSection_iff.2 ⟨?_, contMDiff_const, contMDiff_const⟩
    have h3 := FarTopology.InstantonClosed.contMDiff_timeDeriv hξ
    simp only [hd] at h3
    exact h3
  let r (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    pairSection e.isFrame (isSmoothField_slice hh t)
  have hr : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(r t) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hh⟩
  let f (t : ℝ) : FrameFields e.isFrame SpinorPair := extendedFunction e (freeOperator hn (r t))
  have hf (t : ℝ) : ⇑(f t) = extendedSection (-orbitAdjoint e.isFrame u 0 (h t), 0) :=
    coe_extendedFunction ((coe_freeOperator hn (w := (0, h t)) rfl).trans (map_neg _ _).symm)
  let L (n : ℕ) := SolvableOperator.scaleMap (isScaleBounded_extendedFunction hj n) ∘L
    SolvableOperator.scaleMap (hT.isScaleBounded_self n)
  have hL (n : ℕ) (t : ℝ) : hT.embed n (f t) = L n (hT.embed (n + 1) (r t)) := by
    simp only [L, f, ContinuousLinearMap.comp_apply, SolvableOperator.scaleMap_embed]
  refine SemilinearFlow.exists_norm_embed_le_exp_sq (hT := hT) (f := f) (fun n => ?_)
    (fun n t => ?_) (fun n t => ?_) (fun t z hz => ?_) (fun z => ⟨‖z‖ * B, fun t => ?_⟩) hδ
    fun n => ?_
  · simp only [hL]
    exact (L n).continuous.comp (hj.continuous_embed hr (n + 1))
  · refine hj.hasDerivAt_embed hps (fun y => ?_) n
    simp only [hp, hw]
    exact hasDerivAt_extendedSection_iff.2 ⟨h1 t y, hasDerivAt_const t _, hasDerivAt_const t _⟩
  · refine hj.hasDerivAt_embed hws (fun y => ?_) n
    have h3 : ⇑(f t + freeOperator hn (freeOperator hn (p t))) = extendedSection
        (-orbitAdjoint e.isFrame u 0 (timeDeriv 1 x t), 0) := by
      have hS := isSmoothField_orbitDirection (he := e.isFrame) (contMDiff_slice hξ t) hn h0
      have h3 := orbitAdjoint_add (e := e) hn h0
        (isSmoothField_slice (isSmoothFamily_timeDeriv hx 1) t) hS
      have h4 : orbitAdjoint e.isFrame u 0 (h t) = orbitAdjoint e.isFrame u 0
          (timeDeriv 1 x t + orbitDirection e.isFrame u 0 (ξ t)) :=
        funext fun y => by simp [orbitAdjoint, spinorSMul, orbitDirection, h2]
      rw [FrameFields.coe_add, hf, coe_freeOperator_sq_function hu hu0 (hp t), ← map_add, h4,
        funext h3]
      refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (add_zero _))
      simp
    rw [h3]
    simp only [hw]
    refine hasDerivAt_extendedSection_iff.2 ⟨?_, hasDerivAt_const t _, hasDerivAt_const t _⟩
    refine (hasDerivAt_orbitAdjoint (z := fun _ => 0) ⟨contMDiff_const, contMDiff_const⟩ hx t
      y).neg.congr_deriv ?_
    simp [timeDeriv_one, spinorSMul]
  · obtain ⟨⟨c, hc⟩, -⟩ := exists_eq_const_of_freeOperator_eq_zero hu hu0 hn hz
    rw [real_inner_comm, inner_eq_integral_add (hp t), hc]
    simp [integral_mul_const, hm, fieldInner]
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg z)
  · obtain ⟨C, hC, h3⟩ := exists_norm_embed_pairSection_le hj (n + 1)
    obtain ⟨D, hD⟩ := hk (n + 1)
    refine ⟨‖L n‖ * (C * D), fun t => ?_⟩
    rw [hL, mul_assoc, mul_assoc]
    exact (L n).le_opNorm_of_le ((h3 _ _).trans (mul_le_mul_of_nonneg_left (hD t) hC))

omit hu hu0 in
/-- The values of a function are bounded by its section, in some order. -/
private theorem exists_abs_le (hj : IsJetScale hT) : ∃ (n : ℕ) (C : ℝ), ∀ (f : Y → ℝ)
    (p : FrameFields e.isFrame SpinorPair), ⇑p = extendedSection (f, 0) →
      ∀ y, |f y| ≤ C * ‖hT.embed n p‖ := by
  obtain ⟨n, C, h⟩ := hj.exists_evaluation []
  refine ⟨n, C, fun f p hp y => ?_⟩
  obtain ⟨L, hL, hL'⟩ := h y
  refine le_trans (le_of_eq ?_) (hL' p)
  have h1 := inner_extendedSection (f, 0) (f, 0) y
  rw [hL, List.foldr_nil, hp, ← abs_norm, ← sq_eq_sq_iff_abs_eq_abs,
    ← real_inner_self_eq_norm_sq, h1]
  simp [sq]

omit hu in
/-- The gauge directions of a function are bounded by the function, in some order. -/
private theorem exists_norm_orbitDirection_le (hj : IsJetScale hT) : ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (f : Y → ℝ) (v p s : FrameFields e.isFrame SpinorPair), ⇑p = extendedSection (f, 0) →
      ⇑s = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 f) →
        ‖s‖ ≤ ‖hT.embed 0 (freeOperator hn p)‖ + C * ‖hT.embed n p‖ * ‖v‖ := by
  obtain ⟨n, C, hC⟩ := exists_abs_le hj
  obtain ⟨D, hD⟩ := hj.exists_norm_embed_le 0
  obtain ⟨D', hD'⟩ := hj.exists_jetNorm_le 0
  have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := by
    rw [hT.embed_zero, Completion.norm_coe]
  refine ⟨n, |D| * (|C| * |D'|), by positivity, fun f v p s hp hs => ?_⟩
  have h1 : ⇑(s + freeOperator hn p) = extendedSection (0, 0, fun y => f y •
      spinorSMul (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑v).2.2 y)) := by
    rw [FrameFields.coe_add, hs, coe_freeOperator_function hp, ← map_add]
    refine congrArg extendedSection (Prod.ext (add_zero _) (Prod.ext (add_neg_cancel _)
      (funext fun y => ?_)))
    simp [orbitDirection, spinorSMul]
  have h2 : ‖s + freeOperator hn p‖ ≤ |D| * (|C| * |D'|) * ‖hT.embed n p‖ * ‖v‖ := by
    have h3 (y : Y) : ‖(s + freeOperator hn p) y‖ ≤ |C| * ‖hT.embed n p‖ * ‖v y‖ := by
      have h3 := abs_le_abs_of_nonneg (abs_nonneg _) (hC f p hp y)
      have h4 := inner_extendedSection (extendedSection.symm ⇑v) (extendedSection.symm ⇑v) y
      rw [LinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at h4
      have h5 : 0 ≤ ∑ k, (extendedSection.symm ⇑v).2.1 y k * (extendedSection.symm ⇑v).2.1 y k :=
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      rw [abs_abs, abs_mul, abs_norm] at h3
      have h6 : ‖(s + freeOperator hn p) y‖ ^ 2 =
          (|f y| * ‖(extendedSection.symm ⇑v).2.2 y‖) ^ 2 := by
        rw [h1, ← real_inner_self_eq_norm_sq, inner_extendedSection, real_inner_self_eq_norm_sq,
          norm_smul, SeibergWitten.norm_spinorSMul
            (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I]
        simp
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), h6, mul_pow, mul_pow, h4]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h3 2) ?_ (by positivity) (by positivity)
      linarith [mul_self_nonneg ((extendedSection.symm ⇑v).1 y)]
    have h4 := FarTopology.InstantonClosed.meanNorm_le_mul e.isFrame v.contMDiff.continuous
      (by positivity) h3
    rw [← h0]
    refine (hD _).trans ((mul_le_mul_of_nonneg_right (le_abs_self D)
      (FarTopology.InstantonClosed.jetNorm_nonneg _ _)).trans ?_)
    have h5 := (hD' v).trans (mul_le_mul_of_nonneg_right (le_abs_self D') (norm_nonneg _))
    rw [h0] at h5
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
      (abs_nonneg D)).trans_eq ?_
    ring
  rw [h0]
  calc ‖s‖ = ‖s + freeOperator hn p - freeOperator hn p‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

omit hu in
/-- The velocity of a line is bounded by those of its function and before the change of the gauge,
and by the function. -/
private theorem exists_norm_velocity_le (hj : IsJetScale hT) : ∃ (n : ℕ) (D : ℝ), 0 ≤ D ∧
    ∀ (v w : FrameFields e.isFrame SpinorPair) (h : Field Y), IsSmoothField h →
      (extendedSection.symm ⇑w).2 + orbitDirection e.isFrame u (extendedSection.symm ⇑v).2
        (extendedSection.symm ⇑v).1 = h → ‖w‖ ≤ ‖extendedFunction e w‖ + D *
          (fieldNorm e.toFun 0 h + ‖hT.embed 1 (extendedFunction e v)‖ +
            ‖hT.embed n (extendedFunction e v)‖ * ‖v‖) := by
  obtain ⟨n, C, hC, h1⟩ := exists_norm_orbitDirection_le hu0 hj
  obtain ⟨C', hC', h2⟩ := exists_norm_embed_pairSection_le hj 0
  have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := by
    rw [hT.embed_zero, Completion.norm_coe]
  set L := SolvableOperator.scaleMap (hT.isScaleBounded_self 0)
  refine ⟨n, C + (C' + ‖L‖), by positivity, fun v w h hh hw => ?_⟩
  have hv := isSmoothExtended_symm v.contMDiff
  have hb := isSmoothField_orbitDirection (he := e.isFrame) hv.1 hn hv.2
  have h3 : w = extendedFunction e w + (pairSection e.isFrame hh - pairSection e.isFrame hb) := by
    refine FrameFields.ext' (Eq.trans ?_ (congrArg (· + _)
      (coe_extendedFunction (extendedSection.apply_symm_apply ⇑w).symm)).symm)
    refine Eq.trans ?_ ((map_add extendedSection _ _).trans
      (congrArg (_ + ·) (map_sub extendedSection _ _)))
    refine (extendedSection.apply_symm_apply ⇑w).symm.trans (congrArg extendedSection
      (Prod.ext ?_ ?_))
    · exact ((congrArg (_ + ·) (sub_self _)).trans (add_zero _)).symm
    · exact ((zero_add _).trans (sub_eq_of_eq_add hw.symm)).symm
  have h4 := h1 _ v (extendedFunction e v) (pairSection e.isFrame hb)
    (coe_extendedFunction (extendedSection.apply_symm_apply ⇑v).symm) rfl
  have h5 := h2 h hh
  have h6 : ‖hT.embed 0 (freeOperator hn (extendedFunction e v))‖ ≤
      ‖L‖ * ‖hT.embed 1 (extendedFunction e v)‖ := by
    rw [← SolvableOperator.scaleMap_embed (hT.isScaleBounded_self 0)]
    exact L.le_opNorm _
  rw [h0] at h5
  have h7 : 0 ≤ fieldNorm e.toFun 0 h := Real.sqrt_nonneg _
  have h8 := norm_nonneg (hT.embed 1 (extendedFunction e v))
  have h9 := mul_nonneg (norm_nonneg (hT.embed n (extendedFunction e v))) (norm_nonneg v)
  calc ‖w‖ = ‖extendedFunction e w + (pairSection e.isFrame hh - pairSection e.isFrame hb)‖ := by
        rw [← h3]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (by
      nlinarith [mul_nonneg hC h7, mul_nonneg hC h8, mul_nonneg hC' h8, mul_nonneg hC' h9,
        mul_nonneg (norm_nonneg L) h7, mul_nonneg (norm_nonneg L) h9])) _)

variable {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {A : ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair}
include hq

omit [ConnectedSpace Y] in
/-- **A line in temporal gauge** is a trajectory of finite energy. -/
private theorem IsFiniteLine.exists_turnPath (hv : IsFiniteLine u (fun _ => q) A univ v) :
    ∃ (θ : ℝ → Y → ℝ) (z : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      IsFlowOn e.isFrame u (fun _ => q) univ z ∧
      (∀ t y, HasDerivAt (fun s => θ s y / 2) (-(extendedSection.symm ⇑(v t)).1 y) t) ∧
      (turnPath e.isFrame u θ 1 z = fun t => (extendedSection.symm ⇑(v t)).2) ∧
      (∀ t, timeDeriv 1 (fun t => (extendedSection.symm ⇑(v t)).2) t + orbitDirection e.isFrame u
        (extendedSection.symm ⇑(v t)).2 (extendedSection.symm ⇑(v t)).1 =
          turnField e.isFrame u (phaseTurn θ 1 t) (timeDeriv 1 z t)) ∧
      ∀ a b, ∫ t in a..b, fieldNorm e.toFun 0 (timeDeriv 1 z t) ^ 2 ≤ A := by
  have hs := hv.isSmoothFamily_symm
  have hG (t : ℝ) := hv.gaugeVelocity_eq (mem_univ t)
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨θ, z, hθ, hz, hθξ, hθz⟩ := exists_isFlowOn_of_gaugeVelocity e.isFrame hu hu0
    (p := fun _ => q) (fun _ g hg x hx => apply_gaugeField_of_isTame hq hu0 hn hg hx)
    (c := fun t y => 2 * (extendedSection.symm ⇑(v t)).1 y) (contMDiff_const.mul hs.1) hs.2
    fun t (_ : t ∈ univ) => hG t
  have h1 : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  have hV (t : ℝ) : timeDeriv 1 (fun t => (extendedSection.symm ⇑(v t)).2) t +
      orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 (extendedSection.symm ⇑(v t)).1 =
        turnField e.isFrame u (phaseTurn θ 1 t) (timeDeriv 1 z t) := by
    have h2 := gaugeVelocity_turnPath e.isFrame hu0 hθ h1 hz.1 t
    rw [hθξ, hθz, gaugeVelocity] at h2
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using h2
  refine ⟨θ, z, hθ, hz, fun t y => ?_, hθz, hV, fun a b => (intervalIntegral.integral_congr
    fun t _ => ?_).trans_le (hv.integral_le a b (mem_univ a) (mem_univ b))⟩
  · refine ((FarTopology.InstantonClosed.hasDerivAt_timePartial hθ t y).div_const 2).congr_deriv ?_
    have h2 : -FarTopology.InstantonClosed.timePartial θ t y =
        2 * (extendedSection.symm ⇑(v t)).1 y := congrFun (congrFun hθξ t) y
    linarith
  · have h2 : turnField e.isFrame u (phaseTurn θ 1 t) (timeDeriv 1 z t) =
        -gradient e.isFrame u q (extendedSection.symm ⇑(v t)).2 := by
      rw [← hV, ← hG, gaugeVelocity]
      simp only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
    rw [← fieldNorm_zero_turnField (he := e.isFrame) hu0 (phaseTurn_mem_gaugeGroup hθ h1 t), h2]
    simp [fieldNorm, derivNormSq]

omit hu in
/-- The limit of a line at one end, if the function of the line tends to zero. -/
private theorem exists_pairField_eq_zero (hj : IsJetScale hT) {l : Filter ℝ} [l.NeBot]
    {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    {z : ℝ → Field Y} (hz : IsSmoothFamily z)
    (hθz : turnPath e.isFrame u θ 1 z = fun t => (extendedSection.symm ⇑(v t)).2) {x₀ : Field Y}
    (hx₀ : IsStationary e.isFrame u q x₀) (hz₀ : TendsToField e.toFun l z x₀) {Θ : Y → ℝ}
    (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Θ)
    (hθΘ : TendsSmoothly e.toFun l (fun t y => θ t y / 2) Θ)
    (hp : ∀ n, Tendsto (fun t => hT.embed n (extendedFunction e (v t))) l (𝓝 (hT.embed n 0)))
    (hw : ∀ y, Tendsto (fun t => orbitAdjoint e.isFrame u 0 (extendedSection.symm ⇑(v t)).2 y) l
      (𝓝 0)) : ∃ y : FrameFields e.isFrame SpinorPair,
        pairField e.isFrame u q (extendedSection.symm ⇑y) = 0 ∧
          ∀ n, Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n y)) := by
  have hs (t : ℝ) := isSmoothExtended_symm (v t).contMDiff
  have hg₀ : (fun y => Complex.exp (Θ y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hΘ 1
  have hθt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => θ t y / 2 :=
    (contMDiff_slice hθ t).div_const 2
  have h1 : TendsToField e.toFun l (fun t => (extendedSection.symm ⇑(v t)).2)
      (gaugeField e.isFrame u (fun y => Complex.exp (Θ y * Complex.I)) x₀) := by
    have h2 : phaseTurn θ 1 = fun t y => Complex.exp ((θ t y / 2 : ℝ) * Complex.I) :=
      funext fun t => funext fun y => mul_one _
    rw [← hθz]
    exact tendsToField_gaugeField e.isFrame hn (phaseTurn_mem_gaugeGroup hθ
      ⟨contMDiff_const, fun _ => norm_one⟩) hg₀ (h2 ▸ isSupClose_exp e.isFrame hθt hΘ
        ((tendsSmoothly_iff_isSupClose e.isFrame hθt hΘ).1 hθΘ)) (isSmoothField_slice hz)
          hx₀.smooth hz₀
  have hy := isSmoothField_gaugeField hn hg₀ hx₀.smooth
  refine ⟨pairSection e.isFrame hy, ?_, hj.tendsto_embed ?_⟩
  · have h2 : orbitAdjoint e.isFrame u 0
        (gaugeField e.isFrame u (fun y => Complex.exp (Θ y * Complex.I)) x₀) = 0 :=
      funext fun y => tendsto_nhds_unique (tendsto_orbitAdjoint (e := e) (u := u) (z := fun _ => 0)
        (x := 0) (fun t => (hs t).2) hy ⟨fun w ε hε => .of_forall fun t x => by simpa using hε,
          fun w ε hε => .of_forall fun t x => by simpa using hε⟩ h1 y) (hw y)
    have h3 := gradient_gaugeField hq hu0 hn hg₀ hx₀.smooth
    rw [hx₀.gradient_eq_zero] at h3
    rw [pairSection, FrameFields.coe_mk, LinearEquiv.symm_apply_apply, pairField, h2, h3,
      orbitDirection_zero]
    exact Prod.ext (funext fun y => by simp) (Prod.ext (by simp [turnField])
      (funext fun y => by simp [turnField, spinorSMul]))
  · have h2 := tendsSmoothly_extendedSection e.isFrame hs ⟨contMDiff_const, hy⟩ (x := (0, _)) ?_ h1
    · simp only [LinearEquiv.apply_symm_apply] at h2
      exact h2
    · have h3 := (tendsSmoothly_triple (hj.tendsSmoothly hp)).1
      have h4 : (extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair)).1 = 0 :=
        congrArg Prod.fst (map_zero extendedSection.symm)
      simpa only [coe_extendedFunction (extendedSection.apply_symm_apply _).symm,
        LinearEquiv.symm_apply_apply, h4] using h3

/-- **The ends of a line** of finite energy in Coulomb gauge, if the functional is Morse near them:
the line converges to zeros of the vector field, exponentially in every order. -/
theorem IsFiniteLine.exists_limits {Ω : Set (Field Y)} (hM : IsMorse e.isFrame u q Ω)
    (hv : IsFiniteLine u (fun _ => q) A univ v)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(v t)).2 ∈ Ω) :
    ∃ x x' : FrameFields e.isFrame SpinorPair,
      pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧
      pairField e.isFrame u q (extendedSection.symm ⇑x') = 0 ∧
      ∃ μ > 0, ∀ m, ∃ C, ∀ t,
        (t ≤ 0 → ‖hT.embed m (v t) - hT.embed m x‖ ≤ C * Real.exp (-μ * |t|)) ∧
        (0 ≤ t → ‖hT.embed m (v t) - hT.embed m x'‖ ≤ C * Real.exp (-μ * |t|)) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨θ, z, hθ, hz, hθξ, hθz, hV, hE⟩ := hv.exists_turnPath hu hu0 hq
  have hzΩ : ∀ᶠ t in atBot ⊔ atTop, z t ∈ Ω := hΩ.mono fun t ht => by
    have h1 : phaseTurn θ 1 t ∈ gaugeGroup Y :=
      phaseTurn_mem_gaugeGroup hθ ⟨contMDiff_const, fun _ => norm_one⟩ t
    have h2 := hM.gaugeField_mem _ (inv_mem_gaugeGroup h1) _ ht
    rwa [← congrFun hθz t, turnPath, gaugeField_inv_gaugeField hu0 h1] at h2
  obtain ⟨x₀, x₁, hx₀, hx₁, hz₀, hz₁, δ, hδ, hk⟩ :=
    exists_tendsToField_of_integral_le hu hu0 hq hM hz hzΩ fun a b _ => hE a b
  have hs := hv.isSmoothFamily_symm
  -- the function and its velocity
  obtain ⟨w, hw, hvw⟩ : ∃ w : ℝ → FrameFields e.isFrame SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(w t)) ∧
        ∀ t y, HasDerivAt (fun s => v s y) (w t y) t := by
    have h1 := FarTopology.InstantonClosed.contMDiff_timeDeriv hv.isSmoothFamily
    exact ⟨fun t => .mk e.isFrame _ (contMDiff_slice h1 t), h1, fun t y =>
      FarTopology.InstantonClosed.hasDerivAt_timePartial hv.isSmoothFamily t y⟩
  have hwc (t : ℝ) (y : Y) := hasDerivAt_components (hvw t y)
  have hd (t : ℝ) (y : Y) := hv.hasDerivAt_triple (mem_univ t) y
  have hw1 (t : ℝ) : (extendedSection.symm ⇑(w t)).1 =
      -orbitAdjoint e.isFrame u 0 (extendedSection.symm ⇑(v t)).2 := funext fun y => by
    refine ((hwc t y).1.unique (hd t y).1).trans (congrArg Neg.neg ?_)
    exact (congrArg (_ + ·) (hv.integral_eq_zero t (mem_univ t))).trans (add_zero _)
  have hp (x : FrameFields e.isFrame SpinorPair) : ⇑(extendedFunction e x) =
      extendedSection ((extendedSection.symm ⇑x).1, 0) :=
    coe_extendedFunction (extendedSection.apply_symm_apply _).symm
  obtain ⟨μ, hμ, hpw⟩ : ∃ μ > 0, ∀ n, ∃ C, ∀ t,
      ‖hT.embed n (extendedFunction e (v t))‖ ≤ C * Real.exp (-μ * |t|) ∧
        ‖hT.embed n (extendedFunction e (w t))‖ ≤ C * Real.exp (-μ * |t|) := by
    obtain ⟨C, hC⟩ := isScaleBounded_extendedFunction hj 0
    refine exists_norm_embed_function_le_exp hu hu0 hs.1 hs.2 (isSmoothFamily_timeDeriv hz.1 1)
      (fun t y => (hwc t y).1.congr_deriv (congrFun (hw1 t) y)) (fun t y k => ?_)
      (fun t => hv.integral_eq_zero t (mem_univ t)) (fun t => hp (v t)) (fun t => by rw [hp, hw1])
      (B := |C| * (‖v 0‖ + |A|)) (fun t => ?_) hδ hk
    · have h2 := congrFun (congrFun (congrArg Prod.fst (hV t)) y) k
      simp only [orbitDirection, turnField, Prod.fst_add, Pi.add_apply] at h2
      linarith
    · have h2 := hv.norm_le_add 0 t (mem_univ _) (mem_univ _)
      have h3 : ‖v t‖ ≤ (‖v 0‖ + |A|) * (1 + |t|) := by
        rw [sub_zero] at h2
        nlinarith [le_abs_self A, abs_nonneg t, norm_nonneg (v 0), abs_nonneg A]
      rw [mul_assoc]
      exact (hC (v t)).trans (mul_le_mul (le_abs_self C) h3 (norm_nonneg _) (abs_nonneg C))
  have hlim {l : Filter ℝ} (hl : Tendsto (fun t => |t|) l atTop)
      {r : ℝ → FrameFields e.isFrame SpinorPair} {n : ℕ}
      (hr : ∃ C, ∀ t, ‖hT.embed n (r t)‖ ≤ C * Real.exp (-μ * |t|)) :
      Tendsto (fun t => hT.embed n (r t)) l (𝓝 (hT.embed n 0)) := by
    obtain ⟨C, hC⟩ := hr
    rw [map_zero]
    refine squeeze_zero_norm hC ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hμ))).const_mul C
  -- the gauge transformations
  have hrs : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (fun y => θ t y / 2, (0 : Field Y)) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hθ.div_const 2, contMDiff_const, contMDiff_const⟩
  let r (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hrs t)
  have hr (t : ℝ) : (extendedSection.symm ⇑(r t)).1 = fun y => θ t y / 2 :=
    congrArg Prod.fst (extendedSection.symm_apply_apply _)
  obtain ⟨Θ, Θ', hΘ⟩ := SemilinearFlow.exists_tendsto_embed
    (hasSmoothCore_freeOperator hu hu0 hn hT) (p := r) (w := fun t => -extendedFunction e (v t))
    (fun n => by
      have h1 := ((SolvableOperator.scaleMap (isScaleBounded_extendedFunction hj n)).continuous.comp
        (hj.continuous_embed hv.isSmoothFamily n)).neg
      refine h1.congr fun t => ?_
      rw [Pi.neg_apply, Function.comp_apply, SolvableOperator.scaleMap_embed, map_neg])
    (fun n t => hj.hasDerivAt_embed hrs (fun y => by
      rw [← map_neg, hp]
      have h1 : (extendedSection.symm ⇑(-v t)).1 = -(extendedSection.symm ⇑(v t)).1 :=
        congrArg Prod.fst (map_neg extendedSection.symm _)
      rw [h1]
      exact hasDerivAt_extendedSection_iff.2 ⟨hθξ t y, hasDerivAt_const t _, hasDerivAt_const t _⟩)
        n) hμ fun n => (hpw n).imp fun C hC t => by
        rw [map_neg, norm_neg]
        exact (hC t).1
  have key {l : Filter ℝ} [l.NeBot] (hl : Tendsto (fun t => |t|) l atTop) {x₀ : Field Y}
      (hx₀ : IsStationary e.isFrame u q x₀) (hz₀ : TendsToField e.toFun l z x₀)
      {Θ : FrameFields e.isFrame SpinorPair}
      (hΘ : ∀ n, Tendsto (fun t => hT.embed n (r t)) l (𝓝 (hT.embed n Θ))) :
      ∃ y : FrameFields e.isFrame SpinorPair,
        pairField e.isFrame u q (extendedSection.symm ⇑y) = 0 ∧
          ∀ n, Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n y)) := by
    have h1 := (tendsSmoothly_triple (hj.tendsSmoothly hΘ)).1
    simp only [hr] at h1
    refine exists_pairField_eq_zero hu0 hq hj hθ hz.1 hθz hx₀ hz₀
      (isSmoothExtended_symm Θ.contMDiff).1 h1
      (fun n => hlim hl ((hpw n).imp fun C hC t => (hC t).1)) fun y => ?_
    obtain ⟨n, C, hC⟩ := exists_abs_le hj
    have h2 := (hlim hl ((hpw n).imp fun C hC t => (hC t).2)).norm.const_mul C
    rw [map_zero, norm_zero, mul_zero] at h2
    refine squeeze_zero_norm (fun t => ?_) h2
    have h3 := hC _ _ (hp (w t)) y
    rwa [hw1, Pi.neg_apply, abs_neg] at h3
  obtain ⟨y₀, hy₀, hv₀⟩ := key tendsto_abs_atBot_atTop hx₀ hz₀ fun n => (hΘ n).1
  obtain ⟨y₁, hy₁, hv₁⟩ := key tendsto_abs_atTop_atTop hx₁ hz₁ fun n => (hΘ n).2
  have hvc (n : ℕ) := hj.continuous_embed hv.isSmoothFamily n
  -- the velocity
  have hwb : ∃ C, ∀ t, ‖w t‖ ≤ C * Real.exp (-min μ δ * |t|) := by
    obtain ⟨K, hK, hvK⟩ := exists_isCompact_of_tendsto (hvc 0) (hv₀ 0) (hv₁ 0)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨n, D, hD, h1⟩ := exists_norm_velocity_le hu0 hj
    obtain ⟨C₀, hC₀⟩ := hpw 0
    obtain ⟨C₁, hC₁⟩ := hpw 1
    obtain ⟨C₂, hC₂⟩ := hpw n
    obtain ⟨C₃, hC₃⟩ := hk 0
    refine ⟨|C₀| + D * (|C₃| + |C₁| + |C₂| * M), fun t => ?_⟩
    have hε {C ν r : ℝ} (hν : min μ δ ≤ ν) (h : r ≤ C * Real.exp (-ν * |t|)) :
        r ≤ |C| * Real.exp (-min μ δ * |t|) :=
      h.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (neg_le_neg hν) (abs_nonneg t))) (Real.exp_nonneg _) (abs_nonneg C))
    have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := by
      rw [hT.embed_zero, Completion.norm_coe]
    have hg := phaseTurn_mem_gaugeGroup hθ ⟨contMDiff_const, fun _ => norm_one⟩ t
    have hwt : timeDeriv 1 (fun t => (extendedSection.symm ⇑(v t)).2) t =
        (extendedSection.symm ⇑(w t)).2 :=
      Prod.ext (funext fun y => (hasDerivAt_timeDeriv hs.2 t y).1.unique (hwc t y).2.1)
        (funext fun y => (hasDerivAt_timeDeriv hs.2 t y).2.unique (hwc t y).2.2)
    have h2 := h1 (v t) (w t) _ (isSmoothField_turnField hn hg
      (isSmoothField_slice (isSmoothFamily_timeDeriv hz.1 1) t)) (hwt ▸ hV t)
    have h3 : ‖v t‖ ≤ M := (h0 _).symm.trans_le (hM _ (hvK t))
    have h4 := hε (min_le_left _ _) (hC₀ t).2
    have h5 := hε (min_le_left _ _) (hC₁ t).1
    have h6 := mul_le_mul (hε (min_le_left _ _) (hC₂ t).1) h3 (norm_nonneg _) (by positivity)
    have h7 := hε (min_le_right _ _) (hC₃ t)
    rw [h0] at h4
    rw [fieldNorm_zero_turnField hu0 hg] at h2
    refine h2.trans ((add_le_add h4 (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h7 h5) h6)
      hD)).trans_eq ?_)
    ring
  obtain ⟨C, hC⟩ := hwb
  exact ⟨y₀, y₁, hy₀, hy₁, SemilinearFlow.exists_norm_embed_sub_le_exp
    (fun t => hj.hasDerivAt_embed hv.isSmoothFamily (hvw t) 0) (lt_min hμ hδ) hC hvc fun n =>
      ⟨hv₀ n, hv₁ n⟩⟩

end MonopoleFloer

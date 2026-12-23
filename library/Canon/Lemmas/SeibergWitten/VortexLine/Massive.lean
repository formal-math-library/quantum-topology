/-
The extended Hessian on fields supported where the spinor is large.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable

/-!
# The extended Hessian where the spinor is large

The term of the extended Hessian that is linear in the spinor anticommutes with the symbol, and its
square is the square of the length of the spinor. So it works like a mass.

## Main definition

* `SeibergWitten.VortexLine.massTerm`: this term.

## Main result

* `SeibergWitten.VortexLine.exists_le_sliceOperator_of_massive`: the linear estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm meanNorm IsCliffordSystem systemApply)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

/-- Right multiplication by a quaternion from the first to the second component, and by its
conjugate from the second to the first. -/
def massTerm : ℍ[ℝ] →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun χ v => WithLp.toLp 2 (v.snd * star χ, v.fst * χ))
      (fun χ χ' v => by rw [star_add, mul_add, mul_add]; rfl)
      (fun c χ v => by rw [Quaternion.star_smul, mul_smul_comm, mul_smul_comm]; rfl)
      (fun χ v w => by rw [WithLp.add_snd, WithLp.add_fst, add_mul, add_mul]; rfl)
      (fun c χ v => by rw [WithLp.smul_snd, WithLp.smul_fst, smul_mul_assoc, smul_mul_assoc]; rfl)))

variable (χ : ℍ[ℝ]) (v w : SpinorPair)

/-- The value of the term. -/
theorem massTerm_apply : massTerm χ v = WithLp.toLp 2 (v.snd * star χ, v.fst * χ) :=
  rfl

/-- The term is symmetric. -/
theorem inner_massTerm : ⟪massTerm χ v, w⟫ = ⟪v, massTerm χ w⟫ := by
  simp only [massTerm_apply, WithLp.prod_inner_apply, Quaternion.inner_def, star_mul, star_star]
  simp
  ring

/-- The length of the values. -/
theorem norm_massTerm_sq : ‖massTerm χ v‖ ^ 2 = ‖χ‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  show ‖v.snd * star χ‖ ^ 2 + ‖v.fst * χ‖ ^ 2 = _
  rw [norm_mul, norm_mul, norm_star]
  ring

/-- The term anticommutes with the symbol of the extended Hessian. -/
theorem sliceSymbol_massTerm (k : Fin 3) :
    sliceSymbol k (massTerm χ v) = -massTerm χ (sliceSymbol k v) := by
  obtain ⟨p, q⟩ := v
  simp only [massTerm_apply, sliceSymbol_apply, sliceClifford_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [mul_assoc]
  · simp [mul_assoc]

variable (n a : Fin 3 → ℝ)

/-- The terms of the extended Hessian that are linear in the spinor and the connection. -/
theorem tripleValue_linearizationCross_two_smul : tripleValue (linearizationCross n ((2 : ℝ) • χ, a)
    (valueTriple v)) = massTerm (χ * imQ n) v +
      WithLp.toLp 2 (0, (1 / 2 : ℝ) • (imQ a * v.snd * imQ n)) := by
  obtain ⟨p, q⟩ := v
  rw [tripleValue_apply, valueTriple_apply, linearizationCross_apply, massTerm_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · ext <;> simp [linearizationCrossFun, quadraticPolar_im, spinorInner, spinorSMul_I, clifford,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · ext <;> simp [linearizationCrossFun, spinorSMul_I, clifford, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK] <;> ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {x : MonopoleFloer.Field Y}

/-- The term of order zero of the extended Hessian. -/
theorem sliceTerm_eq_add (y : Y) : sliceTerm u x he y v = sliceTerm u 0 he y v +
    (massTerm (x.2 y * imQ (direction he u y)) v +
      WithLp.toLp 2 (0, (1 / 2 : ℝ) • (imQ (x.1 y) * v.snd * imQ (direction he u y)))) := by
  have h : ∀ x : MonopoleFloer.Field Y, sliceTerm u x he y v =
      tripleValue (linearizationSymbol he u y 0 0 (valueTriple v, 0)) +
        tripleValue (linearizationCross (direction he u y) ((2 : ℝ) • x.2 y, x.1 y)
          (valueTriple v)) := fun x => by
    rw [← map_add, ← linearizationSymbol_eq_add_cross]
    rfl
  have h0 : tripleValue (linearizationCross (direction he u y)
      ((2 : ℝ) • (0 : MonopoleFloer.Field Y).2 y, (0 : MonopoleFloer.Field Y).1 y)
        (valueTriple v)) = 0 := by
    simp [show ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ)) = 0 from rfl]
  rw [h, h 0, h0, add_zero, tripleValue_linearizationCross_two_smul]

/-- The term of order zero is smooth. -/
theorem contMDiff_sliceTerm_of_direction
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hx : IsSmoothField x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (sliceTerm u x he) := by
  refine contMDiff_clm_of_apply fun v => ?_
  have h := (sliceOperator hn isSmoothMap_zero hx (.mk he (fun _ => v) contMDiff_const)).contMDiff
  rw [coe_sliceOperator_zero] at h
  refine h.congr fun y => ?_
  simp [systemApply, frameDeriv_fun_const]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

variable (he) in
/-- The product of the derivative and the term is of order zero. -/
theorem two_mul_integral_inner_massTerm {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)
    {V : Y → SpinorPair} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
    2 * ∫ y, ⟪∑ k, sliceSymbol k (frameDeriv e k V y), massTerm (χ y) (V y)⟫ ∂frameVolume e =
      ∫ y, ∑ k, ⟪V y, sliceSymbol k (massTerm (frameDeriv e k χ y + frameDivergence he k y • χ y)
        (V y))⟫ ∂frameVolume e := by
  have hM : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => massTerm (χ y) (V y) :=
    contMDiff_bilin massTerm hχ hV
  have hS := isCliffordSystem_sliceSymbol
  have hσ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => sliceSymbol k (massTerm (χ y) (V y)) :=
    fun k => (sliceSymbol k).contMDiff.comp hM
  have hc : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ⟪V y, sliceSymbol k (massTerm (χ y) (V y))⟫ :=
    fun k => (contDiff_inner (𝕜 := ℝ) (E := SpinorPair) (n := ∞)).contMDiff.comp
      (hV.prodMk_space (hσ k))
  have hd : ∀ k y, frameDeriv e k (fun y => ⟪V y, sliceSymbol k (massTerm (χ y) (V y))⟫) y =
      -(2 * ⟪sliceSymbol k (frameDeriv e k V y), massTerm (χ y) (V y)⟫) +
        ⟪V y, sliceSymbol k (massTerm (frameDeriv e k χ y) (V y))⟫ := fun k y => by
    have h1 := frameDeriv_fun_bilin e k (innerSL ℝ (E := SpinorPair))
      (hV.mdifferentiableAt (x := y) (by simp)) ((hσ k).mdifferentiableAt (x := y) (by simp))
    have h2 := frameDeriv_clm_apply e k (sliceSymbol k) (hM.mdifferentiableAt (x := y) (by simp))
    have h3 := frameDeriv_fun_bilin e k massTerm (hχ.mdifferentiableAt (x := y) (by simp))
      (hV.mdifferentiableAt (x := y) (by simp))
    have h4 := hS.skew k (frameDeriv e k V y) (massTerm (χ y) (V y))
    have h5 : ⟪V y, sliceSymbol k (massTerm (χ y) (frameDeriv e k V y))⟫ =
        -⟪sliceSymbol k (frameDeriv e k V y), massTerm (χ y) (V y)⟫ := by
      rw [sliceSymbol_massTerm, inner_neg_right, ← inner_massTerm, real_inner_comm]
    refine h1.trans ?_
    rw [h2, h3, map_add, map_add, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, h5]
    linarith
  have h0 : ∀ k, ∫ y, (frameDeriv e k (fun y => ⟪V y, sliceSymbol k (massTerm (χ y) (V y))⟫) y +
      frameDivergence he k y • ⟪V y, sliceSymbol k (massTerm (χ y) (V y))⟫) ∂frameVolume e = 0 :=
    fun k => integral_frameDeriv_add_frameDivergence_smul he k ((hc k).of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  have hdV := fun k => contMDiff_frameDeriv (hf k) hV
  have i1 : ∀ k, Integrable (fun y => frameDeriv e k
      (fun y => ⟪V y, sliceSymbol k (massTerm (χ y) (V y))⟫) y +
        frameDivergence he k y • ⟪V y, sliceSymbol k (massTerm (χ y) (V y))⟫) (frameVolume e) :=
    fun k => integrable_frameVolume he ((contMDiff_frameDeriv (hf k) (hc k)).continuous.add
      ((contMDiff_frameDivergence he k).continuous.smul (hc k).continuous))
  have i2 : Integrable (fun y => ⟪∑ k, sliceSymbol k (frameDeriv e k V y), massTerm (χ y) (V y)⟫)
      (frameVolume e) := integrable_frameVolume he ((continuous_finsetSum _ fun k _ =>
        (sliceSymbol k).continuous.comp (hdV k).continuous).inner hM.continuous)
  have h6 := integral_finsetSum (μ := frameVolume e) Finset.univ fun k _ => i1 k
  rw [Finset.sum_eq_zero fun k _ => h0 k] at h6
  rw [← integral_const_mul, ← zero_add (∫ y, _ ∂_), ← h6, ← integral_add
    (integrable_finsetSum _ fun k _ => i1 k) (i2.const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hd, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add massTerm, map_smul massTerm, _root_.add_apply, _root_.smul_apply, map_add,
    map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul]
  ring

/-- The symbol keeps the length. -/
theorem norm_sliceSymbol (k : Fin 3) : ‖sliceSymbol k v‖ = ‖v‖ := by
  have h := isCliffordSystem_sliceSymbol.clifford k k v
  rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h
  have h1 := isCliffordSystem_sliceSymbol.skew k v (sliceSymbol k v)
  rw [smul_right_injective SpinorPair (two_ne_zero' ℝ) h, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The length of an imaginary quaternion. -/
theorem norm_imQ_le : ‖imQ a‖ ≤ 2 * ‖a‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h : ∀ k, a k ^ 2 ≤ ‖a‖ ^ 2 := fun k => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm a k) 2
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖a‖]

omit [T2Space Y] in
/-- Fields with smaller values have smaller norm. -/
theorem norm_le_mul_norm_of_forall {U V : FrameFields he SpinorPair} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ‖U y‖ ≤ c * ‖V y‖) : ‖U‖ ≤ c * ‖V‖ := by
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  exact FarTopology.InstantonClosed.meanNorm_le_mul he V.contMDiff.continuous hc h

/-- **The linear estimate where the spinor is large.** -/
theorem exists_le_sliceOperator_of_massive
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0) :
    ∃ ε c s₀ : ℝ, 0 < ε ∧ 0 < c ∧ ∀ s, s₀ ≤ s → ∀ (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w) (V : FrameFields he SpinorPair),
      (∀ y, V y ≠ 0 → s / 2 ≤ ‖w.2 y‖ ∧ ‖w.1 y‖ ≤ ε * s ∧
        ∀ i, ‖frameDeriv e i w.2 y‖ ≤ ε * s ^ 2) →
      c * (s ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2) ≤
        ‖sliceOperator hn isSmoothMap_zero hw V‖ ^ 2 := by
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hn
  have hN1 : ∀ y, ‖imQ (direction he u y)‖ = 1 := fun y => by
    have h := congrArg norm (imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu0 y)))
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg (imQ (direction he u y))]
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B₀, hB₀⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  have hB1 := fun k => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDivergence he k).continuous.continuousOn
  have hB2 := fun k => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv (hf k) hN).continuous.continuousOn
  choose B₁ hB₁ using hB1
  choose B₂ hB₂ using hB2
  obtain ⟨B, hB, hB'⟩ := FarTopology.InstantonClosed.jetNorm_succ_le_of_diracType he
    isCliffordSystem_sliceSymbol.skew isCliffordSystem_sliceSymbol.clifford
    (Y := fun _ : Y => 0) contMDiff_const 0
  refine ⟨1 / 48, 1 / (64 * (1 + B ^ 2)), 1 + 16 * |B₀| + 8 * ∑ k, (|B₁ k| + |B₂ k|), by norm_num,
    by positivity, fun s hs w hw V hV => ?_⟩
  have hS : 0 ≤ ∑ k, (|B₁ k| + |B₂ k|) := Finset.sum_nonneg fun k _ => by positivity
  set χ : Y → ℍ[ℝ] := fun y => w.2 y * imQ (direction he u y) with hχ
  have hχs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hw.2 hN
  have hχn : ∀ y, ‖χ y‖ = ‖w.2 y‖ := fun y => by rw [hχ, norm_mul, hN1, mul_one]
  set D : FrameFields he SpinorPair := .mk he (systemApply sliceSymbol (fun _ => 0) e V)
    (FarTopology.InstantonClosed.contMDiff_systemApply he contMDiff_const V.contMDiff)
  set M : FrameFields he SpinorPair := .mk he (fun y => massTerm (χ y) (V y))
    (contMDiff_bilin massTerm hχs V.contMDiff)
  set E := sliceOperator hn isSmoothMap_zero hw V - (D + M) with hE
  have hM : ∀ y, ‖M y‖ = ‖w.2 y‖ * ‖V y‖ := fun y => by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, ← hχn]
    exact norm_massTerm_sq _ _
  have hV' : ∀ y, V y ≠ 0 → |B₀| + ‖w.1 y‖ ≤ 1 / 6 * ‖w.2 y‖ ∧ 3 * (1 / 48 * s ^ 2) +
      ∑ k, (|B₁ k| + |B₂ k|) * ‖w.2 y‖ ≤ 1 / 2 * ‖w.2 y‖ ^ 2 := fun y hy => by
    obtain ⟨h1, h2, -⟩ := hV y hy
    rw [← Finset.sum_mul]
    have h3 : ∑ k, (|B₁ k| + |B₂ k|) ≤ 1 / 4 * ‖w.2 y‖ := by linarith [abs_nonneg B₀]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (w.2 y)), abs_nonneg B₀]
  have hE' : ‖E‖ ≤ 1 / 6 * ‖M‖ := by
    refine norm_le_mul_norm_of_forall (by norm_num) fun y => ?_
    have h1 : E y = sliceTerm u 0 he y (V y) + WithLp.toLp 2 (0, (1 / 2 : ℝ) •
        (imQ (w.1 y) * (V y).snd * imQ (direction he u y))) := by
      have h2 := congrFun (coe_sliceOperator_zero hn hw V) y
      rw [systemApply, sliceTerm_eq_add] at h2
      rw [hE, FrameFields.coe_sub, Pi.sub_apply, h2]
      show _ - ((∑ k, sliceSymbol k (frameDeriv e k V y)) + 0 + massTerm (χ y) (V y)) = _
      abel
    rw [h1, hM]
    rcases eq_or_ne (V y) 0 with h0 | h0
    · simp [h0]
    · have h2 : ‖sliceTerm u 0 he y (V y)‖ ≤ |B₀| * ‖V y‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hB₀ ⟨y, rfl⟩).trans (le_abs_self _)) (norm_nonneg _))
      have h3 : ‖(1 / 2 : ℝ) • (imQ (w.1 y) * (V y).snd * imQ (direction he u y))‖ ≤
          ‖w.1 y‖ * ‖V y‖ := by
        rw [norm_smul, norm_mul, norm_mul, hN1, mul_one, Real.norm_of_nonneg (by norm_num),
          ← mul_assoc]
        exact mul_le_mul (by linarith [norm_imQ_le (w.1 y)]) (WithLp.norm_snd_le _ _)
          (norm_nonneg _) (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [WithLp.norm_toLp_snd]
      nlinarith [mul_le_mul_of_nonneg_right (hV' y h0).1 (norm_nonneg (V y))]
  have hDM : -(1 / 2) * ‖M‖ ^ 2 ≤ 2 * ⟪D, M⟫ := by
    have h1 : ⟪D, M⟫ = ∫ y, ⟪∑ k, sliceSymbol k (frameDeriv e k V y), massTerm (χ y) (V y)⟫
        ∂frameVolume e := integral_congr_ae (ae_of_all _ fun y => by
      show ⟪(∑ k, sliceSymbol k (frameDeriv e k V y)) + 0, massTerm (χ y) (V y)⟫ = _
      rw [add_zero])
    rw [h1, two_mul_integral_inner_massTerm he hχs V.contMDiff, ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def, ← integral_const_mul]
    refine integral_mono ((FrameFields.integrable_inner M M).const_mul _) ?_ fun y => ?_
    · exact integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
        V.contMDiff.continuous.inner ((sliceSymbol k).continuous.comp (contMDiff_bilin massTerm
          ((contMDiff_frameDeriv (hf k) hχs).add ((contMDiff_frameDivergence he k).smul hχs))
            V.contMDiff).continuous))
    · simp only [real_inner_self_eq_norm_sq, hM]
      rcases eq_or_ne (V y) 0 with h0 | h0
      · simp [h0]
      · have h2 : ∀ k, -((1 / 48 * s ^ 2 + (|B₁ k| + |B₂ k|) * ‖w.2 y‖) * ‖V y‖ ^ 2) ≤
            ⟪V y, sliceSymbol k (massTerm (frameDeriv e k χ y + frameDivergence he k y • χ y)
              (V y))⟫ := fun k => by
          have h3 : ‖frameDeriv e k χ y + frameDivergence he k y • χ y‖ ≤
              1 / 48 * s ^ 2 + (|B₁ k| + |B₂ k|) * ‖w.2 y‖ := by
            have h5 := frameDeriv_fun_mul e k (hw.2.mdifferentiableAt (x := y) (by simp))
              (hN.mdifferentiableAt (x := y) (by simp))
            have h6 := (hB₁ k y trivial).trans (le_abs_self _)
            have h7 := (hB₂ k y trivial).trans (le_abs_self _)
            have h8 := (hV y h0).2.2 k
            rw [show frameDeriv e k χ y = _ from h5]
            refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
            rw [norm_mul, norm_mul, norm_smul, hN1, hχn, mul_one]
            nlinarith [mul_le_mul_of_nonneg_right h6 (norm_nonneg (w.2 y)),
              mul_le_mul_of_nonneg_left h7 (norm_nonneg (w.2 y))]
          refine (neg_le_neg ?_).trans (neg_abs_le _)
          refine (abs_real_inner_le_norm _ _).trans ?_
          have h4 : ‖massTerm (frameDeriv e k χ y + frameDivergence he k y • χ y) (V y)‖ =
              ‖frameDeriv e k χ y + frameDivergence he k y • χ y‖ * ‖V y‖ := by
            refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
            rw [mul_pow, norm_massTerm_sq]
          rw [norm_sliceSymbol, h4, sq]
          nlinarith [mul_le_mul_of_nonneg_right h3 (mul_self_nonneg ‖V y‖)]
        have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
        refine le_trans ?_ h3
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 := mul_le_mul_of_nonneg_right (hV' y h0).2 (sq_nonneg ‖V y‖)
        push_cast
        linarith
  have hs1 : 1 ≤ s := by linarith [abs_nonneg B₀]
  have hMV : s / 2 * ‖V‖ ≤ ‖M‖ := by
    have h1 : ‖V‖ ≤ 2 / s * ‖M‖ := norm_le_mul_norm_of_forall (by positivity) fun y => by
      rcases eq_or_ne (V y) 0 with h0 | h0
      · rw [h0, norm_zero]
        positivity
      · rw [hM, ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [div_mul_eq_mul_div, one_le_div (by linarith)]
        linarith [(hV y h0).1]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
    linarith
  have hj : jetNorm e 1 V ≤ B * (‖D‖ + ‖V‖) := by
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    exact hB' V V.contMDiff
  have h1 : ‖D + M‖ ≤ ‖sliceOperator hn isSmoothMap_zero hw V‖ + ‖E‖ := by
    rw [show D + M = sliceOperator hn isSmoothMap_zero hw V - E by rw [hE]; abel]
    exact norm_sub_le _ _
  have h2 := norm_add_sq_real D M
  set L := ‖sliceOperator hn isSmoothMap_zero hw V‖
  have h3 : ‖D‖ ^ 2 + 4 / 9 * ‖M‖ ^ 2 ≤ 2 * L ^ 2 := by
    have h4 : ‖D + M‖ ^ 2 ≤ (L + 1 / 6 * ‖M‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h1.trans (by linarith)) 2
    nlinarith [sq_nonneg (L - 1 / 6 * ‖M‖)]
  have h4 : jetNorm e 1 V ^ 2 ≤ 2 * B ^ 2 * (‖D‖ ^ 2 + ‖V‖ ^ 2) := by
    refine (pow_le_pow_left₀ (FarTopology.InstantonClosed.jetNorm_nonneg _ _) hj 2).trans ?_
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (‖D‖ - ‖V‖))]
  have h5 : (s * ‖V‖) ^ 2 ≤ 4 * ‖M‖ ^ 2 := by
    have h6 := pow_le_pow_left₀ (by positivity) hMV 2
    nlinarith
  have h6 : ‖V‖ ^ 2 ≤ (s * ‖V‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) hs1) 2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg B), mul_le_mul_of_nonneg_left h3 (sq_nonneg B),
    mul_le_mul_of_nonneg_left h5 (sq_nonneg B), mul_nonneg (sq_nonneg B) (sq_nonneg ‖M‖)]

end SeibergWitten.VortexLine

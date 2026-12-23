import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.Blend

/-!
# The suture function of the gap under a cut

In the gap `|φ - 1|² height ≤ δ` under the cut of width `δ` the function
`sign (|φ - 1|² + δ - |φ - 1|² height) - height · Im φ` has the sign of the suture function on the
edge and is the suture function of the cut on the edge of the cut. For small `δ` its zeros in the
gap are regular, and they cross both ends transversally.

## Main definitions

* `Canon.Sutured.Piece.gapSign`, `Canon.Sutured.Piece.gapSurface`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_gapSign_regular`
* `Canon.Sutured.Piece.IsAdmissibleWidth.surjective_mfderiv_gapSign`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

namespace Piece

/-- The suture function of the gap under the cut of width `δ`. -/
def gapSign (P : Piece N) (φ : N → ℂ) (δ : ℝ) (x : N) : ℝ :=
  P.sign x * (cutGauge φ x + δ - cutGauge φ x * P.height x) - P.height x * (φ x).im

/-- The zeros of that function in the gap. -/
def gapSurface (P : Piece N) (φ : N → ℂ) (δ : ℝ) : Set N :=
  {x | 0 ≤ P.height x ∧ cutGauge φ x * P.height x ≤ δ ∧ P.gapSign φ δ x = 0}

variable {P : Piece N} {φ : N → ℂ} {δ ε : ℝ} {x : N}

omit [IsManifold (𝓡 3) ∞ N] in
theorem gapSign_eq (δ : ℝ) (x : N) :
    P.gapSign φ δ x = P.cutSign φ x - P.sign x * P.cutHeight φ δ x := by
  simp only [gapSign, cutSign, cutHeight]
  ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- On the edge of the cut it is the suture function of the cut. -/
theorem gapSign_eq_cutSign (h : P.cutHeight φ δ x = 0) : P.gapSign φ δ x = P.cutSign φ x := by
  rw [gapSign_eq, h, mul_zero, sub_zero]

omit [IsManifold (𝓡 3) ∞ N] in
/-- On the edge it is a positive multiple of the suture function. -/
theorem gapSign_of_mem_edge (h : P.height x = 0) :
    P.gapSign φ δ x = P.sign x * (cutGauge φ x + δ) := by
  simp [gapSign, h]

omit [IsManifold (𝓡 3) ∞ N] in
/-- In the gap the weight of the suture function is positive. -/
theorem gapWeight_pos (hδ : 0 < δ) (h : cutGauge φ x * P.height x ≤ δ) :
    0 < cutGauge φ x + δ - cutGauge φ x * P.height x := by
  rcases (show 0 ≤ cutGauge φ x from Complex.normSq_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, sub_zero, zero_add]
    exact hδ
  · linarith

omit [IsManifold (𝓡 3) ∞ N] in
theorem contMDiff_gapSign (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (δ : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.gapSign φ δ) := by
  rw [show P.gapSign φ δ = fun x => P.cutSign φ x - P.sign x * P.cutHeight φ δ x from
    funext (gapSign_eq δ)]
  exact (contMDiff_cutSign hφ).sub (P.contMDiff_sign.mul (contMDiff_cutHeight hφ δ))

/-- The differential of the suture function of the gap. -/
theorem mvfderiv_gapSign_apply (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (δ : ℝ)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (P.gapSign φ δ) x v =
      mvfderiv (𝓡 3) P.sign x v * (cutGauge φ x + δ - cutGauge φ x * P.height x) +
        P.sign x * (mvfderiv (𝓡 3) (cutGauge φ) x v -
          (mvfderiv (𝓡 3) (cutGauge φ) x v * P.height x +
            cutGauge φ x * mvfderiv (𝓡 3) P.height x v)) -
        (mvfderiv (𝓡 3) P.height x v * (φ x).im +
          P.height x * mvfderiv (𝓡 3) (fun y => (φ y).im) x v) := by
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      HasDerivAt (f ∘ c) (mvfderiv (𝓡 3) f x v) 0 := fun {f} hf =>
    hc f ((hf x).mdifferentiableAt (by simp))
  have hD := hd (contMDiff_cutGauge hφ)
  have hH := hd P.isCompactSide.contMDiff
  have hI : HasDerivAt ((fun y => (φ y).im) ∘ c) (mvfderiv (𝓡 3) (fun y => (φ y).im) x v) 0 :=
    hd (Complex.imCLM.contDiff.contMDiff.comp hφ)
  have h := ((hd P.contMDiff_sign).mul ((hD.add_const δ).sub (hD.mul hH))).sub (hH.mul hI)
  rw [(hd (contMDiff_gapSign hφ δ)).unique h]
  simp [hc0]

/-- Over the open piece, where the real part is positive, the differential of the gauge is a
multiple of that of the imaginary part. -/
theorem IsSheet.re_mul_mvfderiv_cutGauge (hφ : P.IsSheet φ) (hx : 0 < P.height x)
    (v : TangentSpace (𝓡 3) x) :
    (φ x).re * mvfderiv (𝓡 3) (cutGauge φ) x v =
      2 * (φ x).im * mvfderiv (𝓡 3) (fun y => (φ y).im) x v := by
  obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      HasDerivAt (f ∘ c) (mvfderiv (𝓡 3) f x v) 0 := fun {f} hf =>
    hc f ((hf x).mdifferentiableAt (by simp))
  have hR : HasDerivAt ((fun y => (φ y).re) ∘ c) (mvfderiv (𝓡 3) (fun y => (φ y).re) x v) 0 :=
    hd (Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff)
  have hI : HasDerivAt ((fun y => (φ y).im) ∘ c) (mvfderiv (𝓡 3) (fun y => (φ y).im) x v) 0 :=
    hd (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖φ (c t)‖ = 1 :=
    ((hcc.tendsto.eventually (P.continuous_height.continuousAt.eventually
      (lt_mem_nhds (hc0.symm ▸ hx)))).mono fun t ht => hφ.norm_eq_one _ ht.le)
  have hsq : ∀ᶠ t in 𝓝 (0 : ℝ), (φ (c t)).re * (φ (c t)).re + (φ (c t)).im * (φ (c t)).im = 1 :=
    hev.mono fun t ht => by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ht, one_pow]
  have h1 := ((hR.mul hR).add (hI.mul hI)).congr_of_eventuallyEq
    (show (fun _ => (1 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] _ from hsq.mono fun t ht => ht.symm)
  have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique h1
  have h3 : HasDerivAt (cutGauge φ ∘ c) (-2 * mvfderiv (𝓡 3) (fun y => (φ y).re) x v) 0 := by
    refine ((hR.const_mul (-2 : ℝ)).const_add 2).congr_of_eventuallyEq (hsq.mono fun t ht => ?_)
    simp only [comp_apply, cutGauge, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  rw [(hd (contMDiff_cutGauge hφ.contMDiff)).unique h3]
  simp only [comp_apply, hc0] at h2
  linear_combination h2

/-- The zeros of the suture function of the gap cross the edge transversally. -/
theorem surjective_mfderiv_gapSign_edge (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hδ : 0 < δ)
    (hx : P.height x = 0) (h0 : P.gapSign φ δ x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.gapSign φ δ y)) x) := by
  have hA : 0 < cutGauge φ x + δ :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) hδ
  have hs : P.sign x = 0 := by
    rw [gapSign_of_mem_edge hx] at h0
    exact (mul_eq_zero.1 h0).resolve_right hA.ne'
  have hh := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  obtain ⟨v, hv1, hv2⟩ := exists_mvfderiv_eq_of_surjective hh
    ((P.contMDiff_sign x).mdifferentiableAt (by simp))
    (P.transverse x hx (by rw [hs, abs_zero]; exact zero_le_one)) 0 1
  refine surjective_mfderiv_pair hh ((contMDiff_gapSign hφ δ x).mdifferentiableAt (by simp))
    (P.isCompactSide.regular x hx) (v := v) hv1 ?_
  show mvfderiv (𝓡 3) (P.gapSign φ δ) x v ≠ 0
  rw [mvfderiv_gapSign_apply hφ, hv1, hv2, hs, hx]
  simpa using hA.ne'

/-- The zeros of the suture function of the gap cross the edge of the cut transversally. -/
theorem IsAdmissibleWidth.surjective_mfderiv_gapSign (h : P.IsAdmissibleWidth φ ε)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hδ : δ ∈ Ioc 0 ε) (hx : P.cutHeight φ δ x = 0)
    (h0 : P.gapSign φ δ x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.cutHeight φ δ y, P.gapSign φ δ y)) x) := by
  obtain ⟨hside, hreg⟩ := h.2 δ hδ
  have hH : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ δ) y := fun y =>
    (hside.contMDiff y).mdifferentiableAt (by simp)
  obtain ⟨v, hv1, hv2⟩ := exists_mvfderiv_eq_of_surjective (hH x)
    ((contMDiff_cutSign hφ x).mdifferentiableAt (by simp))
    (hreg x hx ((gapSign_eq_cutSign hx).symm.trans h0)) 0 1
  refine surjective_mfderiv_pair (hH x) ((contMDiff_gapSign hφ δ x).mdifferentiableAt (by simp))
    (hside.regular x hx) (v := v) hv1 ?_
  show mvfderiv (𝓡 3) (P.gapSign φ δ) x v ≠ 0
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
  have h1 : HasDerivAt (P.gapSign φ δ ∘ c) _ 0 :=
    ((hc _ ((contMDiff_cutSign hφ x).mdifferentiableAt (by simp))).sub
      ((hc _ ((P.contMDiff_sign x).mdifferentiableAt (by simp))).mul (hc _ (hH x)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun t => gapSign_eq δ (c t))
  have h2 : HasDerivAt (P.gapSign φ δ ∘ c) (mvfderiv (𝓡 3) (P.gapSign φ δ) x v) 0 :=
    hc _ ((contMDiff_gapSign hφ δ x).mdifferentiableAt (by simp))
  rw [h2.unique h1]
  simp only [comp_apply, hc0, hx]
  show mvfderiv (𝓡 3) (P.cutSign φ) x v - (mvfderiv (𝓡 3) P.sign x v * 0 +
    P.sign x * mvfderiv (𝓡 3) (P.cutHeight φ δ) x v) ≠ (0 : ℝ)
  rw [hv1, hv2]
  simp

omit [IsManifold (𝓡 3) ∞ N] in
/-- The zeros in the gap are compact. -/
theorem isCompact_gapSurface (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (δ : ℝ) :
    IsCompact (P.gapSurface φ δ) :=
  P.isCompact_side.inter_right
    ((isClosed_le ((contMDiff_cutGauge hφ).continuous.mul P.continuous_height)
        continuous_const).inter
      (isClosed_eq (contMDiff_gapSign hφ δ).continuous continuous_const))

variable [T2Space N]

/-- Near a point of the piece the zeros in thin gaps are regular. -/
private theorem eventually_gapSign_regular (hφ : P.IsSheet φ) {z : N} (hz : 0 ≤ P.height z) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), z), 0 < q.1 → 0 < P.height q.2 →
      cutGauge φ q.2 * P.height q.2 ≤ q.1 → P.gapSign φ q.1 q.2 = 0 →
      ∃ v : TangentSpace (𝓡 3) q.2, mvfderiv (𝓡 3) (P.gapSign φ q.1) q.2 v ≠ 0 := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hgd := contMDiff_cutGauge hφ.contMDiff
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  have cs : ∀ {f : N → ℝ}, Continuous f → ContinuousAt (fun q : ℝ × N => f q.2) ((0 : ℝ), z) :=
    fun hf => (hf.comp continuous_snd).continuousAt
  have cd : ∀ {f : N → ℝ} {Y : (y : N) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) →
      ContinuousAt (fun q : ℝ × N => mvfderiv (𝓡 3) f q.2 (Y q.2)) ((0 : ℝ), z) := fun hf hY =>
    cs (continuousOn_univ.1 (continuousOn_mfderiv_apply isOpen_univ hf.contMDiffOn
      hY.contMDiffOn))
  have cG : ∀ {Y : (y : N) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) →
      ContinuousAt (fun q : ℝ × N => mvfderiv (𝓡 3) (P.gapSign φ q.1) q.2 (Y q.2))
        ((0 : ℝ), z) := fun {Y} hY => by
    refine ContinuousAt.congr ?_ (Eventually.of_forall fun q =>
      (mvfderiv_gapSign_apply hφ.contMDiff q.1 (Y q.2)).symm)
    have := cs P.continuous_height
    have := cs P.continuous_sign
    have := cs hgd.continuous
    have := cs hu.continuous
    have := cd hh hY
    have := cd hσ hY
    have := cd hgd hY
    have := cd hu hY
    fun_prop
  by_cases h1 : φ z = 1
  swap
  · have hd0 : 0 < cutGauge φ z := Complex.normSq_pos.2 (sub_ne_zero.2 h1)
    rcases hz.lt_or_eq with hpos | h0
    · filter_upwards [(continuous_fst.tendsto ((0 : ℝ), z)).eventually_lt
        ((cs hgd.continuous).mul (cs P.continuous_height)).tendsto (mul_pos hd0 hpos)]
        with q hq _ _ hle _
      exact absurd hle hq.not_ge
    by_cases hs : P.sign z = 0
    · obtain ⟨Y, K, V, hY, -, -, hV, hzV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hσ).contMDiffOn (isCompact_singleton (x := z)) (subset_univ _)
        (fun y hy => hy ▸ P.transverse z h0.symm (by rw [hs, abs_zero]; exact zero_le_one))
        ((0 : ℝ), (1 : ℝ))
      have hval := (mfderiv_pair_apply (hd hh z) (hd hσ z) (Y z)).symm.trans
        (hYV z (hzV (mem_singleton z)))
      have hne : mvfderiv (𝓡 3) (P.gapSign φ 0) z (Y z) ≠ 0 := by
        rw [mvfderiv_gapSign_apply hφ.contMDiff,
          show mvfderiv (𝓡 3) P.height z (Y z) = 0 from congrArg Prod.fst hval,
          show mvfderiv (𝓡 3) P.sign z (Y z) = 1 from congrArg Prod.snd hval, hs, ← h0]
        simpa using hd0.ne'
      exact ((cG hY).eventually_ne hne).mono fun q hq _ _ _ _ => ⟨_, hq⟩
    · have hc : ContinuousAt (fun q : ℝ × N => P.gapSign φ q.1 q.2) ((0 : ℝ), z) := by
        have := cs P.continuous_height
        have := cs P.continuous_sign
        have := cs hgd.continuous
        have := cs hu.continuous
        simp only [gapSign]
        fun_prop
      refine (hc.eventually_ne ?_).mono fun q hq _ _ _ h => absurd h hq
      simp [gapSign, ← h0, hs, hd0.ne']
  have hd0 : cutGauge φ z = 0 := by simp [cutGauge, h1]
  have hi0 : (φ z).im = 0 := by simp [h1]
  have hre : ∀ᶠ q in 𝓝 ((0 : ℝ), z), 0 < (φ q.2).re :=
    (cs (Complex.continuous_re.comp hφ.contMDiff.continuous)).eventually
      (lt_mem_nhds (by simp [h1]))
  rcases hz.lt_or_eq with hpos | h0
  · -- inside the sheet
    obtain ⟨Y, K, V, hY, -, -, hV, hzV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
      hu.contMDiffOn (isCompact_singleton (x := z)) (subset_univ _)
      (fun y hy => hy ▸ LinearMap.surjective
        (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z).toLinearMap)
        fun h => hφ.regular z hz h1 (ContinuousLinearMap.coe_injective h)) (1 : ℝ)
    have hne : mvfderiv (𝓡 3) (P.gapSign φ 0) z (Y z) ≠ 0 := by
      have hgz := hφ.re_mul_mvfderiv_cutGauge hpos (Y z)
      rw [h1] at hgz
      rw [mvfderiv_gapSign_apply hφ.contMDiff, hd0, hi0,
        show mvfderiv (𝓡 3) (fun y => (φ y).im) z (Y z) = 1 from hYV z (hzV (mem_singleton z)),
        show mvfderiv (𝓡 3) (cutGauge φ) z (Y z) = 0 by simpa using hgz]
      simpa using hpos.ne'
    exact ((cG hY).eventually_ne hne).mono fun q hq _ _ _ _ => ⟨_, hq⟩
  -- at the rim
  have hdim : ∀ {q : ℝ × N} {Y : (y : N) → TangentSpace (𝓡 3) y}, 0 < P.height q.2 →
      0 < (φ q.2).re → mvfderiv (𝓡 3) (fun y => (φ y).im) q.2 (Y q.2) = 0 →
      mvfderiv (𝓡 3) (cutGauge φ) q.2 (Y q.2) = 0 := fun {q Y} hh hr hv => by
    have := hφ.re_mul_mvfderiv_cutGauge hh (Y q.2)
    rw [hv, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  by_cases hs : P.sign z = 0
  · obtain ⟨Y, K, V, hY, -, -, hV, hzV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
      (hh.prodMk_space (hσ.prodMk_space hu)).contMDiffOn (isCompact_singleton (x := z))
      (subset_univ _) (fun y hy => hy ▸ hφ.transverse_sutures z h0.symm hs h1)
      ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), z)).eventually
      (hV.mem_nhds (hzV (mem_singleton z))), hre] with q hqV hr hδ' hq hle _
    have hval := (mfderiv_pair_apply (hd hh q.2)
      ((hσ.prodMk_space hu q.2).mdifferentiableAt (by simp)) (Y q.2)).symm.trans (hYV q.2 hqV)
    have hval2 := (mfderiv_pair_apply (hd hσ q.2) (hd hu q.2) (Y q.2)).symm.trans
      (congrArg Prod.snd hval)
    have hv : mvfderiv (𝓡 3) (fun y => (φ y).im) q.2 (Y q.2) = 0 := congrArg Prod.snd hval2
    refine ⟨Y q.2, ?_⟩
    rw [mvfderiv_gapSign_apply hφ.contMDiff, hdim hq hr hv, hv,
      show mvfderiv (𝓡 3) P.height q.2 (Y q.2) = 0 from congrArg Prod.fst hval,
      show mvfderiv (𝓡 3) P.sign q.2 (Y q.2) = 1 from congrArg Prod.fst hval2]
    simpa using (gapWeight_pos hδ' hle).ne'
  · obtain ⟨Y, K, V, hY, -, -, hV, hzV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
      (hh.prodMk_space hu).contMDiffOn (isCompact_singleton (x := z)) (subset_univ _)
      (fun y hy => hy ▸ hφ.transverse z h0.symm h1) ((1 : ℝ), (0 : ℝ))
    have hb : ContinuousAt (fun q : ℝ × N => P.height q.2 * mvfderiv (𝓡 3) P.sign q.2 (Y q.2) -
        2 * P.sign q.2 ^ 2 * (φ q.2).im / (1 + (φ q.2).re) - P.sign q.2) ((0 : ℝ), z) :=
      (((cs P.continuous_height).mul (cd hσ hY)).sub
        (((continuousAt_const.mul ((cs P.continuous_sign).pow 2)).mul (cs hu.continuous)).div
          (continuousAt_const.add (cs (Complex.continuous_re.comp hφ.contMDiff.continuous)))
          (by simp [h1]))).sub (cs P.continuous_sign)
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), z)).eventually
      (hV.mem_nhds (hzV (mem_singleton z))), hre,
      hb.eventually_ne (show _ ≠ (0 : ℝ) by simp [← h0, hi0, hs]),
      (cs P.continuous_sign).eventually_ne hs] with q hqV hr hbq hsq hδ' hq hle hG
    have hval := (mfderiv_pair_apply (hd hh q.2) (hd hu q.2) (Y q.2)).symm.trans (hYV q.2 hqV)
    have hv : mvfderiv (𝓡 3) (fun y => (φ y).im) q.2 (Y q.2) = 0 := congrArg Prod.snd hval
    refine ⟨Y q.2, fun h => ?_⟩
    rw [mvfderiv_gapSign_apply hφ.contMDiff, hdim hq hr hv, hv,
      show mvfderiv (𝓡 3) P.height q.2 (Y q.2) = 1 from congrArg Prod.fst hval] at h
    simp only [gapSign] at hG
    have hA := gapWeight_pos hδ' hle
    have hvne : (φ q.2).im ≠ 0 := fun h0 => by
      rw [h0, mul_zero, sub_zero] at hG
      exact hsq ((mul_eq_zero.1 hG).resolve_right hA.ne')
    have hD : cutGauge φ q.2 * (1 + (φ q.2).re) = 2 * ((φ q.2).im * (φ q.2).im) := by
      have hn : (φ q.2).re * (φ q.2).re + (φ q.2).im * (φ q.2).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one q.2 hq.le, one_pow]
      simp only [cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      linear_combination ((φ q.2).re - 1) * hn
    refine mul_ne_zero (mul_ne_zero hvne hbq) (show 1 + (φ q.2).re ≠ 0 by linarith) ?_
    field_simp
    linear_combination (P.sign q.2 * (1 + (φ q.2).re)) * h -
      mvfderiv (𝓡 3) P.sign q.2 (Y q.2) * (1 + (φ q.2).re) * hG + P.sign q.2 ^ 2 * hD

/-- For small widths the zeros of the suture function of the gap are regular in the gap. -/
theorem IsSheet.exists_gapSign_regular (hφ : P.IsSheet φ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ x, 0 ≤ P.height x → cutGauge φ x * P.height x ≤ δ →
      P.gapSign φ δ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.gapSign φ δ) x ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (P.isCompact_side.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun δ y => 0 < δ → 0 < P.height y → cutGauge φ y * P.height y ≤ δ →
        P.gapSign φ δ y = 0 → ∃ v : TangentSpace (𝓡 3) y, mvfderiv (𝓡 3) (P.gapSign φ δ) y v ≠ 0)
      fun y hy => eventually_gapSign_regular hφ hy)
  refine ⟨r / 2, half_pos hr, fun δ hδ x hx hle h0 hd => ?_⟩
  have hG := fun y => (contMDiff_gapSign (P := P) hφ.contMDiff δ y).mdifferentiableAt (n := ∞)
    (by simp)
  rcases hx.lt_or_eq with hpos | he
  · have hr' : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
      linarith [hδ.2]
    obtain ⟨v, hv⟩ := hball hr' x hx hδ.1 hpos hle h0
    exact hv (DFunLike.congr_fun hd v)
  · obtain ⟨v, -, hv⟩ := exists_mvfderiv_eq_of_surjective
      ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) (hG x)
      (surjective_mfderiv_gapSign_edge hφ.contMDiff hδ.1 he.symm h0) 0 1
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hv.symm.trans (DFunLike.congr_fun hd v))

end Piece

end Canon.Sutured

end

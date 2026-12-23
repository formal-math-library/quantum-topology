import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.FieldFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sliding the core of a handle out of it

In the chart about a handle an explicit field keeps the filling and moves the core, within a
half plane through the axis, onto a curve outside the handle that turns about the filled suture.

## Main definitions

* `Canon.Sutured.slideCurve`

## Main results

* `Canon.Sutured.IsHandleChart.sign_of_mem_edge`
* `Canon.Sutured.IsHandleChart.exists_slide`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- Within the half plane through the axis, the curve from height `-T` to height `T` outside the
cylinder onto which the core is slid. -/
def slideCurve (T t : ℝ) : ℂ × ℝ := ((((1 + T ^ 2 / 8) / (1 + t ^ 2 / 8) : ℝ) : ℂ), t)

/-- The weight of the vertical part of the fields in a handle: positive beyond the middle. -/
def pushWeight (t : ℝ) : ℝ := expNegInvGlue (t ^ 2 - 1)

theorem pushWeight_nonneg (t : ℝ) : 0 ≤ pushWeight t := expNegInvGlue.nonneg _

theorem pushWeight_pos_iff {t : ℝ} : 0 < pushWeight t ↔ 1 < |t| := by
  constructor
  · intro h
    by_contra! ht
    exact h.ne' (expNegInvGlue.zero_of_nonpos (by nlinarith [abs_nonneg t, sq_abs t]))
  · intro ht
    exact expNegInvGlue.pos_of_pos (by nlinarith [sq_abs t])

theorem contDiff_pushWeight : ContDiff ℝ ∞ pushWeight :=
  expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)

/-- The differential of the height of a handle. -/
theorem hasFDerivAt_handleHeight {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Ioo (-2) 2)) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) :
    HasFDerivAt (handleHeight τ)
      ((2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
        deriv τ p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2)
      (2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p := hasFDerivAt_fst.norm_sq
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => τ q.2)
      (deriv τ p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    ((hτ.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hp.2)).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  exact (h1.sub_const 1).add h2

/-- The rate of the horizontal part of the fields in a handle: zero only on the edge where it is
vertical. -/
def pushRate (τ : ℝ → ℝ) (p : ℂ × ℝ) : ℝ :=
  handleHeight τ p - pushWeight p.2 * (p.2 * deriv τ p.2)

theorem contDiffOn_pushRate {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Ioo (-2) 2)) :
    ContDiffOn ℝ ∞ (pushRate τ) handleBox := by
  have hmt : MapsTo (Prod.snd : ℂ × ℝ → ℝ) handleBox (Ioo (-2 : ℝ) 2) := fun p hp => hp.2
  refine ((((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const).contDiffOn.add
    (hτ.comp contDiff_snd.contDiffOn hmt)).sub ?_
  exact (contDiff_pushWeight.comp contDiff_snd).contDiffOn.mul (contDiff_snd.contDiffOn.mul
    ((hτ.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).comp contDiff_snd.contDiffOn hmt))

theorem pushWeight_mul_deriv_nonpos {τ : ℝ → ℝ} (hτ : IsHandleProfile τ) {t : ℝ}
    (ht : t ∈ Ioo (-2 : ℝ) 2) : pushWeight t * (t * deriv τ t) ≤ 0 := by
  rcases (pushWeight_nonneg t).eq_or_lt with h | h
  · simp [← h]
  refine mul_nonpos_of_nonneg_of_nonpos h.le ?_
  rcases (hτ.nonneg t ht).eq_or_lt with h0 | h0
  · have hmin : IsLocalMin τ t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact h0 ▸ hτ.nonneg s hs
    simp [hmin.deriv_eq_zero]
  · exact (hτ.deriv_neg t ht (pushWeight_pos_iff.1 h).le h0).le

theorem pushRate_nonneg {τ : ℝ → ℝ} (hτ : IsHandleProfile τ) {p : ℂ × ℝ} (hp : p ∈ handleBox)
    (hK : 0 ≤ handleHeight τ p) : 0 ≤ pushRate τ p := by
  have := pushWeight_mul_deriv_nonpos hτ hp.2
  rw [pushRate]
  linarith

/-- The rate vanishes in the filling only on the cylinder, beyond the middle. -/
theorem eq_of_pushRate_eq_zero {τ : ℝ → ℝ} (hτ : IsHandleProfile τ) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) (hK : 0 ≤ handleHeight τ p) (h : pushRate τ p = 0) :
    handleHeight τ p = 0 ∧ 1 < |p.2| ∧ τ p.2 = 0 ∧ ‖p.1‖ = 1 := by
  have h' := pushWeight_mul_deriv_nonpos hτ hp.2
  rw [pushRate] at h
  have hK0 : handleHeight τ p = 0 := by linarith
  have ht : 1 < |p.2| := by
    by_contra! hle
    have := hτ.one_lt p.2 ⟨(abs_le.1 hle).1, (abs_le.1 hle).2⟩
    rw [handleHeight] at hK0
    nlinarith [norm_nonneg p.1]
  have hτ0 : τ p.2 = 0 := by
    by_contra hne
    have := hτ.deriv_neg p.2 hp.2 ht.le ((hτ.nonneg _ hp.2).lt_of_ne' hne)
    have := mul_neg_of_pos_of_neg (pushWeight_pos_iff.2 ht) this
    linarith
  refine ⟨hK0, ht, hτ0, ?_⟩
  rw [handleHeight, hτ0] at hK0
  exact (sq_eq_one_iff.1 (by linarith)).resolve_right (by linarith [norm_nonneg p.1])

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}

namespace IsHandleChart

omit [IsManifold (𝓡 3) ∞ N] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The chart as a partial homeomorphism of the box. -/
theorem exists_partialHomeomorph (h : IsHandleChart ι γ P Q x e τ) [IsManifold (𝓡 3) ∞ M] :
    ∃ E : OpenPartialHomeomorph (ℂ × ℝ) M, E.source = handleBox ∧ ⇑E = e ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E E.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ E.symm E.target := by
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  let E : OpenPartialHomeomorph (ℂ × ℝ) M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (h.injOn.toPartialEquiv e handleBox) h.continuousOn h.isOpenEmbedding.isOpenMap hbox
  refine ⟨E, rfl, rfl, h.contMDiffOn, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (map_nhds_and_contMDiffAt_invFunOn hbox h.contMDiffOn h.injOn hp
    (h.bijective p hp)).2.contMDiffWithinAt

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- On the edge of the filling in the chart the sign is that of the height along the axis. -/
theorem sign_of_mem_edge (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) (hK : handleHeight τ p = 0) :
    (0 < Q.sign (e p) ↔ 0 < p.2) ∧ Q.sign (e p) ≠ 0 := by
  rcases lt_or_ge ‖p.1‖ 1 with h1 | h1
  · exact h.sign_cap p hp h1 hK
  obtain ⟨y, hy, hye⟩ := (h.mem_side p hp).2 h1
  obtain ⟨U, hU, hPU, hιe, hιs, hιd⟩ := hQ.exists_nhds
  have : Nonempty N := ⟨y⟩
  have hedge : y ∈ P.edge := (hy.eq_of_not_lt fun hpos => by
    have hO : IsOpen (U ∩ {w | 0 < P.height w}) := hU.inter P.isCompactSide.isOpen_pos
    have himg : ι '' (U ∩ {w | 0 < P.height w}) ∈ 𝓝 (ι y) := by
      rw [← (map_nhds_and_contMDiffAt_invFunOn hU hιs (injOn_iff_injective.2 hιe.injective)
        (hPU hy) (hιd y (hPU hy))).1]
      exact image_mem_map (hO.mem_nhds ⟨hPU hy, hpos⟩)
    have h0 : Q.height (e p) = 0 := (h.mem_edge_iff hp).2 hK
    have hsub : ι '' (U ∩ {w | 0 < P.height w}) ⊆ Q.side :=
      (image_mono fun w hw => (show 0 < P.height w from hw.2).le).trans hQ.subset
    have hint : e p ∈ interior Q.side := mem_interior_iff_mem_nhds.2
      (mem_of_superset (hye ▸ himg) hsub)
    rw [show interior Q.side = _ from Q.isCompactSide.interior_eq] at hint
    exact hint.ne' h0).symm
  obtain ⟨hs, hs0⟩ := hQ.sign y hedge (hye ▸ (h.mem_edge_iff hp).2 hK)
  obtain ⟨hp2, hp0⟩ := h.sign_edge p hp y hedge hye
  have hτ0 : τ p.2 = 0 := by
    have := h.isHandleProfile.nonneg _ hp.2
    rw [handleHeight] at hK
    nlinarith
  rw [← hye]
  refine ⟨hs.symm.trans hp2, fun hz => ?_⟩
  have := h.isHandleProfile.one_lt p.2 (by rw [hp0.1 (hs0.2 hz)]; norm_num)
  linarith

/-- The core slides, keeping the filling, onto a curve outside the handle that turns about the
filled suture. -/
theorem exists_slide (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q) {T : ℝ}
    (hT : T ∈ Ioo (1 : ℝ) 2) (hflat : ∀ t ∈ Ioo (-2 : ℝ) 2, T ≤ |t| → τ t = 0) :
    ∃ (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (l u : ℝ) (σ σ' : ℝ → ℝ),
      (∀ y, (0 < Q.height (Φ y) ↔ 0 < Q.height y) ∧ (Q.height (Φ y) = 0 ↔ Q.height y = 0)) ∧
      (∀ y ∈ Q.edge, (0 < Q.sign (Φ y) ↔ 0 < Q.sign y) ∧ (Q.sign (Φ y) = 0 ↔ Q.sign y = 0)) ∧
      l ∈ Ioo (-2 : ℝ) (-1) ∧ u ∈ Ioo (1 : ℝ) 2 ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight τ (0, t) ↔ t ∈ Icc l u) ∧
      (∀ t, HasDerivAt σ (σ' t) t) ∧ Continuous σ' ∧ (∀ t ∈ Icc l u, 0 < σ' t) ∧
      σ l = -T ∧ σ u = T ∧
      ∀ t ∈ Icc l u, σ t ∈ Icc (-T) T ∧ Φ (e (0, t)) = e (slideCurve T (σ t)) := by
  obtain ⟨E, hEs, hEe, hE, hE'⟩ := h.exists_partialHomeomorph
  have hτ := h.isHandleProfile
  obtain ⟨hT1, hT2⟩ := hT
  set L1 := 1 + T ^ 2 / 8
  have hL1 : L1 < 3 / 2 := by
    have : T ^ 2 < 4 := by nlinarith
    simp only [L1]; linarith
  -- the field, normalised to raise `L` at unit speed
  set L : ℂ × ℝ → ℝ := fun p => p.1.re * (1 + p.2 ^ 2 / 8)
  set X : ℂ × ℝ → ℂ × ℝ := fun p =>
    ((pushRate τ p : ℂ), 2 * p.1.re * (p.2 * pushWeight p.2))
  set XL : ℂ × ℝ → ℝ := fun p => pushRate τ p * (1 + p.2 ^ 2 / 8) +
    p.1.re * (2 * p.1.re * (p.2 * pushWeight p.2)) * (p.2 / 4)
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hpush : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.2 * pushWeight p.2 :=
    contDiff_snd.mul (contDiff_pushWeight.comp contDiff_snd)
  have hrate := contDiffOn_pushRate hτ.contDiffOn
  have hXLs : ContDiffOn ℝ ∞ XL handleBox :=
    (hrate.mul (contDiff_const.add ((contDiff_snd.pow 2).div_const 8)).contDiffOn).add
      (((hre.mul ((contDiff_const.mul hre).mul hpush)).mul
        (contDiff_snd.div_const 4)).contDiffOn)
  set R : Set (ℂ × ℝ) :=
    {p ∈ handleBox | p.1.im = 0 ∧ 0 ≤ handleHeight τ p ∧ L p ∈ Icc 0 L1}
  have hRbound : ∀ p ∈ R, p ∈ closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T := by
    rintro p ⟨hp, him, hK, hL0, hLle⟩
    have hden : 1 ≤ 1 + p.2 ^ 2 / 8 := by linarith [sq_nonneg p.2]
    have hx0 : 0 ≤ p.1.re := nonneg_of_mul_nonneg_left hL0 (by linarith)
    have hxle : p.1.re ≤ L1 := (le_mul_of_one_le_right hx0 hden).trans hLle
    have hnorm : ‖p.1‖ = p.1.re := by
      rw [← Complex.re_add_im p.1, him]
      simp [abs_of_nonneg hx0]
    refine ⟨mem_closedBall_zero_iff.2 (hnorm.trans_le (hxle.trans hL1.le)), abs_le.1 ?_⟩
    by_contra! hTt
    have hτ0 := hflat p.2 hp.2 hTt.le
    have hx1 : 1 ≤ p.1.re := by
      rw [handleHeight, hτ0, hnorm] at hK
      nlinarith
    have : T ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; nlinarith
    have : 1 + p.2 ^ 2 / 8 ≤ p.1.re * (1 + p.2 ^ 2 / 8) :=
      le_mul_of_one_le_left (by linarith) hx1
    simp only [L, L1] at hLle
    linarith
  have hbd : closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T ⊆ handleBox :=
    prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by linarith) hT2)
  have hLc : Continuous L :=
    hre.continuous.mul (continuous_const.add ((continuous_snd.pow 2).div_const 8))
  have hKc : ContinuousOn (handleHeight τ) handleBox := h.continuousOn_model
  have hRc : IsCompact R := by
    have : R = closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T ∩
        ({p | p.1.im = 0} ∩ L ⁻¹' Icc 0 L1) ∩ {p ∈ handleBox | 0 ≤ handleHeight τ p} :=
      Set.ext fun p => ⟨fun hp => ⟨⟨hRbound p hp, hp.2.1, hp.2.2.2⟩, hp.1, hp.2.2.1⟩,
        fun hp => ⟨hp.2.1, hp.1.2.1, hp.2.2, hp.1.2.2⟩⟩
    rw [this]
    have hK0 : IsCompact (closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T ∩
        {p | 0 ≤ handleHeight τ p}) := by
      refine ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_left
      exact (hKc.mono hbd).preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod isClosed_Icc) isClosed_Ici
    have hcl : IsClosed ({p : ℂ × ℝ | p.1.im = 0} ∩ L ⁻¹' Icc 0 L1) :=
      (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage hLc)
    convert hK0.inter_right hcl using 1
    exact Set.ext fun p => ⟨fun hp => ⟨⟨hp.1.1, hp.2.2⟩, hp.1.2⟩,
      fun hp => ⟨⟨hp.1.1, hp.2⟩, hbd hp.1.1, hp.1.2⟩⟩
  have hXLpos : ∀ p ∈ R, 0 < XL p := by
    rintro p ⟨hp, him, hK, hL0, -⟩
    have hx0 : 0 ≤ p.1.re := nonneg_of_mul_nonneg_left hL0 (by positivity)
    rw [show XL p = pushRate τ p * (1 + p.2 ^ 2 / 8) +
      pushWeight p.2 * (p.1.re * p.2) ^ 2 / 2 by simp only [XL]; ring]
    rcases (pushRate_nonneg hτ hp hK).eq_or_lt with h0 | h0
    · obtain ⟨-, ht, -, hn⟩ := eq_of_pushRate_eq_zero hτ hp hK h0.symm
      have : p.1.re ≠ 0 := fun hx => by
        rw [show p.1 = 0 from Complex.ext hx him, norm_zero] at hn
        exact zero_ne_one hn
      have hw := pushWeight_pos_iff.2 ht
      have : 0 < (p.1.re * p.2) ^ 2 :=
        pow_two_pos_of_ne_zero (mul_ne_zero this (fun h2 => by rw [h2, abs_zero] at ht; linarith))
      rw [← h0]
      positivity
    · exact lt_add_of_lt_of_nonneg (by positivity) (div_nonneg
        (mul_nonneg (pushWeight_nonneg _) (sq_nonneg _)) two_pos.le)
  set O := handleBox ∩ XL ⁻¹' Ioi 0
  have hO : IsOpen O := hXLs.continuousOn.isOpen_inter_preimage hbox isOpen_Ioi
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ :=
    exists_contDiff_bump hRc hO fun p hp => ⟨hp.1, hXLpos p hp⟩
  set c : ℂ × ℝ → ℝ := fun p => χ p / XL p
  have hc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact hχ.contDiffAt.div (hXLs.contDiffAt (hbox.mem_nhds hp.1)) (ne_of_gt hp.2)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 fun h' => hp (hχO h')).mono fun q hq => by
          simp [c, hq])
  have hcs : tsupport c ⊆ tsupport χ := closure_mono fun p hp h' => hp (by simp [c, h'])
  set V : ℂ × ℝ → ℂ × ℝ := fun p => c p • X p
  have hVs : tsupport V ⊆ tsupport χ := (tsupport_smul_subset_left c X).trans hcs
  have hX : ContDiffOn ℝ ∞ X handleBox :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hrate).prodMk
      ((contDiff_const.mul hre).mul hpush).contDiffOn
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact hc.contDiffAt.smul (hX.contDiffAt (hbox.mem_nhds hp.1))
    · exact (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hp (hχO (hVs h')))
  have hVsrc : tsupport V ⊆ E.source := fun p hp => hEs ▸ (hχO (hVs hp)).1
  obtain ⟨G, g, hGg, hg0, hgd, hmem, hG0, -, -, -, hkeep, hsign⟩ :=
    exists_chartFieldFlow E hE hE' hV (hχc.of_isClosed_subset isClosed_closure hVs) hVsrc
  have hdK : ∀ p ∈ handleBox, fderiv ℝ (handleHeight τ) p (V p) =
      c p * (2 * p.1.re) * handleHeight τ p := fun p hp => by
    rw [(hasFDerivAt_handleHeight hτ.contDiffOn hp).fderiv]
    simp [V, X, pushRate, Complex.inner, handleHeight, -Complex.ofReal_pow]
    ring
  have hKd : DifferentiableOn ℝ (handleHeight τ) E.source := fun p hp =>
    (hasFDerivAt_handleHeight hτ.contDiffOn (hEs ▸ hp)).differentiableAt.differentiableWithinAt
  have hsgnK : ∀ p ∈ E.source, (0 < Q.height (E p) ↔ 0 < handleHeight τ p) ∧
      (Q.height (E p) = 0 ↔ handleHeight τ p = 0) := fun p hp => by
    rw [hEe]
    exact ⟨h.height_pos_iff (hEs ▸ hp), h.mem_edge_iff (hEs ▸ hp)⟩
  have hheight := hkeep Q.height (handleHeight τ) (fun p => c p * (2 * p.1.re)) hKd
    (hc.continuous.mul (continuous_const.mul hre.continuous)).continuousOn hsgnK
    fun p hp => hdK p (hEs ▸ hVsrc hp)
  have hedge := hsign Q.sign Q.edge Q.continuous_sign (fun t y hy => (hheight t y).2.2 hy)
    (by
      rintro _ ⟨p, hp, rfl⟩ hpe
      rw [hEe] at hpe ⊢
      have hpb : p ∈ handleBox := hEs ▸ hVsrc hp
      exact (h.sign_of_mem_edge hQ hpb ((h.mem_edge_iff hpb).1 hpe)).2)
  -- the axis
  obtain ⟨bot, top, -, -, hlev⟩ := h.exists_levels
  obtain ⟨hbot, htop, hb0, ht0, hmid, hout⟩ := hlev 0 (mem_closedBall_self zero_le_one)
  set l := bot 0
  set u := top 0
  have haxis : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight τ (0, t) ↔ t ∈ Icc l u := fun t ht => by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · by_contra hne
      rw [mem_Icc, not_and_or, not_le, not_le] at hne
      exact ((hout t ht hne).1 (by simp)).not_ge h'
    · rcases h'.1.eq_or_lt with h'' | h''
      · exact h'' ▸ hb0.ge
      rcases h'.2.eq_or_lt with h''' | h'''
      · exact h'''.symm ▸ ht0.ge
      exact (hmid t ⟨h'', h'''⟩).le
  set σ : ℝ → ℝ := fun t => (g L1 ((0 : ℂ), t)).2
  set σ' : ℝ → ℝ := fun t => (fderiv ℝ (g L1) ((0 : ℂ), t) (0, 1)).2
  have hgs : ContDiff ℝ ∞ (g L1) := contMDiff_iff_contDiff.1 (g L1).contMDiff
  have hcomp : ∀ t, HasDerivAt (fun s => g L1 ((0 : ℂ), s))
      (fderiv ℝ (g L1) ((0 : ℂ), t) (0, 1)) t := fun t =>
    ((hgs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℂ)).prodMk (hasDerivAt_id t))
  have hσd : ∀ t, HasDerivAt σ (σ' t) t := fun t =>
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp_hasDerivAt t (hcomp t)
  have hσ'c : Continuous σ' :=
    continuous_snd.comp (((hgs.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  -- along the core `L` is the time
  have htraj : ∀ t ∈ Icc l u, ∀ s ∈ Icc 0 L1,
      g s ((0 : ℂ), t) ∈ R ∧ L (g s ((0 : ℂ), t)) = s := by
    intro t ht
    have htI : t ∈ Ioo (-2 : ℝ) 2 := ⟨hbot.1.trans_le ht.1, ht.2.trans_lt htop.2⟩
    have hp0 : ((0 : ℂ), t) ∈ handleBox := ⟨mem_ball_self two_pos, htI⟩
    set w := fun s => g s ((0 : ℂ), t)
    have hwsrc : ∀ s, w s ∈ handleBox := fun s => hEs ▸ (hGg s _ (hEs.symm ▸ hp0)).1
    have hwd : ∀ s, HasDerivAt w (V (w s)) s := hgd _
    have hwc : Continuous w := continuous_iff_continuousAt.2 fun s => (hwd s).continuousAt
    have him : ∀ s, (w s).1.im = 0 := fun s => by
      have hd : ∀ r, HasDerivAt (fun r => (w r).1.im) 0 r := fun r =>
        ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt r
          (hwd r)).congr_deriv (by simp [V, X])
      simpa [w, hg0] using
        is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
    have hwK : ∀ s, 0 ≤ handleHeight τ (w s) := fun s => by
      have h1 := hheight s (E ((0 : ℂ), t))
      rw [(hGg s _ (hEs.symm ▸ hp0)).2, hEe, h.height_pos_iff (hwsrc s),
        show Q.height (e (w s)) = 0 ↔ _ from h.mem_edge_iff (hwsrc s), h.height_pos_iff hp0,
        show Q.height (e (0, t)) = 0 ↔ _ from h.mem_edge_iff hp0] at h1
      rcases ((haxis t htI).2 ht).eq_or_lt with h0 | h0
      · exact (h1.2.2 h0.symm).ge
      · exact (h1.1.2 h0).le
    have hR : ∀ s, L (w s) ∈ Icc 0 L1 → w s ∈ R := fun s hs => ⟨hwsrc s, him s, hwK s, hs⟩
    suffices hsub : Icc 0 L1 ⊆ {s | L (w s) = s} from fun s hs =>
      ⟨hR s ((show L (w s) = s from hsub hs).symm ▸ hs), hsub hs⟩
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_eq (hLc.comp hwc) continuous_id).inter isClosed_Icc)
      (by simp [w, hg0, L]) fun s hs => ?_
    have hws : w s ∈ R :=
      hR s (by rw [show L (w s) = s from hs.1]; exact Ico_subset_Icc_self hs.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hwc.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hχ1 _ hws))
    have hLd : ∀ r, dist r s < δ → HasDerivAt (fun r => L (w r)) 1 r := fun r hr => by
      have h1 : χ (w r) = 1 := hball hr
      have hwO : w r ∈ O := hχO (subset_tsupport χ (by simp [h1]))
      have hd1 := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt r
        (hwd r)
      have hd2 := (((hasFDerivAt_snd.comp_hasDerivAt r (hwd r)).fun_pow 2).div_const 8).const_add 1
      refine (hd1.mul hd2).congr_deriv ?_
      have hne : XL (w r) ≠ 0 := ne_of_gt hwO.2
      simp [V, X, c, h1]
      field_simp
      simp [XL]
      ring
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s hδ)] with r hr
    have hin : ∀ q ∈ Icc s r, dist q s < δ := fun q hq => by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hq.1, hq.2, hr.2]
    have := constant_of_has_deriv_right_zero (f := fun q => L (w q) - q)
      ((hLc.comp hwc).sub continuous_id).continuousOn
      (fun q hq => (((hLd q (hin q (Ico_subset_Icc_self hq))).sub
        (hasDerivAt_id q)).congr_deriv (sub_self 1)).hasDerivWithinAt)
      r (right_mem_Icc.2 hr.1.le)
    simp only [show L (w s) = s from hs.1, sub_self] at this
    exact sub_eq_zero.1 this
  have hL1' : (0 : ℝ) ≤ L1 := by positivity
  have hcurve : ∀ t ∈ Icc l u,
      σ t ∈ Icc (-T) T ∧ g L1 ((0 : ℂ), t) = slideCurve T (σ t) := fun t ht => by
    obtain ⟨hR, hL⟩ := htraj t ht L1 (right_mem_Icc.2 hL1')
    refine ⟨(hRbound _ hR).2, Prod.ext (Complex.ext ?_ ?_) rfl⟩
    · simp only [slideCurve, Complex.ofReal_re]
      rw [eq_div_iff (by positivity)]
      exact hL
    · simp only [slideCurve, Complex.ofReal_im]
      exact hR.2.1
  -- the ends
  have hend : ∀ t ∈ Icc l u, handleHeight τ (0, t) = 0 → |σ t| = T := fun t ht h0 => by
    have htI : t ∈ Ioo (-2 : ℝ) 2 := ⟨hbot.1.trans_le ht.1, ht.2.trans_lt htop.2⟩
    have hp0 : ((0 : ℂ), t) ∈ handleBox := ⟨mem_ball_self two_pos, htI⟩
    obtain ⟨hσI, hcur⟩ := hcurve t ht
    have hbox' : slideCurve T (σ t) ∈ handleBox :=
      hcur ▸ hEs ▸ (hGg L1 _ (hEs.symm ▸ hp0)).1
    have hK : handleHeight τ (slideCurve T (σ t)) = 0 := by
      have h1 := (hheight L1 (E ((0 : ℂ), t))).2
      rw [(hGg L1 _ (hEs.symm ▸ hp0)).2, hcur, hEe,
        show Q.height (e (slideCurve T (σ t))) = 0 ↔ _ from h.mem_edge_iff hbox',
        show Q.height (e (0, t)) = 0 ↔ _ from h.mem_edge_iff hp0] at h1
      exact h1.2 h0
    refine le_antisymm (abs_le.2 hσI) ?_
    by_contra! hlt
    have hsq : σ t ^ 2 < T ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos (show 0 < T by linarith)])
    have hx : 1 < (1 + T ^ 2 / 8) / (1 + σ t ^ 2 / 8) := by
      rw [one_lt_div (by positivity)]; linarith
    have hτn := hτ.nonneg _ hbox'.2
    simp only [handleHeight, slideCurve, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hK hτn
    nlinarith
  have hlu : l < u := by linarith [hbot.2, htop.1]
  have hσsgn : ∀ t ∈ Icc l u, (0 < σ t ↔ 0 < t) ∧ (σ t = 0 ↔ t = 0) := fun t _ => by
    have := sign_eq_of_hasDerivAt_mul (u := fun s => (g s ((0 : ℂ), t)).2)
      (a := fun s => c (g s ((0 : ℂ), t)) * (2 * (g s ((0 : ℂ), t)).1.re) *
        pushWeight (g s ((0 : ℂ), t)).2)
      (by
        have hw : Continuous fun s => g s ((0 : ℂ), t) :=
          continuous_iff_continuousAt.2 fun s => (hgd _ s).continuousAt
        exact ((hc.continuous.comp hw).mul (continuous_const.mul (hre.continuous.comp hw))).mul
          (contDiff_pushWeight.continuous.comp (continuous_snd.comp hw)))
      (fun s => (hasFDerivAt_snd.comp_hasDerivAt s (hgd _ s)).congr_deriv (by
        simp [V, X]; ring)) L1
    simpa [hg0, σ] using this
  have hσl : σ l = -T := by
    rcases (abs_eq (show 0 ≤ T by linarith)).1 (hend l (left_mem_Icc.2 hlu.le) hb0) with h' | h'
    · linarith [(hσsgn l (left_mem_Icc.2 hlu.le)).1.1 (h' ▸ show 0 < T by linarith), hbot.2]
    · exact h'
  have hσu : σ u = T := by
    rcases (abs_eq (show 0 ≤ T by linarith)).1 (hend u (right_mem_Icc.2 hlu.le) ht0) with h' | h'
    · exact h'
    · linarith [(hσsgn u (right_mem_Icc.2 hlu.le)).1.2 (by linarith [htop.1])]
  -- the slide does not stop
  have hne : ∀ t ∈ Icc l u, σ' t ≠ 0 := fun t ht h0 => by
    set F : ℝ → ℂ × ℝ := fun s => slideCurve T s
    have hF : DifferentiableAt ℝ F (σ t) :=
      (Complex.ofRealCLM.differentiableAt.comp _ ((differentiableAt_const _).div
        (((differentiableAt_id.fun_pow 2).div_const 8).const_add 1) (by positivity))).prodMk
        differentiableAt_id
    have h1 : HasDerivWithinAt (fun s => g L1 ((0 : ℂ), s)) (σ' t • deriv F (σ t)) (Icc l u) t :=
      ((hF.hasDerivAt.scomp t (hσd t)).hasDerivWithinAt).congr_of_mem
        (fun s hs => (hcurve s hs).2) ht
    have h2 := (uniqueDiffOn_Icc hlu t ht).eq_deriv _ (hcomp t).hasDerivWithinAt h1
    rw [h0, zero_smul] at h2
    have hinv : (fderiv ℝ (g L1).symm (g L1 ((0 : ℂ), t))).comp
        (fderiv ℝ (g L1) ((0 : ℂ), t)) = ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
      rw [← fderiv_comp _ (((contMDiff_iff_contDiff.1 (g L1).symm.contMDiff).differentiable
        (by simp)) _) ((hgs.differentiable (by simp)) _),
        show ((g L1).symm : ℂ × ℝ → ℂ × ℝ) ∘ g L1 = id from funext (g L1).symm_apply_apply,
        fderiv_id]
    have := DFunLike.congr_fun hinv ((0 : ℂ), (1 : ℝ))
    simp [h2, Prod.ext_iff] at this
  have hσmono : ∀ t ∈ Icc l u, 0 < σ' t := by
    by_contra! hneg
    obtain ⟨t₁, ht₁, h₁⟩ := hneg
    obtain ⟨t₂, ht₂, h₂⟩ :=
      exists_hasDerivAt_eq_slope σ σ' hlu
        (fun s _ => (hσd s).continuousAt.continuousWithinAt) fun s _ => hσd s
    have h2pos : 0 < σ' t₂ := by
      rw [h₂, hσl, hσu]; exact div_pos (by linarith) (sub_pos.2 hlu)
    obtain ⟨t₃, ht₃, h₃⟩ := isPreconnected_Icc.intermediate_value ht₁ (Ioo_subset_Icc_self ht₂)
      hσ'c.continuousOn ⟨h₁, h2pos.le⟩
    exact hne t₃ ht₃ h₃
  refine ⟨G L1, l, u, σ, σ', hheight L1, hedge L1, hbot, htop, haxis, hσd, hσ'c, hσmono, hσl,
    hσu, fun t ht => ⟨(hcurve t ht).1, ?_⟩⟩
  have hp0 : ((0 : ℂ), t) ∈ E.source := by
    rw [hEs]; exact ⟨mem_ball_self two_pos, hbot.1.trans_le ht.1, ht.2.trans_lt htop.2⟩
  rw [← hEe, (hGg L1 _ hp0).2, (hcurve t ht).2]

end IsHandleChart

end Canon.Sutured

end

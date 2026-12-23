import Canon.Other.Proofs.Lemmas.Analysis.PlaneDet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Green's formula for a circle-valued map on the half-plane

For a map `(a, b)` from a relatively open part of the closed upper half-plane to the unit circle,
the form `a db - b da` is closed, so the integral of `dr ∧ (a db - b da)` is, for a compactly
supported weight `r`, the integral of `r (a b' - b a')` along the edge.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Canon.HalfPlaneGreen

/-- The coefficient of `dr ∧ (a db - b da)` with derivatives taken within `s`. -/
def circleBracket (s : Set (ℝ × ℝ)) (a b r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p * (fderivWithin ℝ r s p (1, 0) * fderivWithin ℝ b s p (0, 1) -
      fderivWithin ℝ r s p (0, 1) * fderivWithin ℝ b s p (1, 0)) -
    b p * (fderivWithin ℝ r s p (1, 0) * fderivWithin ℝ a s p (0, 1) -
      fderivWithin ℝ r s p (0, 1) * fderivWithin ℝ a s p (1, 0))

/-- The form `r (a db - b da)` evaluated on the vector `e`. -/
def circleForm (s : Set (ℝ × ℝ)) (a b r : ℝ × ℝ → ℝ) (e p : ℝ × ℝ) : ℝ :=
  r p * (a p * fderivWithin ℝ b s p e - b p * fderivWithin ℝ a s p e)

lemma clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  simp

/-- The bracket changes under a map by the determinant of its derivative. -/
theorem circleBracket_univ_comp {Ψ : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ}
    {a b r : ℝ × ℝ → ℝ} (hΨ : HasFDerivAt Ψ L p) (ha : DifferentiableAt ℝ a (Ψ p))
    (hb : DifferentiableAt ℝ b (Ψ p)) (hr : DifferentiableAt ℝ r (Ψ p)) :
    circleBracket univ (a ∘ Ψ) (b ∘ Ψ) (r ∘ Ψ) p = L.det * circleBracket univ a b r (Ψ p) := by
  have key : ∀ {u : ℝ × ℝ → ℝ}, DifferentiableAt ℝ u (Ψ p) → ∀ e,
      fderiv ℝ (u ∘ Ψ) p e = (L e).1 * fderiv ℝ u (Ψ p) (1, 0) +
        (L e).2 * fderiv ℝ u (Ψ p) (0, 1) := fun hu e => by
    rw [(hu.hasFDerivAt.comp p hΨ).fderiv, ContinuousLinearMap.comp_apply, clm_apply_pair]
  simp only [circleBracket, fderivWithin_univ, key ha, key hb, key hr, det_prod_eq,
    Function.comp_apply]
  ring

lemma circleBracket_congr_nhds {s : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hs : s ∈ 𝓝 p)
    (a b r : ℝ × ℝ → ℝ) : circleBracket s a b r p = circleBracket univ a b r p := by
  simp only [circleBracket, fderivWithin_of_mem_nhds hs, fderivWithin_univ]

/-- Where the weight vanishes near a point, so does the bracket. -/
lemma circleBracket_eq_zero {s : Set (ℝ × ℝ)} {a b r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : r =ᶠ[𝓝[s] p] 0) (hp : r p = 0) : circleBracket s a b r p = 0 := by
  simp [circleBracket, h.fderivWithin_eq (by simpa using hp)]

section HalfPlane

variable {T K : Set (ℝ × ℝ)} {a b r c : ℝ × ℝ → ℝ}

/-- A function continuous on a relatively open part of the half-plane and zero there off a
compact subset extends by zero. -/
lemma continuousOn_indicator_of_eq_zero (hT : ∀ p ∈ T, T ∈ 𝓝[{q | 0 ≤ q.2}] p) (hK : IsCompact K)
    (hKT : K ⊆ T) {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ T) (h0 : ∀ p ∈ T, p ∉ K → φ p = 0) :
    ContinuousOn (T.indicator φ) {q | 0 ≤ q.2} := by
  intro p _
  by_cases hpT : p ∈ T
  · refine ((hφ p hpT).mono_of_mem_nhdsWithin (hT p hpT)).congr_of_eventuallyEq ?_
      (indicator_of_mem hpT _)
    filter_upwards [hT p hpT] with q hq using indicator_of_mem hq _
  · have hpK : p ∉ K := fun h => hpT (hKT h)
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (indicator_of_notMem hpT _)
    filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hpK)] with q hq
    by_cases hqT : q ∈ T
    · rw [indicator_of_mem hqT, h0 q hqT hq]
    · rw [indicator_of_notMem hqT]

lemma mem_nhds_of_pos (hT : ∀ p ∈ T, T ∈ 𝓝[{q | 0 ≤ q.2}] p) {p : ℝ × ℝ} (hp : p ∈ T)
    (hp0 : 0 < p.2) : T ∈ 𝓝 p := by
  have h : {q : ℝ × ℝ | 0 ≤ q.2} ∈ 𝓝 p :=
    mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds hp0)
      fun q hq => le_of_lt (show 0 < q.2 from hq)
  simpa [nhdsWithin_eq_nhds.2 h] using hT p hp

lemma isOpen_inter_pos (hT : ∀ p ∈ T, T ∈ 𝓝[{q | 0 ≤ q.2}] p) :
    IsOpen (T ∩ {q : ℝ × ℝ | 0 < q.2}) :=
  isOpen_iff_mem_nhds.2 fun _ hp => inter_mem (mem_nhds_of_pos hT hp.1 hp.2)
    ((isOpen_lt continuous_const continuous_snd).mem_nhds hp.2)

lemma continuousOn_circleBracket (hTu : UniqueDiffOn ℝ T) (ha : ContDiffOn ℝ ∞ a T)
    (hb : ContDiffOn ℝ ∞ b T) (hr : ContDiffOn ℝ ∞ r T) :
    ContinuousOn (circleBracket T a b r) T := by
  have h : ∀ {u : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ u T → ∀ e,
      ContinuousOn (fun p => fderivWithin ℝ u T p e) T := fun hu e =>
    (hu.continuousOn_fderivWithin hTu (by simp)).clm_apply continuousOn_const
  exact (ha.continuousOn.mul (((h hr _).mul (h hb _)).sub ((h hr _).mul (h hb _)))).sub
    (hb.continuousOn.mul (((h hr _).mul (h ha _)).sub ((h hr _).mul (h ha _))))

lemma circleBracket_eq_zero_of_notMem (hK : IsCompact K) (h0 : ∀ p ∈ T, p ∉ K → r p = 0)
    {p : ℝ × ℝ} (hp : p ∈ T) (hpK : p ∉ K) : circleBracket T a b r p = 0 := by
  refine circleBracket_eq_zero ?_ (h0 p hp hpK)
  filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hpK),
    self_mem_nhdsWithin] with q hq hqT using h0 q hqT hq

/-- The bracket times a continuous factor is integrable over the open part of the half-plane. -/
theorem integrableOn_mul_circleBracket (hT : ∀ p ∈ T, T ∈ 𝓝[{q | 0 ≤ q.2}] p)
    (hTu : UniqueDiffOn ℝ T) (hK : IsCompact K) (hKT : K ⊆ T) (ha : ContDiffOn ℝ ∞ a T)
    (hb : ContDiffOn ℝ ∞ b T) (hr : ContDiffOn ℝ ∞ r T) (hc : ContinuousOn c T)
    (h0 : ∀ p ∈ T, p ∉ K → r p = 0) :
    IntegrableOn (fun p => c p * circleBracket univ a b r p) (T ∩ {q | 0 < q.2}) := by
  have hcK : IntegrableOn (fun p => c p * circleBracket T a b r p) K :=
    ((hc.mul (continuousOn_circleBracket hTu ha hb hr)).mono hKT).integrableOn_compact hK
  have hO := isOpen_inter_pos hT
  have h1 : IntegrableOn (fun p => c p * circleBracket T a b r p) (T ∩ {q | 0 < q.2}) :=
    hcK.of_forall_sdiff_eq_zero hO.measurableSet fun p hp => by
      rw [circleBracket_eq_zero_of_notMem hK h0 hp.1.1 hp.2, mul_zero]
  exact h1.congr_fun (fun p hp =>
    congrArg (c p * ·) (circleBracket_congr_nhds (mem_nhds_of_pos hT hp.1 hp.2) a b r))
    hO.measurableSet

/-- **Green's formula** for `r (a db - b da)`, with `(a, b)` on the unit circle. -/
theorem integral_circleBracket (hT : ∀ p ∈ T, T ∈ 𝓝[{q | 0 ≤ q.2}] p)
    (hTu : UniqueDiffOn ℝ T) (hK : IsCompact K) (hKT : K ⊆ T) (ha : ContDiffOn ℝ ∞ a T)
    (hb : ContDiffOn ℝ ∞ b T) (hr : ContDiffOn ℝ ∞ r T) (h0 : ∀ p ∈ T, p ∉ K → r p = 0)
    (hab : ∀ p ∈ T, a p ^ 2 + b p ^ 2 = 1) {R : ℝ}
    (hR : K ⊆ Ioo (-R) R ×ˢ Iio R) (hR0 : 0 < R) :
    ∫ p in T ∩ {q | 0 < q.2}, circleBracket univ a b r p =
      ∫ t in (-R)..R, T.indicator (circleForm T a b r (1, 0)) (t, 0) := by
  have hHs : ∀ {s : Set (ℝ × ℝ)}, s ⊆ Icc (-R, 0) (R, R) → s ⊆ {q | 0 ≤ q.2} :=
    fun hs q hq => (hs hq).1.2
  have hφ : ∀ e, ContinuousOn (circleForm T a b r e) T := fun e =>
    hr.continuousOn.mul
      ((ha.continuousOn.mul
          ((hb.continuousOn_fderivWithin hTu (by simp)).clm_apply continuousOn_const)).sub
        (hb.continuousOn.mul
          ((ha.continuousOn_fderivWithin hTu (by simp)).clm_apply continuousOn_const)))
  have hφ0 : ∀ e, ∀ p ∈ T, p ∉ K → circleForm T a b r e p = 0 := fun e p hp hpK => by
    simp [circleForm, h0 p hp hpK]
  let f : ℝ × ℝ → ℝ := T.indicator (circleForm T a b r (0, 1))
  let g : ℝ × ℝ → ℝ := fun p => -T.indicator (circleForm T a b r (1, 0)) p
  let B : ℝ × ℝ → ℝ := T.indicator (circleBracket T a b r)
  have hBc : ContinuousOn B {q | 0 ≤ q.2} := continuousOn_indicator_of_eq_zero hT hK hKT
    (continuousOn_circleBracket hTu ha hb hr) fun p hp hpK =>
      circleBracket_eq_zero_of_notMem hK h0 hp hpK
  have hout : ∀ e, ∀ p ∉ K, T.indicator (circleForm T a b r e) p = 0 := fun e p hpK => by
    by_cases hp : p ∈ T
    · rw [indicator_of_mem hp, hφ0 e p hp hpK]
    · rw [indicator_of_notMem hp]
  have hO := isOpen_inter_pos hT
  -- the divergence at interior points
  have hdiv : ∀ p : ℝ × ℝ, 0 < p.2 → DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ g p ∧
      fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = B p := by
    intro p hp
    by_cases hpT : p ∈ T
    · have hn : T ∩ {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p := hO.mem_nhds ⟨hpT, hp⟩
      have hTn : T ∈ 𝓝 p := mem_of_superset hn inter_subset_left
      have da := ((ha.contDiffAt hTn).of_le (m := 2) (WithTop.coe_le_coe.2 le_top))
      have db := ((hb.contDiffAt hTn).of_le (m := 2) (WithTop.coe_le_coe.2 le_top))
      have dr := ((hr.contDiffAt hTn).of_le (m := 2) (WithTop.coe_le_coe.2 le_top))
      let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun e q =>
        r q * (a q * fderiv ℝ b q e - b q * fderiv ℝ a q e)
      have hF : ∀ e, T.indicator (circleForm T a b r e) =ᶠ[𝓝 p] F e := fun e => by
        filter_upwards [hn] with q hq
        rw [indicator_of_mem hq.1, circleForm,
          fderivWithin_of_mem_nhds (mem_nhds_of_pos hT hq.1 hq.2),
          fderivWithin_of_mem_nhds (mem_nhds_of_pos hT hq.1 hq.2)]
      have dd : ∀ {u : ℝ × ℝ → ℝ}, ContDiffAt ℝ 2 u p → ∀ e,
          HasFDerivAt (fun q => fderiv ℝ u q e)
            ((fderiv ℝ (fderiv ℝ u) p).flip e) p := fun hu e => by
        have h :=
          ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        exact (h.clm_apply (hasFDerivAt_const e p)).congr_fderiv (by simp)
      have hFd : ∀ e, HasFDerivAt (F e) _ p := fun e =>
        (dr.differentiableAt two_ne_zero).hasFDerivAt.mul
          (((da.differentiableAt two_ne_zero).hasFDerivAt.mul (dd db e)).sub
            ((db.differentiableAt two_ne_zero).hasFDerivAt.mul (dd da e)))
      have df : HasFDerivAt f _ p := (hFd (0, 1)).congr_of_eventuallyEq (hF _)
      have dg : HasFDerivAt g _ p :=
        (hFd (1, 0)).neg.congr_of_eventuallyEq ((hF (1, 0)).fun_comp Neg.neg)
      refine ⟨df.differentiableAt, dg.differentiableAt, ?_⟩
      rw [df.fderiv, dg.fderiv,
        show B p = circleBracket univ a b r p from
          (indicator_of_mem hpT _).trans (circleBracket_congr_nhds hTn a b r)]
      simp only [circleBracket, fderivWithin_univ, add_apply,
        neg_apply, sub_apply,
        smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      have sa := (da.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
      have sb := (db.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
      have hsum : ∀ e, a p * fderiv ℝ a p e + b p * fderiv ℝ b p e = 0 := fun e => by
        have h := ((da.differentiableAt two_ne_zero).hasFDerivAt.pow 2).add
          ((db.differentiableAt two_ne_zero).hasFDerivAt.pow 2)
        have h1 := h.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq
          (mem_of_superset hTn fun q hq => hab q hq))
        have h2 := DFunLike.congr_fun h1 e
        simp at h2
        linarith
      have hp1 := hab p hpT
      -- `a db ∧` and `b da ∧` vanish on the circle
      have hJ : fderiv ℝ a p (1, 0) * fderiv ℝ b p (0, 1) -
          fderiv ℝ a p (0, 1) * fderiv ℝ b p (1, 0) = 0 := by
        linear_combination -(fderiv ℝ a p (1, 0) * fderiv ℝ b p (0, 1) -
          fderiv ℝ a p (0, 1) * fderiv ℝ b p (1, 0)) * hp1 +
          (a p * fderiv ℝ b p (0, 1) - b p * fderiv ℝ a p (0, 1)) * hsum (1, 0) -
          (a p * fderiv ℝ b p (1, 0) - b p * fderiv ℝ a p (1, 0)) * hsum (0, 1)
      linear_combination 2 * r p * hJ + r p * a p * sb - r p * b p * sa
    · have hpK : p ∉ K := fun h => hpT (hKT h)
      have hz : ∀ e, T.indicator (circleForm T a b r e) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := fun e =>
        mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hpK) (hout e)
      have df : HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hz _)
      have dg : HasFDerivAt g (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
          (by filter_upwards [hz (1, 0)] with q hq; simp [g, hq])
      refine ⟨df.differentiableAt, dg.differentiableAt, ?_⟩
      simp [df.fderiv, dg.fderiv, B, indicator_of_notMem hpT]
  have hle : ((-R, 0) : ℝ × ℝ) ≤ (R, R) := ⟨by dsimp; linarith, hR0.le⟩
  have hIcc : Icc ((-R, 0) : ℝ × ℝ) (R, R) =ᵐ[volume] Ioo (-R) R ×ˢ Ioo 0 R := by
    rw [Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  have heq : EqOn (fun p => fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1)) B
      (Ioo (-R) R ×ˢ Ioo 0 R) := fun p hp => (hdiv p hp.2.1).2.2
  have hBi : IntegrableOn B (Icc ((-R, 0) : ℝ × ℝ) (R, R)) :=
    (hBc.mono (hHs subset_rfl)).integrableOn_compact isCompact_Icc
  have hmeas : MeasurableSet (Ioo (-R) R ×ˢ Ioo 0 R) := measurableSet_Ioo.prod measurableSet_Ioo
  have hi : IntegrableOn (fun p => fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1))
      (Icc ((-R, 0) : ℝ × ℝ) (R, R)) :=
    ((hBi.congr_set_ae hIcc.symm).congr_fun heq.symm hmeas).congr_set_ae hIcc
  have hcf : ∀ e, ContinuousOn (T.indicator (circleForm T a b r e)) {q | 0 ≤ q.2} := fun e =>
    continuousOn_indicator_of_eq_zero hT hK hKT (hφ e) (hφ0 e)
  have hdt := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    (-R, 0) (R, R) hle ((hcf _).mono (hHs subset_rfl)) ((hcf _).neg.mono (hHs subset_rfl))
    (fun p hp => (hdiv p hp.2.1).1.hasFDerivAt) (fun p hp => (hdiv p hp.2.1).2.1.hasFDerivAt) hi
  have hbd : ∀ e : ℝ × ℝ, (∀ x, T.indicator (circleForm T a b r e) (x, R) = 0) ∧
      (∀ y, T.indicator (circleForm T a b r e) (R, y) = 0) ∧
      ∀ y, T.indicator (circleForm T a b r e) (-R, y) = 0 := fun e =>
    ⟨fun x => hout e _ fun h => lt_irrefl R (hR h).2,
      fun y => hout e _ fun h => lt_irrefl R (hR h).1.2,
      fun y => hout e _ fun h => lt_irrefl (-R) (hR h).1.1⟩
  simp only [g, f, (hbd _).1, (hbd _).2.1, (hbd _).2.2, intervalIntegral.integral_neg,
    intervalIntegral.integral_zero, neg_zero, zero_sub, add_zero, sub_zero, neg_neg] at hdt
  rw [← hdt, setIntegral_congr_set hIcc, setIntegral_congr_fun hmeas heq]
  have e1 : ∫ p in T ∩ {q | 0 < q.2}, circleBracket univ a b r p =
      ∫ p in T ∩ {q | 0 < q.2}, B p := setIntegral_congr_fun hO.measurableSet fun p hp =>
    ((indicator_of_mem hp.1 _).trans
      (circleBracket_congr_nhds (mem_nhds_of_pos hT hp.1 hp.2) a b r)).symm
  rw [e1]
  have hB0 : ∀ p, p ∉ T ∨ p ∉ K → B p = 0 := fun p h => by
    by_cases hp : p ∈ T
    · rw [show B p = _ from indicator_of_mem hp _,
        circleBracket_eq_zero_of_notMem hK h0 hp (h.resolve_left fun h' => h' hp)]
    · exact indicator_of_notMem hp _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (s := T ∩ {q : ℝ × ℝ | 0 < q.2} ∩ Ioo (-R) R ×ˢ Ioo 0 R) hO.measurableSet
      inter_subset_left fun p hp => hB0 p (Or.inr fun hk =>
        hp.2 ⟨hp.1, (hR hk).1, hp.1.2, (hR hk).2⟩),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (s := T ∩ {q : ℝ × ℝ | 0 < q.2} ∩ Ioo (-R) R ×ˢ Ioo 0 R) hmeas inter_subset_right
      fun p hp => hB0 p (Or.inl fun ht => hp.2 ⟨⟨ht, hp.1.2.1⟩, hp.1⟩)]

end HalfPlane

end Canon.HalfPlaneGreen

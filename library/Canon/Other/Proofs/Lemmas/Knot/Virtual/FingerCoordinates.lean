import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerMove
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Coordinates from the line `x = 0` to a curve across a segment

When a curve crosses a horizontal segment from the line `x = 0` upwards at the end of the segment,
a thin box round the segment has coordinates in which the line is `x = 0` and the curve is
`x = 1`, with proportional parameters.

## Main results

* `Canon.exists_fingerCoordinates`.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- A strictly increasing smooth map of the line that fixes zero and one and has values within `δ`
of the unit interval. -/
theorem exists_strictMono_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ StrictMono χ ∧ (∀ x, 0 < deriv χ x) ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
      ∀ x, χ x ∈ Ioo (-δ) (1 + δ) := by
  have hq : π / 2 / (1 + 2 * δ) < π / 2 :=
    div_lt_self (by positivity) (by linarith)
  obtain ⟨N, hN, hN'⟩ := (((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).eventually
    (lt_mem_nhds hq)).and (eventually_gt_atTop (0 : ℝ))).exists
  have ha : 0 < arctan N := lt_trans (by positivity) hN
  set χ : ℝ → ℝ := fun x => 1 / 2 + arctan (N * (2 * x - 1)) / (2 * arctan N)
  have hd : ∀ x, HasDerivAt χ
      (1 / (1 + (N * (2 * x - 1)) ^ 2) * (N * 2) / (2 * arctan N)) x := fun x => by
    have h₁ : HasDerivAt (fun y : ℝ => N * (2 * y - 1)) (N * 2) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul N
    exact (h₁.arctan.div_const _).const_add _
  have hpos : ∀ x, 0 < deriv χ x := fun x => by rw [(hd x).deriv]; positivity
  refine ⟨χ, contDiff_const.add ((Real.contDiff_arctan.comp (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _),
    strictMono_of_deriv_pos hpos, hpos, ?_, ?_, fun x => ?_⟩
  · simp only [χ]
    rw [show N * (2 * (0 : ℝ) - 1) = -N by ring, arctan_neg, neg_div,
      div_mul_cancel_right₀ ha.ne']
    norm_num
  · simp only [χ]
    rw [show N * (2 * (1 : ℝ) - 1) = N by ring, div_mul_cancel_right₀ ha.ne']
    norm_num
  · have h₁ := arctan_lt_pi_div_two (N * (2 * x - 1))
    have h₂ := neg_pi_div_two_lt_arctan (N * (2 * x - 1))
    have h₃ : π / 2 < arctan N * (1 + 2 * δ) := (div_lt_iff₀ (by linarith)).1 hN
    constructor
    · have : -(1 / 2 + δ) < arctan (N * (2 * x - 1)) / (2 * arctan N) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      simp only [χ]
      linarith
    · have : arctan (N * (2 * x - 1)) / (2 * arctan N) < 1 / 2 + δ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      simp only [χ]
      linarith

/-- Coordinates of a thin box round a segment from the line `x = 0` to a curve that crosses it
upwards, in which the curve is the line `x = 1`. -/
theorem exists_fingerCoordinates {c : ℝ → ℝ × ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hc : ContDiffOn ℝ ∞ c (Ioo (-τ₀) τ₀)) (hx : 0 < (c 0).1) (hd : 0 < (deriv c 0).2) :
    ∃ τ > 0, ∀ O : Set (ℝ × ℝ), IsOpen O → (∀ x ∈ Icc 0 (c 0).1, (x, (c 0).2) ∈ O) →
      ∀ ε₀ > 0, ∃ (ε : ℝ) (Θ : ℝ × ℝ → ℝ × ℝ), 0 < ε ∧ ε ≤ ε₀ ∧ ε < τ ∧
        ContDiffOn ℝ ∞ Θ fingerBox ∧ InjOn Θ fingerBox ∧ MapsTo Θ fingerBox O ∧
        (∀ z ∈ fingerBox, 0 < (fderiv ℝ Θ z (1, 0)).1 * (fderiv ℝ Θ z (0, 1)).2 -
          (fderiv ℝ Θ z (1, 0)).2 * (fderiv ℝ Θ z (0, 1)).1) ∧
        (∀ y : ℝ, |y| < 1 →
          Θ (0, y) = (0, (c 0).2 + ε * (deriv c 0).2 * y) ∧ Θ (1, y) = c (ε * y)) ∧
        (∀ z ∈ fingerBox, (Θ z).1 = 0 → z.1 = 0) ∧
        ∀ z ∈ fingerBox, ∀ t, |t| < τ → Θ z = c t → z.1 = 1 := by
  set x₀ := (c 0).1
  set y₀ := (c 0).2
  set lam := (deriv c 0).2
  set J := Ioo (-τ₀) τ₀
  have hJ : IsOpen J := isOpen_Ioo
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, hτ₀⟩
  set dom : Set (ℝ × ℝ) := univ ×ˢ J
  have hdom : IsOpen dom := isOpen_univ.prod hJ
  set M : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * (c p.2).1, (1 - p.1) * (y₀ + lam * p.2) + p.1 * (c p.2).2)
  have hc2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c p.2) dom :=
    hc.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hM : ContDiffOn ℝ ∞ M dom :=
    (contDiff_fst.contDiffOn.mul hc2.fst).prodMk (((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.add (contDiff_const.mul contDiff_snd))).contDiffOn.add
        (contDiff_fst.contDiffOn.mul hc2.snd))
  have hMd : ∀ p ∈ dom, HasFDerivAt M (fderiv ℝ M p) p := fun p hp =>
    ((hM.contDiffAt (hdom.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  -- the two partial derivatives
  have hd₁ : ∀ p ∈ dom, fderiv ℝ M p (1, 0) =
      ((c p.2).1, (c p.2).2 - (y₀ + lam * p.2)) := fun p hp => by
    have h₁ : HasDerivAt (fun s : ℝ => M (s, p.2))
        ((c p.2).1, (c p.2).2 - (y₀ + lam * p.2)) p.1 := by
      refine HasDerivAt.prodMk (f₁ := fun s : ℝ => s * (c p.2).1)
        (f₂ := fun s : ℝ => (1 - s) * (y₀ + lam * p.2) + s * (c p.2).2) ?_ ?_
      · simpa using (hasDerivAt_id p.1).mul_const (c p.2).1
      · exact ((((hasDerivAt_id p.1).const_sub 1).mul_const (y₀ + lam * p.2)).add
          ((hasDerivAt_id p.1).mul_const (c p.2).2)).congr_deriv (by ring)
    exact ((hMd p hp).comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).unique h₁
  have hcd : ∀ p ∈ dom, HasDerivAt c (deriv c p.2) p.2 := fun p hp =>
    ((hc.contDiffAt (hJ.mem_nhds hp.2)).differentiableAt (by simp)).hasDerivAt
  have hd₂ : ∀ p ∈ dom, fderiv ℝ M p (0, 1) =
      (p.1 * (deriv c p.2).1, (1 - p.1) * lam + p.1 * (deriv c p.2).2) := fun p hp => by
    have hf : HasDerivAt (fun t : ℝ => (c t).1) (deriv c p.2).1 p.2 := by
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 (hcd p hp)
    have hs : HasDerivAt (fun t : ℝ => (c t).2) (deriv c p.2).2 p.2 := by
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 (hcd p hp)
    have h₁ : HasDerivAt (fun t : ℝ => M (p.1, t))
        (p.1 * (deriv c p.2).1, (1 - p.1) * lam + p.1 * (deriv c p.2).2) p.2 := by
      refine HasDerivAt.prodMk (f₁ := fun t : ℝ => p.1 * (c t).1)
        (f₂ := fun t : ℝ => (1 - p.1) * (y₀ + lam * t) + p.1 * (c t).2) (hf.const_mul _) ?_
      exact ((((hasDerivAt_id p.2).const_mul lam).const_add y₀).const_mul (1 - p.1) |>.add
        (hs.const_mul p.1)).congr_deriv (by simp)
    exact ((hMd p hp).comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).unique h₁
  set det : ℝ × ℝ → ℝ := fun p => (fderiv ℝ M p (1, 0)).1 * (fderiv ℝ M p (0, 1)).2 -
    (fderiv ℝ M p (1, 0)).2 * (fderiv ℝ M p (0, 1)).1
  have hdet0 : ∀ s, det (s, 0) = x₀ * lam := fun s => by
    have hp : (s, (0 : ℝ)) ∈ dom := ⟨mem_univ _, h0J⟩
    simp only [det, hd₁ _ hp, hd₂ _ hp, mul_zero, add_zero, x₀, y₀, lam, sub_self, zero_mul,
      sub_zero]
    ring
  have hdetc : ContinuousOn det dom := by
    have := hM.continuousOn_fderiv_of_isOpen hdom (by simp)
    exact ((this.clm_apply continuousOn_const).fst.mul (this.clm_apply continuousOn_const).snd).sub
      ((this.clm_apply continuousOn_const).snd.mul (this.clm_apply continuousOn_const).fst)
  set seg : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {0}
  have hseg : IsCompact seg := isCompact_Icc.prod isCompact_singleton
  have hsegdom : seg ⊆ dom := fun p hp => ⟨mem_univ _, by rw [show p.2 = 0 from hp.2]; exact h0J⟩
  have hM0 : ∀ p ∈ seg, M p = (p.1 * x₀, y₀) := fun p hp => by
    simp only [M, show p.2 = 0 from hp.2, x₀, y₀]
    exact Prod.ext rfl (by ring)
  obtain ⟨W, hW, hsegW, hWinj⟩ : ∃ W, IsOpen W ∧ seg ⊆ W ∧ InjOn M W := by
    refine InjOn.exists_isOpen_superset (fun p hp q hq h => ?_) hseg
      (fun p hp => (hM.contDiffAt (hdom.mem_nhds (hsegdom hp))).continuousAt) fun p hp => ?_
    · rw [hM0 p hp, hM0 q hq] at h
      exact Prod.ext (mul_right_cancel₀ hx.ne' (congrArg Prod.fst h)) (hp.2.trans hq.2.symm)
    · refine exists_injOn_nhds_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        ((hM.contDiffAt (hdom.mem_nhds (hsegdom hp))).contMDiffAt.of_le (by simp)) ?_
      rw [mfderiv_eq_fderiv]
      have hinj : Injective (fderiv ℝ M p) := by
        refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
        have hu' : fderiv ℝ M p (u.1 • (1, 0) + u.2 • (0, 1)) = 0 := by simpa using hu
        rw [map_add, map_smul, map_smul, hd₁ p (hsegdom hp), hd₂ p (hsegdom hp)] at hu'
        simp only [show p.2 = 0 from hp.2, mul_zero, add_zero, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul, Prod.mk_eq_zero] at hu'
        obtain ⟨e₁, e₂⟩ := hu'
        simp only [y₀, lam, sub_self, mul_zero, zero_add] at e₁ e₂
        have h₂ : u.2 = 0 := by
          have : u.2 * (deriv c 0).2 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right hd.ne'
        rw [h₂, zero_mul, add_zero] at e₁
        exact Prod.ext ((mul_eq_zero.1 e₁).resolve_right hx.ne') h₂
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ M p).toLinearMap)).1 hinj⟩
  obtain ⟨τ₁, hτ₁, hW1⟩ : ∃ τ₁ > 0, ∀ t, |t| < τ₁ → ((1 : ℝ), t) ∈ W := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ((1 : ℝ), t) ∈ W :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hsegW ⟨right_mem_Icc.2 zero_le_one, rfl⟩))
    obtain ⟨τ₁, hτ₁, h⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨τ₁, hτ₁, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  refine ⟨min τ₁ τ₀, lt_min hτ₁ hτ₀, fun O hO hOseg ε₀ hε₀ => ?_⟩
  -- a neighbourhood of the segment on which all is well
  set G : Set (ℝ × ℝ) :=
    W ∩ (dom ∩ M ⁻¹' O) ∩ ((dom ∩ (fun p => (c p.2).1) ⁻¹' Ioi 0) ∩ (dom ∩ det ⁻¹' Ioi 0))
  have hG : IsOpen G :=
    (hW.inter (hM.continuousOn.isOpen_inter_preimage hdom hO)).inter
      ((hc2.continuousOn.fst.isOpen_inter_preimage hdom isOpen_Ioi).inter
        (hdetc.isOpen_inter_preimage hdom isOpen_Ioi))
  have hsegG : seg ⊆ G := fun p hp => by
    refine ⟨⟨hsegW hp, hsegdom hp, ?_⟩, ⟨hsegdom hp, ?_⟩, hsegdom hp, ?_⟩
    · rw [mem_preimage, hM0 p hp]
      exact hOseg _ ⟨mul_nonneg hp.1.1 hx.le, mul_le_of_le_one_left hx.le hp.1.2⟩
    · show 0 < (c p.2).1
      rw [show p.2 = 0 from hp.2]
      exact hx
    · show 0 < det p
      rw [show p = (p.1, 0) from Prod.ext rfl hp.2, hdet0]
      exact mul_pos hx hd
  obtain ⟨δ, hδ, hδG⟩ := hseg.exists_cthickening_subset_open hG hsegG
  obtain ⟨χ, hχ, hχm, hχd, hχ0, hχ1, hχr⟩ := exists_strictMono_squeeze hδ
  set ε := min (min ε₀ (min τ₁ τ₀ / 2)) δ
  have hεpos : 0 < ε := lt_min (lt_min hε₀ (by positivity)) hδ
  have hεδ : ε ≤ δ := min_le_right _ _
  have hε₀' : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hετ : ε < min τ₁ τ₀ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hτ₁ hτ₀))
  set P : ℝ × ℝ → ℝ × ℝ := fun z => (χ z.1, ε * z.2)
  have hP : ∀ z ∈ fingerBox, P z ∈ G := by
    rintro ⟨x, y⟩ ⟨-, hy⟩
    refine hδG (mem_cthickening_of_dist_le _ (min 1 (max 0 (χ x)), (0 : ℝ)) _ _
      ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, rfl⟩ ?_)
    rw [Prod.dist_eq]
    obtain ⟨h₁, h₂⟩ := hχr x
    refine max_le ?_ ?_
    · simp only [P, Real.dist_eq, abs_le]
      constructor <;> rcases min_cases 1 (max 0 (χ x)) with h | h <;>
        rcases max_cases 0 (χ x) with h' | h' <;> linarith
    · have : |y| ≤ 1 := (abs_lt.2 hy).le
      simp only [P, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hεpos]
      nlinarith [abs_nonneg y]
  have hPd : ∀ z : ℝ × ℝ, HasFDerivAt P
      ((deriv χ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ))
      z := fun z => by
    refine HasFDerivAt.prodMk ?_ ?_
    · have h := ((hχ.differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
      exact h
    · exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_mul ε
  have hPs : ContDiff ℝ ∞ P :=
    (hχ.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hPinj : Injective P := fun z w h =>
    Prod.ext (hχm.injective (congrArg Prod.fst h))
      (mul_left_cancel₀ hεpos.ne' (congrArg Prod.snd h))
  refine ⟨ε, M ∘ P, hεpos, hε₀', hετ, hM.comp hPs.contDiffOn fun z hz => (hP z hz).1.2.1,
    fun z hz w hw h => hPinj (hWinj (hP z hz).1.1 (hP w hw).1.1 h),
    fun z hz => (hP z hz).1.2.2, fun z hz => ?_, fun y hy => ⟨?_, ?_⟩, fun z hz h => ?_,
    fun z hz t ht h => ?_⟩
  · have hdP : det (P z) > 0 := (hP z hz).2.2.2
    rw [((hMd _ (hP z hz).1.2.1).comp z (hPd z)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero]
    rw [show ((deriv χ z.1, (0 : ℝ)) : ℝ × ℝ) = deriv χ z.1 • (1, 0) by simp,
      show (((0 : ℝ), ε) : ℝ × ℝ) = ε • (0, 1) by simp, map_smul, map_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_pos (mul_pos (hχd z.1) hεpos) hdP]
  · simp only [comp_apply, P, M, hχ0]
    exact Prod.ext (by ring) (by ring)
  · simp only [comp_apply, P, M, hχ1]
    exact Prod.ext (by ring) (by ring)
  · simp only [comp_apply, M, mul_eq_zero] at h
    exact hχm.injective ((h.resolve_right (hP z hz).2.1.2.ne').trans hχ0.symm)
  · have h1 : M (1, t) = c t := Prod.ext (by simp [M]) (by simp [M])
    have := hWinj (hP z hz).1.1 (hW1 t (ht.trans_le (min_le_left _ _))) (h.trans h1.symm)
    exact hχm.injective ((congrArg Prod.fst this).trans hχ1.symm)

end Canon

import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A collar linear about a curve

An ambient isotopy makes a thickened band affine across its core near the core. It carries every
layered link of the collar to that of the new collar.

## Main results

* `LayerCollar.exists_linearise`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev Coord : Type := (ℝ × ℝ) × ℝ

/-- The projection on the axis of the band coordinates. -/
private def alongAxis : Coord →L[ℝ] Coord :=
  ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
    (0 : Coord →L[ℝ] ℝ))).prod 0

/-- The coordinates across the axis. -/
private def acrossAxis : Coord →L[ℝ] Coord := ContinuousLinearMap.id ℝ Coord - alongAxis

private lemma alongAxis_apply (p : Coord) : alongAxis p = ((p.1.1, 0), 0) := by simp [alongAxis]

private lemma acrossAxis_apply (p : Coord) : acrossAxis p = ((0, p.1.2), p.2) := by
  simp [acrossAxis, alongAxis_apply, Prod.ext_iff]

private lemma norm_acrossAxis (p : Coord) : ‖acrossAxis p‖ = max |p.1.2| |p.2| := by
  simp [acrossAxis_apply, Prod.norm_def]

/-- A periodic map which vanishes with its derivative on the axis agrees near the axis with one
supported in a given tube with derivative bounded by a given constant. -/
private theorem exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Coord → E}
    (hY : ContDiff ℝ ∞ Y) (hper : ∀ p, Y (p + ((1, 0), 0)) = Y p)
    (h0 : ∀ p, Y (alongAxis p) = 0) (hd : ∀ p, fderiv ℝ Y (alongAxis p) = 0) {η : ℝ}
    (hη : 0 < η) :
    ∃ (Q : Coord → E) (ρ : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ Q ∧ (∀ p, Q (p + ((1, 0), 0)) = Q p) ∧
      (∀ p, 1 ≤ ‖acrossAxis p‖ → Q p = 0) ∧ (∀ p, ‖fderiv ℝ Q p‖ ≤ η) ∧
      ∀ p, ‖acrossAxis p‖ ≤ ρ → Q p = Y p := by
  let χ : ContDiffBump (0 : Coord) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set N : ℝ := ‖acrossAxis‖
  have hN : 0 ≤ N := norm_nonneg _
  set ε : ℝ := η / (1 + 2 * C * N) with hε
  have hε0 : 0 < ε := by positivity
  have hcY : Continuous fun p => ‖fderiv ℝ Y p‖ := (hY.continuous_fderiv (by simp)).norm
  have hdper : ∀ (m : ℤ) (p : Coord), fderiv ℝ Y (p + (((m : ℝ), 0), 0)) = fderiv ℝ Y p := by
    intro m p
    rw [← fderiv_comp_add_right]
    refine congrArg (fderiv ℝ · p) (funext fun q => ?_)
    have := ((show Periodic Y (((1 : ℝ), 0), 0) from hper).zsmul m) q
    simpa using this
  obtain ⟨ρ₁, hρ₁, hsmall⟩ : ∃ ρ₁ > 0, ∀ p, ‖acrossAxis p‖ ≤ ρ₁ → ‖fderiv ℝ Y p‖ ≤ ε := by
    have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ Y ((x, q.1), q.2)‖ < ε := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      refine (hcY.comp ((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))).continuousAt.eventually (gt_mem_nhds ?_)
      have := hd ((x, 0), 0)
      rw [alongAxis_apply] at this
      simpa [this] using hε0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / 2, half_pos hδ, fun p hp => ?_⟩
    have h := hball (y := (p.1.2, p.2)) (by
      rw [norm_acrossAxis] at hp
      rw [dist_zero_right, Prod.norm_def]
      simp only [Real.norm_eq_abs]
      linarith) (Int.fract p.1.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h2 := hdper ⌊p.1.1⌋ ((Int.fract p.1.1, p.1.2), p.2)
    simp only [Prod.mk_add_mk, add_zero, Int.fract_add_floor] at h2
    rw [show p = ((p.1.1, p.1.2), p.2) from rfl, h2]
    exact h.le
  set ρ : ℝ := min ρ₁ 1 / 2 with hρd
  have hρ : 0 < ρ := half_pos (lt_min hρ₁ one_pos)
  have h2ρ : 2 * ρ ≤ ρ₁ ∧ 2 * ρ ≤ 1 := by
    rw [hρd]; constructor <;> linarith [min_le_left ρ₁ 1, min_le_right ρ₁ 1]
  set ψ : Coord → ℝ := fun p => χ (ρ⁻¹ • acrossAxis p) with hψ
  have hψs : ContDiff ℝ ∞ ψ := χ.contDiff.comp (acrossAxis.contDiff.const_smul ρ⁻¹)
  have hψ0 : ∀ p, 2 * ρ ≤ ‖acrossAxis p‖ → ψ p = 0 := fun p hp => χ.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div,
      le_div_iff₀ hρ]
    exact hp)
  refine ⟨fun p => ψ p • Y p, ρ, hρ, hψs.smul hY, fun p => ?_,
    fun p hp => by simp [hψ0 p (h2ρ.2.trans hp)], fun p => ?_, fun p hp => ?_⟩
  · simp only [hψ, hper, show acrossAxis (p + ((1, 0), 0)) = acrossAxis p by
      simp [acrossAxis_apply]]
  · rcases lt_or_ge (2 * ρ) ‖acrossAxis p‖ with hlt | hle
    · have h : (fun q => ψ q • Y q) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const acrossAxis.continuous.norm).mem_nhds hlt]
          with q hq
        simp [hψ0 q (le_of_lt hq)]
      rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hη.le
    · have hYd := hY.differentiable (by simp)
      rw [fderiv_fun_smul (hψs.differentiable (by simp) p) (hYd p)]
      have hYb : ‖Y p‖ ≤ ε * (2 * ρ) := by
        have hconv : Convex ℝ (acrossAxis ⁻¹' closedBall 0 ρ₁) :=
          (convex_closedBall 0 ρ₁).linear_preimage acrossAxis.toLinearMap
        have hseg := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Y)
          (fun q _ => hYd q) (C := ε)
          (fun q hq => hsmall q (by simpa using hq))
          (x := alongAxis p) (by simp [acrossAxis_apply, alongAxis_apply, hρ₁.le])
          (y := p) (by simpa using hle.trans h2ρ.1)
        rw [h0, sub_zero] at hseg
        refine hseg.trans (mul_le_mul_of_nonneg_left ?_ hε0.le)
        exact hle
      have hψd : ‖fderiv ℝ ψ p‖ ≤ C * N / ρ := by
        have h1 : HasFDerivAt ψ
            ((fderiv ℝ χ (ρ⁻¹ • acrossAxis p)).comp (ρ⁻¹ • acrossAxis)) p :=
          ((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp p
            (acrossAxis.hasFDerivAt.const_smul ρ⁻¹)
        rw [h1.fderiv]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, mul_div_assoc, inv_mul_eq_div]
        exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
      calc ‖ψ p • fderiv ℝ Y p + (fderiv ℝ ψ p).smulRight (Y p)‖
          ≤ ‖ψ p • fderiv ℝ Y p‖ + ‖(fderiv ℝ ψ p).smulRight (Y p)‖ := norm_add_le _ _
        _ ≤ 1 * ε + C * N / ρ * (ε * (2 * ρ)) := by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
            refine add_le_add (mul_le_mul ?_ (hsmall p (hle.trans h2ρ.1)) (norm_nonneg _)
              zero_le_one) (mul_le_mul hψd hYb (norm_nonneg _) (by positivity))
            rw [Real.norm_of_nonneg χ.nonneg]
            exact χ.le_one
        _ = η := by
            rw [hε]
            field_simp
  · have h1 : ψ p = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
        inv_mul_eq_div, div_le_one hρ]
      exact hp)
    simp [h1]

namespace LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F)

/-- Within distance one across the axis every point is in the standard piece after a period. -/
private lemma exists_add_mem (p : Coord) (hp : ‖acrossAxis p‖ ≤ 1) :
    ∃ m : ℤ, p + (((m : ℝ), 0), 0) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1 := by
  rw [norm_acrossAxis, max_le_iff] at hp
  refine ⟨-⌊p.1.1⌋, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  all_goals simp only [Prod.fst_add, Prod.snd_add, add_zero]
  · push_cast; linarith [Int.floor_le p.1.1]
  · push_cast; linarith [Int.lt_floor_add_one p.1.1]
  · exact abs_le.1 hp.1
  · exact abs_le.1 hp.2

/-- Near the core a thickened band stretches every vector at least by a positive factor. -/
private theorem exists_stretch (b : SignedBand F) (z : ℝ) : ∃ κ > 0, ∀ p, ‖acrossAxis p‖ ≤ 1 →
    ∀ v, κ * ‖v‖ ≤ ‖fderiv ℝ (c.thickBand b z) p v‖ := by
  set P := c.thickBand b z
  have hP : ContDiff ℝ ∞ P := c.contDiff_thickBand b z
  set K : Set Coord := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hS : (K ×ˢ sphere (0 : Coord) 1).Nonempty :=
    ⟨(((0, 0), 0), ((1, 0), 0)), ⟨⟨by simp, by simp⟩, by simp⟩, by simp [Prod.norm_def]⟩
  have hcont : Continuous fun q : Coord × Coord => ‖fderiv ℝ P q.1 q.2‖ :=
    (((hP.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨⟨q, u⟩, ⟨-, hu⟩, hmin⟩ :=
    (hK.prod (isCompact_sphere (0 : Coord) 1)).exists_isMinOn hS hcont.continuousOn
  refine ⟨‖fderiv ℝ P q u‖, norm_pos_iff.2 fun e => ?_, fun p hp v => ?_⟩
  · have := (injective_iff_map_eq_zero _).1 (c.injective_fderiv_thickBand b z q) u e
    simp [this] at hu
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    obtain ⟨m, hm⟩ := exists_add_mem p hp
    have hle : ‖fderiv ℝ P q u‖ ≤ ‖fderiv ℝ P (p + (((m : ℝ), 0), 0)) (‖v‖⁻¹ • v)‖ :=
      isMinOn_iff.1 hmin (p + (((m : ℝ), 0), 0), ‖v‖⁻¹ • v)
        (mk_mem_prod hm (by simp [norm_smul, hv]))
    rw [c.fderiv_thickBand_add_int, map_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 hv)] at hle
    exact hle

/-- A small periodic map supported near the core is, read through a thickened band, a small
displacement of space. -/
private theorem exists_displacement (b : SignedBand F) (z : ℝ) {κ : ℝ}
    (hbound : ∀ p, ‖acrossAxis p‖ ≤ 1 → ∀ v, κ * ‖v‖ ≤ ‖fderiv ℝ (c.thickBand b z) p v‖)
    {Q : Coord → EuclideanSpace ℝ (Fin 3)} (hQs : ContDiff ℝ ∞ Q)
    (hQper : ∀ p, Q (p + ((1, 0), 0)) = Q p) (hQ0 : ∀ p, 1 ≤ ‖acrossAxis p‖ → Q p = 0)
    (hQd : ∀ p, ‖fderiv ℝ Q p‖ ≤ κ / 2) :
    ∃ X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ X ∧
      (∀ y, ‖fderiv ℝ X y‖₊ ≤ 1 / 2) ∧ ∀ p, X (c.thickBand b z p) = Q p := by
  set P := c.thickBand b z
  have hP : ContDiff ℝ ∞ P := c.contDiff_thickBand b z
  have hPeq : ∀ p q, P p = P q → ∃ m : ℤ, q = p + (((m : ℝ), 0), 0) := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (c.injective e)
    obtain ⟨h2, m, h1⟩ := b.isAnnularBand.injective_mod _ _ e1
    exact ⟨m, Prod.ext (Prod.ext (by simpa using h1) (by simpa using h2.symm))
      (by simpa using (add_left_cancel e2).symm)⟩
  have hfac : FactorsThrough Q P := fun p q e => by
    obtain ⟨m, rfl⟩ := hPeq p q e
    have := ((show Periodic Q (((1 : ℝ), 0), 0) from hQper).zsmul m) p
    exact (by simpa using this.symm)
  set X := Function.extend P Q 0
  have hXP : ∀ p, X (P p) = Q p := fun p => hfac.extend_apply 0 p
  set K : Set Coord := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  set S := P '' K
  have hSc : IsClosed S := (hK.image hP.continuous).isClosed
  have hXS : ∀ y, y ∉ S → X y = 0 := fun y hy => by
    by_cases h : ∃ p, P p = y
    · obtain ⟨p, rfl⟩ := h
      rw [hXP]
      refine hQ0 p (le_of_not_ge fun hp => hy ?_)
      obtain ⟨m, hm⟩ := exists_add_mem p hp
      exact ⟨_, hm, c.thickBand_add_int b z p m⟩
    · exact extend_apply' _ _ _ h
  have hXev : ∀ y, y ∉ S → X =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    (hSc.isOpen_compl.eventually_mem hy).mono fun w hw => hXS w hw
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨p, -, rfl⟩ := hy
      let D := (LinearEquiv.ofBijective (fderiv ℝ P p).toLinearMap
        ⟨c.injective_fderiv_thickBand b z p,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
            (c.injective_fderiv_thickBand b z p)⟩).toContinuousLinearEquiv
      have hd : HasFDerivAt P (D : Coord →L[ℝ] EuclideanSpace ℝ (Fin 3)) p :=
        (hP.differentiable (by simp) p).hasFDerivAt.congr_fderiv (by ext v <;> rfl)
      have hinv := hP.contDiffAt.to_localInverse hd (by simp)
      have hstrict := hP.contDiffAt.hasStrictFDerivAt' hd (by simp)
      refine ((hQs.contDiffAt).comp (P p) hinv).congr_of_eventuallyEq ?_
      filter_upwards [hstrict.eventually_right_inverse] with w hw
      conv_lhs => rw [← hw]
      exact hXP _
    · exact contDiffAt_const.congr_of_eventuallyEq (hXev y hy)
  have hXd : ∀ y, ‖fderiv ℝ X y‖₊ ≤ 1 / 2 := fun y => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hy : y ∈ S
    · obtain ⟨p, hp, rfl⟩ := hy
      have hchain : (fderiv ℝ X (P p)).comp (fderiv ℝ P p) = fderiv ℝ Q p := by
        rw [← fderiv_comp p (hXs.differentiable (by simp) _) (hP.differentiable (by simp) p)]
        exact congrArg (fderiv ℝ · p) (funext hXP)
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
      obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
        (f := (fderiv ℝ P p).toLinearMap)).1 (c.injective_fderiv_thickBand b z p) w
      calc ‖fderiv ℝ X (P p) (fderiv ℝ P p v)‖ = ‖fderiv ℝ Q p v‖ := by rw [← hchain]; rfl
        _ ≤ κ / 2 * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hQd p) (norm_nonneg _))
        _ ≤ _ := by
            have hle : ‖acrossAxis p‖ ≤ 1 := by
              rw [norm_acrossAxis, max_le_iff]
              exact ⟨abs_le.2 hp.1.2, abs_le.2 hp.2⟩
            show κ / 2 * ‖v‖ ≤ 1 / 2 * ‖fderiv ℝ P p v‖
            linarith [hbound p hle v]
    · rw [(hXev y hy).fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  exact ⟨X, hXs, hXd, hXP⟩

/-- An isotopy makes the collar affine across the core of a thickened band near it. -/
theorem exists_linearise (b : SignedBand F) (z : ℝ) :
    ∃ (c' : LayerCollar F) (r : ℝ), 0 < r ∧
      (∀ w, (c.layeredLink w).IsIsotopic (c'.layeredLink w)) ∧
      ∀ x s y, |s| ≤ r → |y| ≤ r → c'.thickBand b z ((x, s), y) =
        c'.thickBand b z ((x, 0), 0) +
          fderiv ℝ (c'.thickBand b z) ((x, 0), 0) ((0, s), y) := by
  set P := c.thickBand b z
  have hP : ContDiff ℝ ∞ P := c.contDiff_thickBand b z
  have hPper : ∀ p, P (p + ((1, 0), 0)) = P p := fun p => by
    simpa using c.thickBand_add_int b z p 1
  have hDper : ∀ p, fderiv ℝ P (p + ((1, 0), 0)) = fderiv ℝ P p := fun p => by
    simpa using c.fderiv_thickBand_add_int b z p 1
  -- the displacement to the affine map, in band coordinates
  set L : Coord → EuclideanSpace ℝ (Fin 3) := fun p =>
    P (alongAxis p) + fderiv ℝ P (alongAxis p) (acrossAxis p)
  have hLs : ContDiff ℝ ∞ L := (hP.comp alongAxis.contDiff).add
    (((hP.fderiv_right (m := ∞) le_rfl).comp alongAxis.contDiff).clm_apply acrossAxis.contDiff)
  have haa : ∀ p, alongAxis (alongAxis p) = alongAxis p := fun p => by simp [alongAxis_apply]
  have hca : ∀ p, acrossAxis (alongAxis p) = 0 := fun p => by
    simp [alongAxis_apply, acrossAxis_apply]
  have hLd : ∀ p, HasFDerivAt L (fderiv ℝ P (alongAxis p)) (alongAxis p) := fun p => by
    have h1 : HasFDerivAt (fun q => P (alongAxis q))
        ((fderiv ℝ P (alongAxis p)).comp alongAxis) (alongAxis p) := by
      have := (hP.differentiable (by simp) (alongAxis (alongAxis p))).hasFDerivAt.comp
        (alongAxis p) alongAxis.hasFDerivAt
      rwa [haa] at this
    have h2 := ((((hP.fderiv_right (m := ∞) le_rfl).comp alongAxis.contDiff).differentiable
      (by simp)
      (alongAxis p)).hasFDerivAt).clm_apply (acrossAxis.hasFDerivAt (x := alongAxis p))
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, comp_apply,
      hca, map_zero, add_zero, haa, ← map_add]
    simp [acrossAxis]
  set Y : Coord → EuclideanSpace ℝ (Fin 3) := fun p => L p - P p
  have hY0 : ∀ p, Y (alongAxis p) = 0 := fun p => by simp [Y, L, haa, hca]
  have hYd : ∀ p, fderiv ℝ Y (alongAxis p) = 0 := fun p =>
    ((hLd p).sub (hP.differentiable (by simp) _).hasFDerivAt).fderiv.trans (sub_self _)
  have hYper : ∀ p, Y (p + ((1, 0), 0)) = Y p := fun p => by
    have h1 : alongAxis (p + ((1, 0), 0)) = alongAxis p + ((1, 0), 0) := by
      simp [alongAxis_apply]
    have h2 : acrossAxis (p + ((1, 0), 0)) = acrossAxis p := by simp [acrossAxis_apply]
    simp only [Y, L, h1, h2, hPper, hDper]
  obtain ⟨κ, hκ, hbound⟩ := c.exists_stretch b z
  obtain ⟨Q, ρ, hρ, hQs, hQper, hQ0, hQd, hQY⟩ :=
    exists_cutoff (hLs.sub hP) hYper hY0 hYd (show 0 < κ / 2 by positivity)
  obtain ⟨X, hXs, hXd, hXP⟩ := c.exists_displacement b z hbound hQs hQper hQ0 hQd
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, -⟩ := exists_isotopy_of_small hXs hXd
  have hT1s : ContDiff ℝ ∞ (T 1) := hT.comp (contDiff_prodMk_right 1)
  let Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := T 1, invFun := U 1, left_inv := hUT 1, right_inv := hTU 1
      contMDiff_toFun := hT1s.contMDiff
      contMDiff_invFun := (hU.comp (contDiff_prodMk_right 1)).contMDiff }
  let c' : LayerCollar F :=
    { toFun := Ψ ∘ c.toFun
      isLocalDiffeomorph := IsLocalDiffeomorph.comp Ψ.isLocalDiffeomorph c.isLocalDiffeomorph
      injective := Ψ.injective.comp c.injective }
  have hc' : ∀ (d : SignedBand F) (w : ℝ), c'.thickBand d w = T 1 ∘ c.thickBand d w :=
    fun _ _ => rfl
  refine ⟨c', ρ, hρ, fun w => ⟨Equiv.refl _, ⟨T, U, hT, hU, hUT, hTU, hT0⟩, fun _ => .id,
    fun i t => rfl, fun i => ?_⟩, fun x s y hs hy => ?_⟩
  · have hfr : (fun t => fderiv ℝ (T 1) ((c.layeredLink w).curve i t)
        ((c.layeredLink w).framing i t)) = (c'.layeredLink w).framing i := funext fun t => by
      show fderiv ℝ (T 1) (c.thickBand w[i.val] (i : ℕ) ((t, 0), 0))
          (fderiv ℝ (c.thickBand w[i.val] (i : ℕ)) ((t, 0), 0) (turn w[i.val].sign t)) =
        fderiv ℝ (c'.thickBand w[i.val] (i : ℕ)) ((t, 0), 0) (turn w[i.val].sign t)
      rw [hc', fderiv_comp _ (hT1s.differentiable (by simp) _)
        ((c.contDiff_thickBand _ _).differentiable (by simp) _)]
      rfl
    exact hfr ▸ ((c'.layeredLink w).isFraming i).homotopic_refl
  · have hnear : ∀ p, ‖acrossAxis p‖ ≤ ρ → c'.thickBand b z p = L p := fun p hp => by
      show T 1 (P p) = L p
      rw [hT1, hXP, hQY p hp]
      exact add_sub_cancel _ _
    have hax : ((x, (0 : ℝ)), (0 : ℝ)) = alongAxis ((x, s), y) := by simp [alongAxis_apply]
    have hev : c'.thickBand b z =ᶠ[𝓝 (alongAxis ((x, s), y))] L := by
      filter_upwards [(isOpen_lt acrossAxis.continuous.norm continuous_const).mem_nhds
        (show ‖acrossAxis (alongAxis ((x, s), y))‖ < ρ by rw [hca, norm_zero]; exact hρ)]
        with p hp
      exact hnear p (le_of_lt hp)
    rw [hnear _ (by rw [norm_acrossAxis]; exact max_le hs hy), hax, hev.self_of_nhds,
      hev.fderiv_eq, (hLd _).fderiv]
    simp only [L, haa, hca, map_zero, add_zero]
    rw [acrossAxis_apply]

end LayerCollar

end Canon

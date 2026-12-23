/-
Straightening the zeros of a function near a half disc.
-/
import Canon.Lemmas.Analysis.DirectionalShift
import Canon.Lemmas.Manifold3.ArcStabilisation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Straightening the zeros of a function near a half disc

Let `v` be a smooth function near the half disc `{0} × D` in `ℝ × ℂ` that vanishes on the diameter,
is positive on the rest of the disc, and has no critical point on the diameter.  Its zeros near the
disc form a surface through the diameter.  This surface may be tangent to the disc inside the
diameter, but not at the end points.  A change of coordinates near the disc that keeps the half
circle carries the plane through the diameter to this surface.

## Main results

* `Manifold3.ArcStabilisation.exists_tilt`: the disc is made transverse to the surface.
* `Manifold3.ArcStabilisation.exists_straighten`: the change of coordinates.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.ArcStabilisation

/-- The half disc is convex. -/
theorem convex_halfDisc : Convex ℝ halfDisc := by
  have h : halfDisc = Metric.closedBall 0 1 ∩ Complex.imLm ⁻¹' Ici 0 := by
    ext z
    simp [halfDisc]
  rw [h]
  exact (convex_closedBall _ _).inter ((convex_Ici _).linear_preimage _)

/-- The half disc is compact. -/
theorem isCompact_halfDisc : IsCompact halfDisc := by
  have h : halfDisc = Metric.closedBall 0 1 ∩ {z | 0 ≤ z.im} := by
    ext z
    simp [halfDisc]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

/-- **The disc is tilted.**  There is a smooth function `g` on the half disc that vanishes on the
half circle and on the diameter, such that `v` is positive over its graph off the diameter and
increases along the graph at the diameter. -/
theorem exists_tilt {O : Set (ℝ × ℂ)} (hO : IsOpen O) (hDO : ∀ z ∈ halfDisc, ((0 : ℝ), z) ∈ O)
    {v : ℝ × ℂ → ℝ} (hv : ContDiffOn ℝ ∞ v O) (hpos : ∀ z ∈ halfDisc, 0 < z.im → 0 < v (0, z))
    (hzero : ∀ z ∈ halfDisc, z.im = 0 → v (0, z) = 0)
    (hne : ∀ z ∈ halfDisc, z.im = 0 → fderiv ℝ v (0, z) ≠ 0)
    (hend : ∀ z : ℂ, ‖z‖ = 1 → z.im = 0 → 0 < fderiv ℝ v (0, z) (0, Complex.I)) :
    ∃ g : ℂ → ℝ, (∀ z, ((0 : ℝ), z) ∈ O → ContDiffAt ℝ ∞ g z) ∧
      (∀ z : ℂ, ‖z‖ = 1 → g z = 0) ∧ (∀ z ∈ halfDisc, (g z, z) ∈ O) ∧
      (∀ z ∈ halfDisc, 0 < z.im → 0 < v (g z, z)) ∧
      ∀ z ∈ halfDisc, z.im = 0 → g z = 0 ∧
        0 < fderiv ℝ v (0, z) (fderiv ℝ g z Complex.I, Complex.I) := by
  have hvat : ∀ p ∈ O, ContDiffAt ℝ ∞ v p := fun p hp => hv.contDiffAt (hO.mem_nhds hp)
  let b : ℂ → ℝ := fun z => fderiv ℝ v (0, z) (1, 0)
  have hb : ∀ z, ((0 : ℝ), z) ∈ O → ContDiffAt ℝ ∞ b z := fun z hz =>
    ContDiffAt.clm_apply (ContDiffAt.comp (g := fderiv ℝ v) (f := fun z => ((0 : ℝ), z)) z
      ((hvat _ hz).fderiv_right (by simp)) (contDiff_prodMk_right _).contDiffAt) contDiffAt_const
  have hadd : ∀ (s : ℝ) (z : ℂ), ((0 : ℝ), z) + s • ((1 : ℝ), (0 : ℂ)) = (s, z) := fun s z => by
    simp
  -- a short time
  obtain ⟨ε, hε, hmove⟩ : ∃ ε > 0, ∀ s ∈ Icc 0 ε, ∀ z ∈ halfDisc,
      (s * b z, z) ∈ O ∧ v (0, z) ≤ v (s * b z, z) := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ halfDisc,
        (s * b z, z) ∈ O ∧ (0 ≤ s → v (0, z) ≤ v (s * b z, z)) := by
      refine isCompact_halfDisc.eventually_forall_of_forall_eventually fun z hz => ?_
      have h2 := DirectionalShift.eventually_le_add_smul
        ((hvat _ (hDO z hz)).of_le ENat.LEInfty.out) ((1 : ℝ), (0 : ℂ))
      have h3 : ContinuousAt (fun p : ℝ × ℂ => (p.1, ((0 : ℝ), p.2))) (0, z) := by fun_prop
      have h4 : ContinuousAt (fun p : ℝ × ℂ => (p.1 * b p.2, p.2)) (0, z) :=
        (continuousAt_fst.mul (ContinuousAt.comp (g := b) (f := Prod.snd)
          (hb z (hDO z hz)).continuousAt continuousAt_snd)).prodMk continuousAt_snd
      filter_upwards [h3.eventually h2, h4.eventually (p := (· ∈ O))
        (hO.mem_nhds (by simpa using hDO z hz))] with p hp hpO
      refine ⟨hpO, fun hs => (hp hs).trans_eq ?_⟩
      rw [hadd]
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ε / 2, half_pos hε, fun s hs z hz => ?_⟩
    have h3 := h2 s (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      linarith [hs.2]) z hz
    exact ⟨h3.1, h3.2 hs.1⟩
  let m : ℂ → ℝ := fun z => ε * (1 - ‖z‖ ^ 2) * b z
  have hm : ∀ z, ((0 : ℝ), z) ∈ O → ContDiffAt ℝ ∞ m z := fun z hz =>
    (contDiffAt_const.mul (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt)).mul (hb z hz)
  have hg : ∀ z ∈ halfDisc, z.im * m z = ε * (z.im * (1 - ‖z‖ ^ 2)) * b z ∧
      ε * (z.im * (1 - ‖z‖ ^ 2)) ∈ Icc 0 ε := fun z hz => by
    have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz.1]
    have h2 : z.im ≤ 1 := (Complex.abs_im_le_norm z |> le_trans (le_abs_self _)).trans hz.1
    refine ⟨by simp only [m]; ring, by have := hz.2; positivity, ?_⟩
    nlinarith [mul_le_one₀ h2 h1 (by nlinarith [norm_nonneg z] : 1 - ‖z‖ ^ 2 ≤ 1)]
  refine ⟨fun z => z.im * m z, fun z hz => Complex.imCLM.contDiff.contDiffAt.mul (hm z hz),
    fun z hz => by simp [m, hz], fun z hz => ?_, fun z hz hi => ?_,
    fun z hz hi => ⟨by simp [hi], ?_⟩⟩
  · have h1 := hg z hz
    simp only [h1.1]
    exact (hmove _ h1.2 z hz).1
  · have h1 := hg z hz
    simp only [h1.1]
    exact (hpos z hz hi).trans_le (hmove _ h1.2 z hz).2
  · have h1 : HasFDerivAt (fun z : ℂ => z.im * m z)
        (z.im • fderiv ℝ m z + m z • Complex.imCLM) z :=
      Complex.imCLM.hasFDerivAt.mul ((hm z (hDO z hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ (fun z : ℂ => z.im * m z) z Complex.I = m z := by
      rw [h1.fderiv]
      simp [hi]
    rw [h2]
    set w : ℝ × ℂ →L[ℝ] ℝ := fderiv ℝ v (0, z) with hw
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
    have hsplit : ∀ (t : ℝ) (c : ℂ),
        w (t, c) = t * w (1, 0) + c.re * w (0, 1) + c.im * w (0, Complex.I) := fun t c => by
      have h3 : ((t, c) : ℝ × ℂ) =
          t • ((1 : ℝ), (0 : ℂ)) + c.re • ((0 : ℝ), (1 : ℂ)) + c.im • ((0 : ℝ), Complex.I) := by
        refine Prod.ext (by simp) ?_
        simp
      rw [h3, map_add, map_add, map_smul, map_smul, map_smul]
      rfl
    have hval : w (m z, Complex.I) = ε * (1 - ‖z‖ ^ 2) * w (1, 0) ^ 2 + w (0, Complex.I) := by
      rw [hsplit]
      simp only [m, b, ← hw, Complex.I_re, Complex.I_im]
      ring
    rw [hval]
    rcases hz.1.eq_or_lt with h1z | h1z
    · simpa [h1z] using hend z h1z hi
    · have hmin : ∀ y ∈ halfDisc, 0 ≤ w (0, y - z) := fun y hy => by
        have h3 : HasFDerivAt (fun y : ℂ => v (0, y)) (w.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
          ((hvat _ (hDO z hz)).differentiableAt (by simp)).hasFDerivAt.comp z
            (hasFDerivAt_prodMk_right (0 : ℝ) z)
        refine IsLocalMinOn.hasFDerivWithinAt_nonneg (f := fun y : ℂ => v (0, y)) (s := halfDisc)
          (IsMinOn.localize fun y hy => ?_) h3.hasFDerivWithinAt
          (sub_mem_posTangentConeAt_of_segment_subset (convex_halfDisc.segment_subset hz hy))
        change v (0, z) ≤ v (0, y)
        rw [hzero z hz hi]
        rcases hy.2.eq_or_lt with h | h
        · exact (hzero y hy h.symm).ge
        · exact (hpos y hy h).le
      have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt h1z
      have e1 := hmin 1 ⟨by simp, by simp⟩
      have e2 := hmin (-1) ⟨by simp, by simp⟩
      have e3 := hmin Complex.I ⟨by simp, by simp⟩
      rw [hsplit] at e1 e2 e3
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, hi] at e1 e2 e3
      have h4 : w (0, 1) = 0 := by
        obtain ⟨h5, h6⟩ := abs_lt.1 hre
        refine le_antisymm ?_ ?_
        · nlinarith
        · nlinarith
      have h5 : 0 ≤ w (0, Complex.I) := by simpa [h4] using e3
      have h6 : 0 < ε * (1 - ‖z‖ ^ 2) := mul_pos hε (by nlinarith [norm_nonneg z])
      refine lt_of_le_of_ne (by positivity) fun h => hne z hz hi (ContinuousLinearMap.ext ?_)
      have h7 : w (0, Complex.I) = 0 := le_antisymm (by nlinarith [sq_nonneg (w (1, 0))]) h5
      have h8 : w (1, 0) = 0 := by
        rw [h7, add_zero, eq_comm, mul_eq_zero] at h
        exact pow_eq_zero_iff two_ne_zero |>.1 (h.resolve_left h6.ne')
      rintro ⟨t, c⟩
      rw [← hw, hsplit, h4, h7, h8]
      simp

/-- **The zeros are straightened.**  There is an injective map `R` that keeps the points of the half
circle and is a local diffeomorphism near the half disc, such that `v ∘ R` has the sign of the
imaginary part there. -/
theorem exists_straighten {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hDO : ∀ z ∈ halfDisc, ((0 : ℝ), z) ∈ O) {v : ℝ × ℂ → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    (hpos : ∀ z ∈ halfDisc, 0 < z.im → 0 < v (0, z))
    (hzero : ∀ z ∈ halfDisc, z.im = 0 → v (0, z) = 0)
    (hne : ∀ z ∈ halfDisc, z.im = 0 → fderiv ℝ v (0, z) ≠ 0)
    (hend : ∀ z : ℂ, ‖z‖ = 1 → z.im = 0 → 0 < fderiv ℝ v (0, z) (0, Complex.I)) :
    ∃ R : ℝ × ℂ → ℝ × ℂ, Injective R ∧
      (∀ z ∈ halfDisc, ‖z‖ = 1 → R (0, z) = (0, z)) ∧
      ∀ z ∈ halfDisc, ∀ᶠ p in 𝓝 ((0 : ℝ), z), R p ∈ O ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ R p ∧
        SignType.sign (v (R p)) = SignType.sign p.2.im := by
  obtain ⟨g, hg, hg1, hgO, hgpos, hg0⟩ := exists_tilt hO hDO hv hpos hzero hne hend
  have hvat : ∀ p ∈ O, ContDiffAt ℝ ∞ v p := fun p hp => hv.contDiffAt (hO.mem_nhds hp)
  let B : ℝ × ℂ → ℝ × ℂ := fun p => p + g p.2 • ((1 : ℝ), (0 : ℂ))
  have hBz : ∀ z, B (0, z) = (g z, z) := fun z => by simp [B]
  let Ω : Set (ℝ × ℂ) := {p | ((0 : ℝ), p.2) ∈ O}
  have hΩ : IsOpen Ω := hO.preimage (by fun_prop : Continuous fun p : ℝ × ℂ => ((0 : ℝ), p.2))
  have hg' : ∀ p ∈ Ω, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => g p.2) p := fun p hp =>
    ContDiffAt.comp (g := g) (f := Prod.snd) p (hg _ hp) contDiffAt_snd
  have hB : ∀ p ∈ Ω, ContDiffAt ℝ ∞ B p := fun p hp =>
    contDiffAt_id.add ((hg' p hp).smul contDiffAt_const)
  -- the coordinates
  let J : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℂ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))
  have hJ : ∀ t x y, J ((t, x), y) = (t, ⟨x, y⟩) := fun t x y => rfl
  have hBO : IsOpen (Ω ∩ B ⁻¹' O) := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hB p hp).continuousAt.continuousWithinAt) hΩ hO
  have hvB : ContDiffOn ℝ ∞ (v ∘ B) (Ω ∩ B ⁻¹' O) := fun p hp =>
    ((hvat _ hp.2).comp p (hB p hp.1)).contDiffWithinAt
  have hreal : ∀ x ∈ Icc (-1 : ℝ) 1, (⟨x, 0⟩ : ℂ) ∈ halfDisc := fun x hx => by
    refine ⟨?_, le_rfl⟩
    rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hx
  obtain ⟨h, hh0, hh, hsign⟩ := DirectionalShift.exists_root
    (K := ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (isCompact_singleton.prod isCompact_Icc)
    (G := fun q => v (B (J q))) (O := J ⁻¹' (Ω ∩ B ⁻¹' O)) (hBO.preimage J.continuous)
    (by
      rintro ⟨_, x⟩ ⟨rfl, hx⟩
      refine ⟨hDO _ (hreal x hx), ?_⟩
      rw [mem_preimage, hJ, hBz]
      exact hgO _ (hreal x hx))
    (hvB.comp J.contDiff.contDiffOn fun q hq => hq)
    (by
      rintro ⟨_, x⟩ ⟨rfl, hx⟩
      rw [hJ, hBz, (hg0 _ (hreal x hx) rfl).1]
      exact hzero _ (hreal x hx) rfl)
    (by
      rintro ⟨_, x⟩ ⟨rfl, hx⟩
      have hz := hreal x hx
      have h1 : HasFDerivAt B (ContinuousLinearMap.id ℝ (ℝ × ℂ) +
          ((fderiv ℝ g ⟨x, 0⟩).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
            ((1 : ℝ), (0 : ℂ))) (J ((0, x), 0)) :=
        (hasFDerivAt_id _).add ((HasFDerivAt.comp (g := g) (f := Prod.snd) (J ((0, x), 0))
          ((hg _ (hDO _ hz)).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd).smul_const _)
      have h2 : HasFDerivAt v (fderiv ℝ v (0, ⟨x, 0⟩)) (B (J ((0, x), 0))) := by
        rw [hJ, hBz, (hg0 _ hz rfl).1]
        exact ((hvat _ (hDO _ hz)).differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt (fun q => v (B (J q))) _ ((0, x), (0 : ℝ)) :=
        HasFDerivAt.comp (g := v ∘ B) (f := J) _ (h2.comp _ h1) J.hasFDerivAt
      rw [h3.fderiv]
      refine (hg0 _ hz rfl).2.trans_eq (congrArg (fderiv ℝ v (0, ⟨x, 0⟩)) ?_)
      change _ = (0, Complex.I) + fderiv ℝ g ⟨x, 0⟩ Complex.I • ((1 : ℝ), (0 : ℂ))
      simp)
  let c : ℝ × ℂ → ℝ := fun p => h (p.1, p.2.re)
  let A : ℝ × ℂ → ℝ × ℂ := fun p => p + c p • ((0 : ℝ), Complex.I)
  have hAz : ∀ z ∈ halfDisc, A (0, z) = (0, z) := fun z hz => by
    have h1 : c (0, z) = 0 := hh0 _ ⟨rfl, abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1)⟩
    simp [A, h1]
  have hAJ : ∀ p : ℝ × ℂ, A p = J ((p.1, p.2.re), p.2.im + c p) := fun p => by
    refine Prod.ext (by simp [A, hJ]) (Complex.ext ?_ ?_) <;> simp [A, hJ]
  refine ⟨B ∘ A, ?_, fun z hz h1 => ?_, fun z hz => ?_⟩
  · refine Injective.comp (fun p q hpq => ?_) fun p q hpq => ?_
    · have h1 : p.2 = q.2 := by simpa [B] using congrArg Prod.snd hpq
      have h2 : p.1 + g p.2 = q.1 + g q.2 := by simpa [B] using congrArg Prod.fst hpq
      rw [h1] at h2
      exact Prod.ext (add_right_cancel h2) h1
    · rw [hAJ, hAJ, hJ, hJ, Prod.mk.injEq, Complex.mk.injEq] at hpq
      obtain ⟨h1, h2, h3⟩ := hpq
      have h4 : c p = c q := by simp only [c, h1, h2]
      rw [h4] at h3
      exact Prod.ext h1 (Complex.ext h2 (add_right_cancel h3))
  · rw [comp_apply, hAz z hz, hBz, hg1 z h1]
  · let π : ℝ × ℂ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    have hzK : π (0, z) ∈ ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨rfl, abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1)⟩
    have hh' : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ h (π p) :=
      π.continuous.continuousAt.eventually (hh.filter_mono (nhds_le_nhdsSet hzK))
    have hc : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ c p := hh'.mono fun p hp =>
      ContDiffAt.comp (g := h) (f := π) p hp π.contDiff.contDiffAt
    have hA : ∀ᶠ p in 𝓝 ((0 : ℝ), z), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ A p := by
      filter_upwards [hh', hc.eventually_nhds] with p hp hcp
      refine DirectionalShift.isLocalDiffeomorphAt_add_smul hcp ?_
      have h1 : HasFDerivAt c ((fderiv ℝ h (π p)).comp π) p :=
        (hp.differentiableAt (by simp)).hasFDerivAt.comp p π.hasFDerivAt
      have h2 : π (0, Complex.I) = 0 := by simp [π]
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, h2, map_zero, add_zero]
      exact one_ne_zero
    have hAc : ContinuousAt A (0, z) := hA.self_of_nhds.contMDiffAt.continuousAt
    have hAΩ : ∀ᶠ p in 𝓝 ((0 : ℝ), z), A p ∈ Ω :=
      hAc.preimage_mem_nhds (hΩ.mem_nhds (by rw [hAz z hz]; exact hDO z hz))
    have hBA : ContinuousAt (B ∘ A) (0, z) := ContinuousAt.comp
      (by rw [hAz z hz]; exact (hB _ (hDO z hz)).continuousAt) hAc
    have hBAz : (B ∘ A) (0, z) = (g z, z) := by rw [comp_apply, hAz z hz, hBz]
    have hO' : ∀ᶠ p in 𝓝 ((0 : ℝ), z), (B ∘ A) p ∈ O :=
      hBA.preimage_mem_nhds (hO.mem_nhds (by rw [hBAz]; exact hgO z hz))
    have hs : ∀ᶠ p in 𝓝 ((0 : ℝ), z),
        SignType.sign (v ((B ∘ A) p)) = SignType.sign p.2.im := by
      rcases hz.2.eq_or_lt with hi | hi
      · have h1 := hsign _ hzK
        have h2 : ContinuousAt (fun p : ℝ × ℂ => (π p, p.2.im)) (0, z) := by fun_prop
        have h3 : ((fun p : ℝ × ℂ => (π p, p.2.im)) (0, z)) = (π (0, z), 0) :=
          Prod.ext rfl hi.symm
        rw [← h3] at h1
        filter_upwards [h2.eventually h1] with p hp
        rw [comp_apply, hAJ]
        exact hp
      · have h1 : ContinuousAt (fun p => v ((B ∘ A) p)) (0, z) := ContinuousAt.comp (g := v)
          (by rw [hBAz]; exact (hvat _ (hgO z hz)).continuousAt) hBA
        have h2 : ContinuousAt (fun p : ℝ × ℂ => p.2.im) (0, z) := by fun_prop
        filter_upwards [h1.eventually_const_lt (u := 0) ((hgpos z hz hi).trans_eq
          (congrArg v hBAz.symm)), h2.eventually_const_lt (u := 0) hi] with p hp hp'
        rw [sign_pos hp, sign_pos hp']
    filter_upwards [hA, hAΩ, hO', hs] with p hp hpΩ hpO hps
    refine ⟨hpO, IsLocalDiffeomorphAt.comp _ _ hp ?_, hps⟩
    refine DirectionalShift.isLocalDiffeomorphAt_add_smul
      (mem_of_superset (hΩ.mem_nhds hpΩ) hg') ?_
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => g p.2)
        ((fderiv ℝ g (A p).2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (A p) :=
      HasFDerivAt.comp (g := g) (f := Prod.snd) (A p)
        ((hg _ hpΩ).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
    rw [h1.fderiv]
    simp

end Manifold3.ArcStabilisation

import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shears and slides of the plane

A bounded smooth displacement of the second coordinate with slope above `-1` is a diffeomorphism of
the plane. With the smooth transition this gives slides: diffeomorphisms that move everything above
one profile up by a given non-negative amount and are the identity far above and below.
-/

noncomputable section

open Set Filter Real Topology
open scoped ContDiff

namespace Canon

/-- A bounded smooth shear of the plane whose slope stays above `-1` is a diffeomorphism, and
the slope of its inverse is positive. -/
theorem exists_homeomorph_shear {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hb : ∀ p, |g p| ≤ C) (hd : ∀ p, -1 < fderiv ℝ g p (0, 1)) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ p, 0 < (fderiv ℝ θ.symm p (0, 1)).2) ∧ ∀ p, θ p = (p.1, p.2 + g p) := by
  set h : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + g p)
  have hh : ContDiff ℝ ∞ h := contDiff_fst.prodMk (contDiff_snd.add hg)
  have hsl : ∀ s t, HasDerivAt (fun t => t + g (s, t)) (1 + fderiv ℝ g (s, t) (0, 1)) t := by
    intro s t
    exact (hasDerivAt_id t).add ((hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
  have hmono : ∀ s, StrictMono fun t => t + g (s, t) := fun s =>
    strictMono_of_deriv_pos fun t => by rw [(hsl s t).deriv]; linarith [hd (s, t)]
  have hsurj : ∀ s, Function.Surjective fun t => t + g (s, t) := by
    intro s
    refine Continuous.surjective (continuous_iff_continuousAt.2 fun t => (hsl s t).continuousAt)
      (tendsto_atTop_mono (fun t => show t - C ≤ t + g (s, t) by
        linarith [(abs_le.1 (hb (s, t))).1]) (tendsto_atTop_add_const_right _ (-C) tendsto_id))
      (tendsto_atBot_mono (fun t => show t + g (s, t) ≤ t + C by
        linarith [(abs_le.1 (hb (s, t))).2]) (tendsto_atBot_add_const_right _ C tendsto_id))
  have hbij : Function.Bijective h := by
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · obtain ⟨s, t⟩ := p
      obtain ⟨s', t'⟩ := q
      simp only [h, Prod.mk.injEq] at hpq
      obtain ⟨rfl, h2⟩ := hpq
      exact Prod.ext rfl ((hmono s).injective h2)
    · obtain ⟨t, ht⟩ := hsurj p.1 p.2
      exact ⟨(p.1, t), Prod.ext rfl ht⟩
  have hD : ∀ p, ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt h (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) p := by
    intro p
    have hG := (hg.differentiable (by simp) p).hasFDerivAt
    set G := fderiv ℝ g p
    set A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ + G)
    have hker : LinearMap.ker (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
      obtain ⟨a, b⟩ := v
      have h1 : a = 0 := congrArg Prod.fst hv
      have h2 : b + G (a, b) = 0 := congrArg Prod.snd hv
      subst h1
      have hG' : G (0, b) = b * G (0, 1) := by
        rw [← smul_eq_mul, ← map_smul]; simp
      have hb0 : b * (1 + G (0, 1)) = 0 := by rw [hG'] at h2; linear_combination h2
      rcases mul_eq_zero.1 hb0 with hb0 | hb0
      · simp [hb0]
      · linarith [hd p]
    refine ⟨(LinearEquiv.ofBijective (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ⟨LinearMap.ker_eq_bot.1 hker,
      LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 hker)⟩).toContinuousLinearEquiv,
      ?_⟩
    exact (hasFDerivAt_fst (p := p)).prodMk ((hasFDerivAt_snd (p := p)).add hG)
  choose e he using hD
  have hopen : IsOpenMap h := isOpenMap_iff_nhds_le.2 fun p =>
    ((hh.contDiffAt.hasStrictFDerivAt' (he p) (by simp)).map_nhds_eq_of_equiv).ge
  let θ := (Equiv.ofBijective h hbij).toHomeomorphOfContinuousOpen hh.continuous hopen
  have hθ' := θ.contDiff_symm he hh
  refine ⟨θ, hh, hθ', fun p => ?_, fun _ => rfl⟩
  have hcomp := (hh.differentiable (by simp) (θ.symm p)).hasFDerivAt.comp p
    (hθ'.differentiable (by simp) p).hasFDerivAt
  have hid : HasFDerivAt (h ∘ θ.symm) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall θ.apply_symm_apply)
  have hv := DFunLike.congr_fun (hcomp.unique hid) (0, 1)
  have hD := ((hasFDerivAt_fst (𝕜 := ℝ) (p := θ.symm p)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := θ.symm p)).add
      (hg.differentiable (by simp) (θ.symm p)).hasFDerivAt)).fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hv
  rw [show fderiv ℝ h (θ.symm p) = _ from hD] at hv
  generalize fderiv ℝ θ.symm p (0, 1) = v at hv ⊢
  obtain ⟨v₁, v₂⟩ := v
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk.injEq,
    add_apply, ContinuousLinearMap.coe_snd'] at hv
  obtain ⟨rfl, hv⟩ := hv
  have hG : fderiv ℝ g (θ.symm p) (0, v₂) = v₂ * fderiv ℝ g (θ.symm p) (0, 1) := by
    rw [← smul_eq_mul, ← map_smul]; simp
  simp only at hv ⊢
  rw [hG] at hv
  nlinarith [hd (θ.symm p)]

/-- A slide: a diffeomorphism of the plane that keeps the first coordinate, moves the points
between `a + w` and `R` up by `δ ≥ 0`, moves every point up by at most `δ`, and fixes those below
`a`, those above some `R'`, and the lines on which `δ` vanishes. -/
theorem exists_planeSlide {δ a : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (ha : ContDiff ℝ ∞ a) {D w R : ℝ}
    (hδ0 : ∀ s, 0 ≤ δ s) (hδD : ∀ s, δ s ≤ D) (hw : 0 < w) (haR : ∀ s, a s + w ≤ R) :
    ∃ (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (R' : ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ p, (θ p).1 = p.1) ∧ (∀ p, δ p.1 = 0 → θ p = p) ∧ (∀ p, p.2 ≤ a p.1 → θ p = p) ∧
      (∀ p, a p.1 + w ≤ p.2 → p.2 ≤ R → θ p = (p.1, p.2 + δ p.1)) ∧
      (∀ p, R' ≤ p.2 → θ p = p) ∧ (∀ p, 0 < (fderiv ℝ θ.symm p (0, 1)).2) ∧
      ∀ p, p.2 ≤ (θ p).2 ∧ (θ p).2 ≤ p.2 + δ p.1 := by
  obtain ⟨M, hM⟩ := exists_smoothTransition_deriv_le
  have hD : 0 ≤ D := (hδ0 0).trans (hδD 0)
  have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
  set W : ℝ := D * M + 1
  have hW : 0 < W := by positivity
  set g : ℝ × ℝ → ℝ := fun p =>
    δ p.1 * (smoothTransition ((p.2 - a p.1) / w) - smoothTransition ((p.2 - R) / W))
  have hg : ContDiff ℝ ∞ g := (hδ.comp contDiff_fst).mul
    ((smoothTransition.contDiff.comp
      ((contDiff_snd.sub (ha.comp contDiff_fst)).div_const _)).sub
      (smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)))
  have hb : ∀ p, |g p| ≤ D := by
    intro p
    show |δ p.1 * _| ≤ D
    rw [abs_mul, abs_of_nonneg (hδ0 _)]
    exact (mul_le_of_le_one_right (hδ0 _) (abs_le.2 ⟨by
      linarith [smoothTransition.nonneg ((p.2 - a p.1) / w),
        smoothTransition.le_one ((p.2 - R) / W)], by
      linarith [smoothTransition.le_one ((p.2 - a p.1) / w),
        smoothTransition.nonneg ((p.2 - R) / W)]⟩)).trans (hδD _)
  have hd : ∀ p, -1 < fderiv ℝ g p (0, 1) := by
    rintro ⟨s, t⟩
    have hline : HasDerivAt (fun t : ℝ => (s, t)) (0, 1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have h1 : HasDerivAt (fun t => g (s, t)) (fderiv ℝ g (s, t) (0, 1)) t :=
      (hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t hline
    have hT : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x =>
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    have h2 : HasDerivAt (fun t => g (s, t))
        (δ s * (deriv smoothTransition ((t - a s) / w) * (1 / w) -
          deriv smoothTransition ((t - R) / W) * (1 / W))) t :=
      (((hT _).comp t (h := fun x => (x - a s) / w)
          (((hasDerivAt_id t).sub_const (a s)).div_const w)).sub
        ((hT _).comp t (h := fun x => (x - R) / W)
          (((hasDerivAt_id t).sub_const R).div_const W))).const_mul (δ s)
    rw [h1.unique h2]
    have hA : 0 ≤ δ s * (deriv smoothTransition ((t - a s) / w) * (1 / w)) := by
      have := hδ0 s; have := (hM ((t - a s) / w)).1; positivity
    have hB : δ s * (deriv smoothTransition ((t - R) / W) * (1 / W)) < 1 := by
      calc δ s * (deriv smoothTransition ((t - R) / W) * (1 / W))
          ≤ D * (M * (1 / W)) := mul_le_mul (hδD _)
            (mul_le_mul_of_nonneg_right (hM _).2 (by positivity))
            (mul_nonneg (hM _).1 (by positivity)) hD
        _ < 1 := by rw [← mul_assoc, mul_one_div, div_lt_one hW]; linarith
    linarith [mul_sub (δ s) (deriv smoothTransition ((t - a s) / w) * (1 / w))
      (deriv smoothTransition ((t - R) / W) * (1 / W))]
  obtain ⟨θ, hθ, hθ', hslope, hθp⟩ := exists_homeomorph_shear hg hb hd
  have hle : ∀ p : ℝ × ℝ, 0 ≤ g p ∧ g p ≤ δ p.1 := by
    refine fun p => ⟨mul_nonneg (hδ0 _) (sub_nonneg.2 ?_), mul_le_of_le_one_right (hδ0 _) (by
      linarith [smoothTransition.le_one ((p.2 - a p.1) / w),
        smoothTransition.nonneg ((p.2 - R) / W)])⟩
    rcases le_or_gt p.2 R with h | h
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)]
      exact smoothTransition.nonneg _
    · rw [smoothTransition.one_of_one_le
        (show 1 ≤ (p.2 - a p.1) / w from (one_le_div hw).2 (by linarith [haR p.1]))]
      exact smoothTransition.le_one _
  refine ⟨θ, R + W, hθ, hθ', fun p => by rw [hθp], fun p hp => ?_, fun p hp => ?_,
    fun p hp hp' => ?_, fun p hp => ?_, hslope, fun p => by
      rw [hθp]; exact ⟨le_add_of_nonneg_right (hle p).1, by
        simpa using (hle p).2⟩⟩ <;> rw [hθp] <;> simp only [g]
  · simp [hp]
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [haR p.1]) hW.le)]
    simp
  · rw [smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)]
    simp
  · rw [smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith [haR p.1])),
      smoothTransition.one_of_one_le ((one_le_div hW).2 (by linarith))]
    simp

/-- A smooth profile that is `L` far to the left, `L'` far to the right, `D` between `a` and `b`,
and nowhere below the smaller of `D` and its value at the end of the same side. -/
theorem exists_smoothProfile {L L' a b D : ℝ} (hab : a ≤ b) (hL : L ≤ D) (hL' : L' ≤ D) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧ (∀ s, s ≤ a - 1 → ℓ s = L) ∧ (∀ s, b + 1 ≤ s → ℓ s = L') ∧
      (∀ s ∈ Icc a b, ℓ s = D) ∧ (∀ s, s ≤ a → L ≤ ℓ s) ∧ (∀ s, b ≤ s → L' ≤ ℓ s) ∧
      ∀ s, ℓ s ≤ D := by
  refine ⟨fun s => D - (D - L) * smoothTransition (a - s) - (D - L') * smoothTransition (s - b),
    ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s => ?_⟩
  · exact ((contDiff_const.sub (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id)))).sub (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))))
  · simp [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ a - s by linarith),
      smoothTransition.zero_of_nonpos (show s - b ≤ 0 by linarith)]
  · simp [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s - b by linarith),
      smoothTransition.zero_of_nonpos (show a - s ≤ 0 by linarith)]
  · simp [smoothTransition.zero_of_nonpos (show s - b ≤ 0 by linarith [hs.2]),
      smoothTransition.zero_of_nonpos (show a - s ≤ 0 by linarith [hs.1])]
  · simp only [smoothTransition.zero_of_nonpos (show s - b ≤ 0 by linarith), mul_zero, sub_zero]
    nlinarith [smoothTransition.le_one (a - s)]
  · simp only [smoothTransition.zero_of_nonpos (show a - s ≤ 0 by linarith), mul_zero, sub_zero]
    nlinarith [smoothTransition.le_one (s - b)]
  · nlinarith [smoothTransition.nonneg (a - s), smoothTransition.nonneg (s - b)]

end Canon

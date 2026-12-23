/-
Integrals in coordinates on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartVector

/-!
# Integrals over normal discs in coordinates

In coordinates on the normal discs of a holomorphic curve the volume is bounded above and below. So
inequalities between integrals over the single discs give inequalities between integrals over tubes,
and the constant does not depend on the coordinates.

## Main results

* `SeibergWitten.VortexSurface.IsDiscChart.foot_eq`: the centres of the discs.
* `SeibergWitten.VortexSurface.exists_integral_chart_le`: the integrals.
-/

open Manifold MeasureTheory Metric Set EmbeddedContact MonopoleFloer SeibergWitten.LargeField
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d r K : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)

namespace IsDiscChart

variable {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y}
  (h : IsDiscChart he u v σ foot R r K c A V S Φ) {x : ℂ × ℂ}

include hn1 hv1 hσ h

/-- The second coordinate has the length of the section. -/
theorem norm_eq (hx : x ∈ S ×ˢ ball 0 r) : ‖σ (Φ x).1 (Φ x).2‖ = ‖x.2‖ := by
  have hp := h.bijOn.mapsTo hx
  rw [← norm_sectionCoordinate hn1 hv1 hσ.imQ_mul (h.norm_cutSection _ hp.1 hp.2),
    h.coordinate_eq x hx]

include hd hrd

/-- The centres of the normal discs. -/
theorem foot_eq (hx : x ∈ S ×ˢ ball 0 r) : foot (Φ x) = Φ (x.1, 0) := by
  have hp := h.bijOn.mapsTo hx
  have h1 := hd.eq_zero (Φ x) (hp.1.trans_le hrd)
  have h2 := hd.eq_self _ h1
  have h3 : foot (Φ x) ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} :=
    ⟨by rw [h1, norm_zero]; exact (norm_nonneg _).trans_lt hp.1, by rw [h2]; exact hp.2⟩
  obtain ⟨y, hy, hyx⟩ := h.bijOn.surjOn h3
  have h4 := h.norm_eq hn1 hv1 hσ hy
  have h5 := h.base_eq y hy
  rw [hyx, h1, norm_zero, eq_comm, norm_eq_zero] at h4
  rw [hyx, h2, h.base_eq x hx] at h5
  rw [← hyx]
  exact congrArg Φ (Prod.ext h5.symm h4)

omit hrd in
/-- Functions of the centres with compact support, times continuous functions. -/
theorem integrableOn_mul {β : ℝ × Y → ℝ} {φ : ℂ × ℂ → ℝ} {s : ℝ} (hs : s < r) (hβ : Continuous β)
    (hβc : HasCompactSupport β) (hβV : tsupport β ⊆ V) (hφ : ContinuousOn φ (S ×ˢ ball 0 r)) :
    IntegrableOn (fun x : ℂ × ℂ => β (Φ (x.1, 0)) * φ x) (S ×ˢ ball 0 s) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 (hs.le.trans hr), prod_empty]
    exact integrableOn_empty
  have h1 : ContinuousOn (fun x : ℂ × ℂ => β (Φ (x.1, 0)) * φ x) (S ×ˢ ball 0 r) :=
    (hβ.comp_continuousOn (h.contMDiffOn.continuousOn.comp (by fun_prop) fun x hx =>
      ⟨hx.1, mem_ball_self hr⟩)).mul hφ
  let B := (fun p : ℝ × Y => A p.1 p.2) '' (tsupport β ∩ {p | σ p.1 p.2 = 0})
  have hB : IsCompact B := (hβc.isCompact.inter_right
    (isClosed_eq hσ.contMDiff.continuous continuous_const)).image h.contMDiff.continuous
  have hBS : B ⊆ S := by
    rintro _ ⟨q, ⟨hq, h0 : σ q.1 q.2 = 0⟩, rfl⟩
    have h2 := hd.eq_self q h0
    obtain ⟨x, hx, hxq⟩ := h.bijOn.surjOn
      (show q ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} from
        ⟨by rwa [h0, norm_zero], by rw [h2]; exact hβV hq⟩)
    have h3 := h.base_eq x hx
    rw [hxq, h2] at h3
    exact (congrArg (· ∈ S) h3).mpr hx.1
  refine ((h1.mono (prod_mono hBS (closedBall_subset_ball hs))).integrableOn_compact
    (hB.prod (isCompact_closedBall 0 s))).of_forall_sdiff_eq_zero
      (h.isOpen_base.prod isOpen_ball).measurableSet fun x hx => ?_
  have h2 : (x.1, (0 : ℂ)) ∈ S ×ˢ ball 0 r := ⟨hx.1.1, mem_ball_self hr⟩
  have h3 : β (Φ (x.1, 0)) = 0 := by
    by_contra h3
    have h4 : σ (Φ (x.1, 0)).1 (Φ (x.1, 0)).2 = 0 := by
      rw [← norm_eq_zero, h.norm_eq hn1 hv1 hσ h2, norm_zero]
    have h5 := h.base_eq _ h2
    rw [hd.eq_self _ h4] at h5
    exact hx.2 ⟨⟨_, ⟨subset_tsupport β h3, h4⟩, h5⟩, ball_subset_closedBall hx.1.2⟩
  rw [h3, zero_mul]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Integrals over tubes in coordinates. -/
theorem setIntegral_eq (h0 : ∀ x ∈ S ×ˢ ball 0 r, (boxMatrix he Φ x).det ≠ 0) {β F : ℝ × Y → ℝ}
    {s : ℝ} (hs : s ≤ r) (hβ : Continuous β) (hβV : tsupport β ⊆ V)
    (hF : ContinuousOn F {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V}) :
    ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < s}, β (foot p) * F p ∂(volume.prod (frameVolume e)) =
      ∫ x in S ×ˢ ball 0 s, β (Φ (x.1, 0)) * (|(boxMatrix he Φ x).det| * F (Φ x)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hσc := hσ.contMDiff.continuous.norm
  have hsub : S ×ˢ ball (0 : ℂ) s ⊆ S ×ˢ ball 0 r := prod_mono_right (ball_subset_ball hs)
  have hW : MeasurableSet {p : ℝ × Y | ‖σ p.1 p.2‖ < s ∧ foot p ∈ V} :=
    ((hd.contMDiffOn.continuousOn.mono fun p (hp : ‖σ p.1 p.2‖ < s) =>
      hp.trans_le (hs.trans hrd)).isOpen_inter_preimage (isOpen_lt hσc continuous_const)
        h.isOpen).measurableSet
  have himg : Φ '' (S ×ˢ ball 0 s) = {p : ℝ × Y | ‖σ p.1 p.2‖ < s ∧ foot p ∈ V} := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, (h.bijOn.mapsTo (hsub hx)).2⟩
      rw [h.norm_eq hn1 hv1 hσ (hsub hx)]
      exact mem_ball_zero_iff.1 hx.2
    · rintro ⟨hp, hpV⟩
      obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn
        (show p ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} from ⟨hp.trans_le hs, hpV⟩)
      rw [h.norm_eq hn1 hv1 hσ hx] at hp
      exact ⟨x, ⟨hx.1, mem_ball_zero_iff.2 hp⟩, rfl⟩
  have hg : ContinuousOn (fun p => β (foot p) * F p)
      {p : ℝ × Y | ‖σ p.1 p.2‖ < s ∧ foot p ∈ V} :=
    (hβ.comp_continuousOn (hd.contMDiffOn.continuousOn.mono fun p hp =>
      hp.1.trans_le (hs.trans hrd))).mul (hF.mono fun p hp => ⟨hp.1.trans_le hs, hp.2⟩)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_lt hσc continuous_const).measurableSet (fun p hp => hp.1 :
      {p : ℝ × Y | ‖σ p.1 p.2‖ < s ∧ foot p ∈ V} ⊆ {p | ‖σ p.1 p.2‖ < s}) fun p hp => ?_, ← himg,
    setIntegral_image_eq he (h.isOpen_base.prod isOpen_ball) h.contMDiffOn
      (h.isOpen_base.prod isOpen_ball).measurableSet hsub (h.bijOn.injOn.mono hsub)
      (fun p hp => injective_boxDeriv_of_det_ne_zero he (h0 p (hsub hp)))
      (himg ▸ hg.aestronglyMeasurable hW)]
  · refine setIntegral_congr_fun (h.isOpen_base.prod isOpen_ball).measurableSet fun x hx => ?_
    simp only [h.foot_eq hn1 hv1 hσ hd hrd (hsub hx), smul_eq_mul]
    ring
  · rw [image_eq_zero_of_notMem_tsupport fun h => hp.2 ⟨hp.1, hβV h⟩, zero_mul]

end IsDiscChart

variable [CompactSpace Y]

include hn hn1 hv hvl hv1 hσ hd hrd

/-- **The volume in coordinates** on normal discs is bounded above and below. -/
theorem exists_det_chart_bounds : ∃ C, 0 < C ∧ ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)}
    {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y}, IsDiscChart he u v σ foot R r K c A V S Φ →
    ∀ x ∈ S ×ˢ ball 0 r,
      |(boxMatrix he Φ x).det| ≤ C ∧ 1 ≤ C * |(boxMatrix he Φ x).det| := by
  obtain ⟨K₁, hK₁, h1⟩ :=
    exists_norm_pathDeriv_sectionCoordinate_sub_le (e := e) hn hn1 hv hv1 hvl hσ.contMDiff
  obtain ⟨K₂, hK₂⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨K₃, hK₃⟩ := hd.exists_le []
  have hK₂0 : 0 ≤ K₂ := zero_le_one.trans hK₂.one_le
  obtain ⟨C, hC, h2⟩ := exists_det_boxMatrix_bounds (2 * |K| + |K| * |K₃| + (K₁ * |r| + K₂))
  refine ⟨C, hC, fun {c A V S Φ} h x hx => h2 he (fun b =>
    (pathDeriv e A (foot (Φ x)).1 (foot (Φ x)).2 (R (Φ x).1 (Φ x).2 b),
      pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 b)) (fun a => ?_) fun b =>
        ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, h.chartVector_eq hx hσ.contMDiff hn hv hd hrd b⟩⟩
  · refine (h.norm_chartVector_le hx hσ.contMDiff hn hv hd hrd a).trans ?_
    have h3 := mul_le_mul (le_abs_self K) (add_le_add (norm_fst_le a) (norm_snd_le a))
      (by positivity) (abs_nonneg K)
    have h4 : 0 ≤ (|K| * |K₃| + (K₁ * |r| + K₂)) * ‖a‖ := by positivity
    linarith
  · have hp := h.bijOn.mapsTo hx
    have h3 := hd.eq_zero (Φ x) (hp.1.trans_le hrd)
    have h4 := h.norm_pathDeriv_le (Φ x) hp.1 hp.2 (R (Φ x).1 (Φ x).2 b)
    have h5 := (R (Φ x).1 (Φ x).2).le_of_opNorm_le
      ((hK₃ _ _ (hp.1.trans_le hrd)).trans (le_abs_self K₃)) b
    have h6 := mul_le_mul (le_abs_self K) h5 (norm_nonneg _) (abs_nonneg K)
    have h7 : 0 ≤ (2 * |K| + (K₁ * |r| + K₂)) * ‖b‖ := by positivity
    linarith
  · have hp := h.bijOn.mapsTo hx
    have h3 := h1 c h.norm_eq_one (Φ x).1 (Φ x).2 b
    have h4 := norm_spinorQuotient_eq (hv1 (Φ x).1 (Φ x).2) (hn1 (Φ x).2)
      (imQ_mul_cutSection (c := c) hn1 hv1) (h.norm_cutSection _ hp.1 hp.2)
        (pathDeriv e σ (Φ x).1 (Φ x).2 b)
    have h5 : ‖alphaPart (v (Φ x).1 (Φ x).2) (direction he u (Φ x).2)
        (pathDeriv e σ (Φ x).1 (Φ x).2 b)‖ ≤ ‖pathDeriv e σ (Φ x).1 (Φ x).2 b‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq (φ := pathDeriv e σ (Φ x).1 (Φ x).2 b) (hv1 (Φ x).1 (Φ x).2) (hn1 (Φ x).2)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h6 := hK₂.norm_deriv_le (Φ x).1 (Φ x).2 b
    have h7 : K₁ * ‖σ (Φ x).1 (Φ x).2‖ * ‖b‖ ≤ K₁ * |r| * ‖b‖ := by
      gcongr
      exact hp.1.le.trans (le_abs_self r)
    have h8 : 0 ≤ (2 * |K| + |K| * |K₃|) * ‖b‖ := by positivity
    have h9 := norm_le_norm_add_norm_sub' (pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1
      (Φ x).2 b) (spinorQuotient (direction he u (Φ x).2) (cutSection he u v c (Φ x).1 (Φ x).2)
        (pathDeriv e σ (Φ x).1 (Φ x).2 b))
    linarith

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Integrals over tubes** in terms of the integrals over the single discs. The constant does not
depend on the coordinates. -/
theorem exists_integral_chart_le : ∃ C, 0 ≤ C ∧
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ {β F G : ℝ × Y → ℝ} {s s' : ℝ}, s < r → s' < r →
    Continuous β → HasCompactSupport β → tsupport β ⊆ V → (∀ p, 0 ≤ β p) → (∀ p, 0 ≤ F p) →
    (∀ p, 0 ≤ G p) → ContinuousOn F {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} →
    ContinuousOn G {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} →
    (∀ b ∈ S, ∫ z in ball 0 s, F (Φ (b, z)) ≤ ∫ z in ball 0 s', G (Φ (b, z))) →
      ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < s}, β (foot p) * F p ∂(volume.prod (frameVolume e)) ≤
        C * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < s'}, β (foot p) * G p
          ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, hC, hdet⟩ := exists_det_chart_bounds (K := K) hn hn1 hv hvl hv1 hσ hd hrd
  refine ⟨C ^ 2, by positivity, fun {c A V S Φ} h {β F G s s'} hs hs' hβ hβc hβV hβ0 hF0 hG0 hF hG
    hFG => ?_⟩
  have h0 (x : ℂ × ℂ) (hx : x ∈ S ×ˢ ball 0 r) : (boxMatrix he Φ x).det ≠ 0 := fun h0 => by
    have h1 := (hdet h x hx).2
    rw [h0, abs_zero, mul_zero] at h1
    linarith
  rw [h.setIntegral_eq hn1 hv1 hσ hd hrd h0 hs.le hβ hβV hF,
    h.setIntegral_eq hn1 hv1 hσ hd hrd h0 hs'.le hβ hβV hG]
  have hm (s : ℝ) : MeasurableSet (S ×ˢ ball (0 : ℂ) s) :=
    (h.isOpen_base.prod isOpen_ball).measurableSet
  have hD : ContinuousOn (fun x => |(boxMatrix he Φ x).det|) (S ×ˢ ball 0 r) :=
    (continuousOn_det_boxMatrix he (h.isOpen_base.prod isOpen_ball) h.contMDiffOn).abs
  have hF' : ContinuousOn (fun x => F (Φ x)) (S ×ˢ ball 0 r) :=
    hF.comp h.contMDiffOn.continuousOn h.bijOn.mapsTo
  have hG' : ContinuousOn (fun x => G (Φ x)) (S ×ˢ ball 0 r) :=
    hG.comp h.contMDiffOn.continuousOn h.bijOn.mapsTo
  have hI {φ : ℂ × ℂ → ℝ} {s : ℝ} (hs : s < r) (hφ : ContinuousOn φ (S ×ˢ ball 0 r)) :=
    h.integrableOn_mul hn1 hv1 hσ hd hs hβ hβc hβV hφ
  have hI' {φ : ℂ × ℂ → ℝ} {s : ℝ} (hs : s < r) (hφ : ContinuousOn φ (S ×ˢ ball 0 r)) :
      IntegrableOn (fun b => ∫ z in ball 0 s, β (Φ (b, 0)) * φ (b, z)) S ∧
      ∫ x in S ×ˢ ball 0 s, β (Φ (x.1, 0)) * φ x =
        ∫ b in S, ∫ z in ball 0 s, β (Φ (b, 0)) * φ (b, z) := by
    have h1 := hI hs hφ
    rw [Measure.volume_eq_prod] at h1 ⊢
    refine ⟨?_, setIntegral_prod _ h1⟩
    rw [IntegrableOn, ← Measure.prod_restrict] at h1
    exact h1.integral_prod_left
  calc _ ≤ ∫ x in S ×ˢ ball 0 s, C * (β (Φ (x.1, 0)) * F (Φ x)) := by
        refine setIntegral_mono_on (hI hs (hD.mul hF')) ((hI hs hF').const_mul C) (hm s)
          fun x hx => ?_
        have h1 := (hdet h x (prod_mono_right (ball_subset_ball hs.le) hx)).1
        linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (hβ0 (Φ (x.1, 0))) (hF0 (Φ x)))]
    _ = C * ∫ b in S, ∫ z in ball 0 s, β (Φ (b, 0)) * F (Φ (b, z)) := by
        rw [integral_const_mul, (hI' hs hF').2]
    _ ≤ C * ∫ b in S, ∫ z in ball 0 s', β (Φ (b, 0)) * G (Φ (b, z)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hI' hs hF').1 (hI' hs' hG').1
          h.isOpen_base.measurableSet fun b hb => ?_) hC.le
        rw [integral_const_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hFG b hb) (hβ0 _)
    _ = C * ∫ x in S ×ˢ ball 0 s', β (Φ (x.1, 0)) * G (Φ x) := by rw [(hI' hs' hG').2]
    _ ≤ C * ∫ x in S ×ˢ ball 0 s',
          C * (β (Φ (x.1, 0)) * (|(boxMatrix he Φ x).det| * G (Φ x))) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hI hs' hG')
          ((hI hs' (hD.mul hG')).const_mul C) (hm s') fun x hx => ?_) hC.le
        have h1 := (hdet h x (prod_mono_right (ball_subset_ball hs'.le) hx)).2
        linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (hβ0 (Φ (x.1, 0))) (hG0 (Φ x)))]
    _ = _ := by
        rw [integral_const_mul]
        ring

end SeibergWitten.VortexSurface

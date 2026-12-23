/-
Holomorphic curves in a collar are bounded.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Stokes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnergy

/-!
# Holomorphic curves in a collar are bounded

A holomorphic curve in the collar of a curve stays near this curve, so it can only move along it.
Its area is bounded, because the area form has a bounded primitive. So it moves by a bounded amount
on the boundary of suitable rectangles, and inside by the maximum principle.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_norm_le`
-/

open Complex EmbeddedContact.Ends MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {u : ℝ × ℝ → ℂ} {O : Set (ℝ × ℝ)} {K s₁ s₂ t₁ t₂ : ℝ}

/-- The area between the derivatives of a map of the plane. -/
private def area (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ :=
  (conj (fderiv ℝ u x (1, 0)) * fderiv ℝ u x (0, 1)).im

/-- The sum of the lengths of the derivatives of a map of the plane. -/
private def speed (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ :=
  ‖fderiv ℝ u x (1, 0)‖ + ‖fderiv ℝ u x (0, 1)‖

/-- **Stokes' theorem** for the form `g dh` on a rectangle, where `g` vanishes on the boundary. -/
private theorem integral_nonpos (hO : IsOpen O) {g h F : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g O)
    (hh : ContDiffOn ℝ ∞ h O) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (hR : Icc s₁ s₂ ×ˢ Icc t₁ t₂ ⊆ O)
    (h1 : ∀ t ∈ Icc t₁ t₂, g (s₁, t) = 0 ∧ g (s₂, t) = 0)
    (h2 : ∀ s ∈ Icc s₁ s₂, g (s, t₁) = 0 ∧ g (s, t₂) = 0) (hF : ContinuousOn F O)
    (hFg : ∀ x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, F x ≤ fderiv ℝ g x (1, 0) * fderiv ℝ h x (0, 1) -
      fderiv ℝ g x (0, 1) * fderiv ℝ h x (1, 0)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc t₁ t₂, F x ≤ 0 := by
  have hh' : ContDiffOn ℝ 1 (fderiv ℝ h) O := hh.fderiv_of_isOpen hO (by norm_cast)
  refine (integral_le_sides (β := fun x => g x • fderiv ℝ h x) hs ht (fun x hx =>
    (hg.smul hh').contDiffAt (hO.mem_nhds (hR hx)))
    ((hF.mono hR).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) fun x hx => ?_).trans
      (le_of_eq ?_)
  · have hx' := hR hx
    have h3 := ((hg.contDiffAt (hO.mem_nhds hx')).differentiableAt one_ne_zero).hasFDerivAt
    have h4 := ((hh'.contDiffAt (hO.mem_nhds hx')).differentiableAt one_ne_zero).hasFDerivAt
    have h5 : IsSymmSndFDerivAt ℝ h x := (hh.contDiffAt (hO.mem_nhds hx')).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    refine (hFg x hx).trans (le_of_eq ?_)
    have h6 : fderiv ℝ (fun x => g x • fderiv ℝ h x) x = _ := (h3.smul h4).fderiv
    rw [h6]
    simp [h5.eq (0, 1) (1, 0)]
  · have h3 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (h : ∀ t ∈ Icc a b, f t = 0) :
        ∫ t in a..b, f t = 0 := by
      rw [intervalIntegral.integral_congr (g := 0) fun t ht => h t (uIcc_of_le hab ▸ ht)]
      exact intervalIntegral.integral_zero
    rw [sides, h3 ht fun t ht => by simp [(h1 t ht).2], h3 ht fun t ht => by simp [(h1 t ht).1],
      h3 hs fun t ht => by simp [(h2 t ht).2], h3 hs fun t ht => by simp [(h2 t ht).1]]
    simp

/-- The derivatives of the real part and the imaginary part. -/
private theorem fderiv_re_im (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) {x : ℝ × ℝ} (hx : x ∈ O)
    (v : ℝ × ℝ) : fderiv ℝ (fun x => (u x).re) x v = (fderiv ℝ u x v).re ∧
      fderiv ℝ (fun x => (u x).im) x v = (fderiv ℝ u x v).im := by
  have h := ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 : fderiv ℝ (fun x => (u x).re) x = _ := (reCLM.hasFDerivAt.comp x h).fderiv
  have h2 : fderiv ℝ (fun x => (u x).im) x = _ := (imCLM.hasFDerivAt.comp x h).fderiv
  simp [h1, h2]

/-- **The maximum principle** for the real part of a map whose derivatives are controlled by the
area between them. -/
private theorem re_le_of_sides (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (hK : 0 < K)
    (hA : ∀ x ∈ O, speed u x ^ 2 ≤ K * area u x) (hs : s₁ < s₂) (ht : t₁ < t₂)
    (hR : Icc s₁ s₂ ×ˢ Icc t₁ t₂ ⊆ O) {B : ℝ}
    (h1 : ∀ t ∈ Icc t₁ t₂, (u (s₁, t)).re ≤ B ∧ (u (s₂, t)).re ≤ B)
    (h2 : ∀ s ∈ Icc s₁ s₂, (u (s, t₁)).re ≤ B ∧ (u (s, t₂)).re ≤ B) {x : ℝ × ℝ}
    (hx : x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂) : (u x).re ≤ B := by
  let φ (x : ℝ) : ℝ := ‖x‖ ^ (3 : ℝ) + x ^ 3
  have hφ : ContDiff ℝ 1 φ := (contDiff_norm_rpow (by norm_num)).add (contDiff_id.pow 3)
  have hφ' (x : ℝ) : HasDerivAt φ (3 * x * (|x| + x)) x := by
    refine ((hasDerivAt_norm_rpow x (by norm_num)).add (hasDerivAt_pow 3 x)).congr_deriv ?_
    norm_num
    ring
  have hφ0 {x : ℝ} : φ x = 0 ↔ x ≤ 0 := by
    have h3 : φ x = |x| ^ 3 + x ^ 3 := by
      simp only [φ, Real.norm_eq_abs]
      norm_cast
    rw [h3]
    refine ⟨fun h => ?_, fun h => by rw [abs_of_nonpos h]; ring⟩
    by_contra! h4
    exact h.not_gt (by positivity)
  let X (x : ℝ × ℝ) : ℝ := (u x).re - B
  let c (x : ℝ × ℝ) : ℝ := 3 * X x * (|X x| + X x)
  have hX : ContDiffOn ℝ ∞ X O := (reCLM.contDiff.comp_contDiffOn hu).sub contDiffOn_const
  have hc (x : ℝ × ℝ) : 0 ≤ c x := by
    simp only [c]
    rcases le_total (X x) 0 with h | h
    · rw [abs_of_nonpos h, neg_add_cancel, mul_zero]
    · positivity
  have hg' {x : ℝ × ℝ} (hx : x ∈ O) (v : ℝ × ℝ) :
      fderiv ℝ (φ ∘ X) x v = c x * (fderiv ℝ u x v).re := by
    have h3 := ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h4 : fderiv ℝ (φ ∘ X) x = _ := ((hφ' (X x)).comp_hasFDerivAt x
      ((reCLM.hasFDerivAt.comp x h3).sub_const B)).fderiv
    simp [h4, c]
  have hs' : ContDiffOn ℝ ∞ (fun x => (u x).im) O := imCLM.contDiff.comp_contDiffOn hu
  have hu' (v : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ u x v) O :=
    (hu.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hF : ContinuousOn (fun x => c x * area u x) O := by
    have h3 := hX.continuousOn
    have h4 := hu' (1, 0)
    have h5 := hu' (0, 1)
    exact (((continuousOn_const.mul h3).mul (h3.abs.add h3))).mul
      (continuous_im.comp_continuousOn ((continuous_conj.comp_continuousOn h4).mul h5))
  have hA0 {x : ℝ × ℝ} (hx : x ∈ O) : 0 ≤ area u x :=
    (mul_nonneg_iff_of_pos_left hK).1 ((sq_nonneg _).trans (hA x hx))
  have key : ∫ x in Icc s₁ s₂ ×ˢ Icc t₁ t₂, c x * area u x ≤ 0 := by
    refine integral_nonpos hO (hφ.comp_contDiffOn (hX.of_le (by norm_cast))) hs' hs.le ht.le hR
      (fun t ht => ?_) (fun s hs => ?_) hF fun x hx => ?_
    · simpa [hφ0, X] using h1 t ht
    · simpa [hφ0, X] using h2 s hs
    · have h3 := fderiv_re_im hO hu (hR hx)
      rw [hg' (hR hx), hg' (hR hx), (h3 _).2, (h3 _).2]
      refine le_of_eq ?_
      simp [area]
      ring
  have hR' : MeasurableSet (Icc s₁ s₂ ×ˢ Icc t₁ t₂) := measurableSet_Icc.prod measurableSet_Icc
  have h0 : EqOn (fun x => c x * area u x) 0 (Icc s₁ s₂ ×ˢ Icc t₁ t₂) := by
    have h3 : 0 ≤ᵐ[volume.restrict (Icc s₁ s₂ ×ˢ Icc t₁ t₂)] fun x => c x * area u x :=
      (ae_restrict_iff' hR').2 (.of_forall fun x hx => mul_nonneg (hc x) (hA0 (hR hx)))
    refine Measure.eqOn_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae h3
      ((hF.mono hR).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).1
        (key.antisymm (integral_nonneg_of_ae h3))) (hF.mono hR) continuousOn_const ?_
    rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo hs.ne,
      closure_Ioo ht.ne]
  have h3 {x : ℝ × ℝ} (hx : x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂) : fderiv ℝ (φ ∘ X) x = 0 := by
    have h4 (v : ℝ × ℝ) (hv : ‖fderiv ℝ u x v‖ ≤ speed u x) : fderiv ℝ (φ ∘ X) x v = 0 := by
      rw [hg' (hR hx)]
      rcases mul_eq_zero.1 (h0 hx) with h | h
      · rw [h, zero_mul]
      · have h5 := hA x (hR hx)
        rw [h, mul_zero] at h5
        rw [norm_le_zero_iff.1 (hv.trans (pow_eq_zero_iff two_ne_zero |>.1
          (h5.antisymm (sq_nonneg _))).le), zero_re, mul_zero]
    ext
    · simpa using h4 (1, 0) (le_add_of_nonneg_right (norm_nonneg _))
    · simpa using h4 (0, 1) (le_add_of_nonneg_left (norm_nonneg _))
  have h4 := ((convex_Icc s₁ s₂).prod (convex_Icc t₁ t₂)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := φ ∘ X) (C := 0) (fun y hy => (hφ.contDiffAt.comp y ((hX.contDiffAt
      (hO.mem_nhds (hR hy))).of_le (by norm_cast))).differentiableAt one_ne_zero)
    (fun y hy => by rw [h3 hy, norm_zero]) (x := (s₁, x.2)) ⟨left_mem_Icc.2 hs.le, hx.2⟩ hx
  have h5 : φ (X (s₁, x.2)) = 0 := hφ0.2 (sub_nonpos.2 (h1 _ hx.2).1)
  rw [zero_mul, Function.comp_apply, Function.comp_apply, h5, sub_zero, norm_le_zero_iff, hφ0] at h4
  exact sub_nonpos.1 h4

/-- The speed is continuous. -/
private theorem continuousOn_speed (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) :
    ContinuousOn (speed u) O := by
  have h (v : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ u x v) O :=
    (hu.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  exact (h _).norm.add (h _).norm

/-- **The energy is bounded**, if the imaginary part is: the area form has a bounded primitive. -/
private theorem exists_integral_speed_le {ε a b c r : ℝ} (hK : 0 < K) (hac : a < c) (hcr : c ≤ r)
    (hrb : r < b) : ∃ C : ℝ, ∀ {u : ℝ × ℝ → ℂ} {O : Set (ℝ × ℝ)}, IsOpen O → ContDiffOn ℝ ∞ u O →
      (∀ x ∈ O, speed u x ^ 2 ≤ K * area u x) → (∀ x ∈ O, |(u x).im| ≤ ε) →
      Icc (-2) 2 ×ˢ Icc a b ⊆ O → ∫ x in Icc (-1) 1 ×ˢ Icc c r, speed u x ≤ C := by
  let p (x : ℝ × ℝ) : ℝ := (4 - x.1 ^ 2) * ((x.2 - a) * (b - x.2))
  have hp : ContDiff ℝ ∞ p := by fun_prop
  set R : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc a b
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hRc.exists_bound_of_continuousOn (hp.continuous_fderiv (by simp)).continuousOn
  set k : ℝ := 3 * ((c - a) * (b - r))
  have hk : 0 < k := mul_pos three_pos (mul_pos (sub_pos.2 hac) (sub_pos.2 hrb))
  have hpk (x : ℝ × ℝ) (hx : x ∈ Icc (-1) 1 ×ˢ Icc c r) : k ≤ p x := by
    have h1 : 3 ≤ 4 - x.1 ^ 2 := by nlinarith [hx.1.1, hx.1.2]
    have h2 : c - a ≤ x.2 - a := by linarith [hx.2.1]
    have h3 : b - r ≤ b - x.2 := by linarith [hx.2.2]
    exact mul_le_mul h1 (mul_le_mul h2 h3 (sub_pos.2 hrb).le ((sub_pos.2 hac).le.trans h2))
      (mul_nonneg (sub_pos.2 hac).le (sub_pos.2 hrb).le) (by linarith)
  set D : ℝ := 1 + 4 * K ^ 2 * (ε * M) ^ 2 / k ^ 2 with hD
  refine ⟨D * volume.real R, fun {u O} hO hu hA hε hR => ?_⟩
  have hN := continuousOn_speed hO hu
  let F (x : ℝ × ℝ) : ℝ := p x ^ 2 * speed u x ^ 2 / (2 * K) - 2 * K * (ε * M) ^ 2
  have hF : ContinuousOn F O :=
    (((hp.continuous.pow 2).continuousOn.mul (hN.pow 2)).div_const _).sub continuousOn_const
  have h1 : ∫ x in R, F x ≤ 0 := by
    refine integral_nonpos hO (g := fun x => -(p x ^ 2 * (u x).im)) (h := fun x => (u x).re)
      ((((hp.pow 2).contDiffOn.mul (imCLM.contDiff.comp_contDiffOn hu)).neg).of_le (by norm_cast))
      (reCLM.contDiff.comp_contDiffOn hu) (by norm_num) (hac.le.trans (hcr.trans hrb.le)) hR
      (fun t _ => by norm_num [p]) (fun s _ => by simp [p]) hF fun x hx => ?_
    have h2 (v : ℝ × ℝ) : fderiv ℝ (fun x => -(p x ^ 2 * (u x).im)) x v =
        -(2 * p x * fderiv ℝ p x v * (u x).im + p x ^ 2 * (fderiv ℝ u x v).im) := by
      have h3 := ((hu.contDiffAt (hO.mem_nhds (hR hx))).differentiableAt (by simp)).hasFDerivAt
      have h4 : fderiv ℝ (fun x => -(p x ^ 2 * (u x).im)) x = _ :=
        ((((hp.differentiable (by simp) x).hasFDerivAt).pow 2).mul
          (imCLM.hasFDerivAt.comp x h3)).neg.fderiv
      rw [h4]
      simp
      ring
    rw [h2, h2, (fderiv_re_im hO hu (hR hx) _).1, (fderiv_re_im hO hu (hR hx) _).1]
    have h3 (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |fderiv ℝ p x v| ≤ M := by
      simpa [hv] using ((fderiv ℝ p x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg v))
    have h4 : |p x * (u x).im * (fderiv ℝ p x (1, 0) * (fderiv ℝ u x (0, 1)).re -
        fderiv ℝ p x (0, 1) * (fderiv ℝ u x (1, 0)).re)| ≤ |p x| * ε * (M * speed u x) := by
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (h3 (1, 0) (by simp))
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hε x (hR hx)) (abs_nonneg _)) ?_ (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hε x (hR hx))))
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, speed, add_comm ‖_‖, mul_add]
      exact add_le_add (mul_le_mul (h3 _ (by simp)) (abs_re_le_norm _) (abs_nonneg _) hM0)
        (mul_le_mul (h3 _ (by simp)) (abs_re_le_norm _) (abs_nonneg _) hM0)
    have h5 : speed u x ^ 2 / K ≤ area u x := (div_le_iff₀' hK).2 (hA x (hR hx))
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (p x))
    have h7 : 0 ≤ (|p x| * speed u x - 2 * K * (ε * M)) ^ 2 / (2 * K) := by positivity
    have h8 : (|p x| * speed u x - 2 * K * (ε * M)) ^ 2 / (2 * K) =
        p x ^ 2 * speed u x ^ 2 / (2 * K) - 2 * (|p x| * ε * (M * speed u x)) +
          2 * K * (ε * M) ^ 2 := by
      rw [← sq_abs (p x)]
      field_simp
      ring
    have h9 : p x ^ 2 * (speed u x ^ 2 / K) = 2 * (p x ^ 2 * speed u x ^ 2 / (2 * K)) := by
      field_simp
    have h10 : area u x = (fderiv ℝ u x (1, 0)).re * (fderiv ℝ u x (0, 1)).im -
        (fderiv ℝ u x (1, 0)).im * (fderiv ℝ u x (0, 1)).re := by
      simp [area]
      ring
    rw [h9, h10] at h6
    simp only [F]
    linarith [(abs_le.1 h4).2]
  have hR' : MeasurableSet (Icc (-1 : ℝ) 1 ×ˢ Icc c r) := measurableSet_Icc.prod measurableSet_Icc
  have hsub : Icc (-1 : ℝ) 1 ×ˢ Icc c r ⊆ R :=
    prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) (Icc_subset_Icc hac.le hrb.le)
  have hFi : IntegrableOn F R := (hF.mono hR).integrableOn_compact hRc
  have hG (x : ℝ × ℝ) : D + 2 * K / k ^ 2 * F x = 1 + p x ^ 2 * speed u x ^ 2 / k ^ 2 := by
    simp only [F, hD]
    field_simp
    ring
  have hDi : IntegrableOn (fun _ => D) R := integrableOn_const hRc.measure_lt_top.ne
  have hGi : IntegrableOn (fun x => D + 2 * K / k ^ 2 * F x) R := hDi.add (hFi.const_mul _)
  calc ∫ x in Icc (-1) 1 ×ˢ Icc c r, speed u x
      ≤ ∫ x in Icc (-1) 1 ×ˢ Icc c r, (D + 2 * K / k ^ 2 * F x) := by
        refine setIntegral_mono_on (((hN.mono (hsub.trans hR)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc))) (hGi.mono_set hsub) hR' fun x hx => ?_
        rw [hG, mul_div_right_comm]
        have h2 : 1 ≤ p x ^ 2 / k ^ 2 :=
          (one_le_div (by positivity)).2 (pow_le_pow_left₀ hk.le (hpk x hx) 2)
        nlinarith [sq_nonneg (speed u x - 1), sq_nonneg (speed u x)]
    _ ≤ ∫ x in R, (D + 2 * K / k ^ 2 * F x) := by
        refine setIntegral_mono_set hGi (.of_forall fun x => ?_) hsub.eventuallyLE
        simp only [hG]
        positivity
    _ ≤ _ := by
        rw [integral_add hDi (hFi.const_mul _),
          setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm (volume.real R)]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)

/-- On some of the lines the integral is at most the mean. -/
private theorem exists_mem_integral_le {N : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hN : IntegrableOn N (Icc a b ×ˢ Icc c d)) : ∃ s ∈ Icc a b, ∫ t in Icc c d, N (s, t) ≤
      (∫ x in Icc a b ×ˢ Icc c d, N x) / (b - a) := by
  rw [Measure.volume_eq_prod] at hN
  have h1 : IntegrableOn (fun s => ∫ t in Icc c d, N (s, t)) (Icc a b) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hN
    exact hN.integral_prod_left
  obtain ⟨s, hs, h2⟩ := exists_le_setAverage (by simpa using hab) (by simp) h1
  refine ⟨s, hs, h2.trans (le_of_eq ?_)⟩
  rw [setAverage_eq, Measure.volume_eq_prod, setIntegral_prod _ hN,
    Real.volume_real_Icc_of_le hab.le, smul_eq_mul, inv_mul_eq_div]

/-- A path is no longer than the integral of a bound for its speed. -/
private theorem norm_sub_le_integral {f : ℝ → ℂ} {N : ℝ → ℝ} {a b x y : ℝ} (hx : a ≤ x)
    (hxy : x ≤ y) (hy : y ≤ b) (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ N t)
    (hN : ContinuousOn N (Icc a b)) : ‖f y - f x‖ ≤ ∫ t in Icc a b, N t := by
  have hI : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  refine (norm_sub_le_integral_of_norm_deriv_le_of_le hxy
    (fun t ht => (hf t (hI ht)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hf t (hI (Ioo_subset_Icc_self ht))).1.differentiableWithinAt)
    (.of_forall fun t ht => (hf t (hI (Ioo_subset_Icc_self ht))).2)
    ((hN.mono hI).intervalIntegrable_of_Icc hxy)).trans ?_
  rw [intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set (hN.integrableOn_compact isCompact_Icc) ((ae_restrict_iff'
    measurableSet_Icc).2 (.of_forall fun t ht => (norm_nonneg _).trans (hf t ht).2)) hI.eventuallyLE

/-- **The bound at one time**: a map with bounded imaginary part that is bounded at one depth is
bounded at smaller depths. -/
private theorem exists_norm_le_of_depth {ε μ' μ r R B : ℝ} (hK : 0 < K) (hμ : μ' < μ) (hμr : μ < r)
    (hrR : r < R) : ∃ B', ∀ {u : ℝ × ℝ → ℂ}, ContDiffOn ℝ ∞ u (univ ×ˢ Ioo μ' R) →
      (∀ x ∈ univ ×ˢ Ioo μ' R, speed u x ^ 2 ≤ K * area u x) →
      (∀ x ∈ univ ×ˢ Ioo μ' R, |(u x).im| ≤ ε) → (∀ s, |(u (s, r)).re| ≤ B) →
      ∀ t ∈ Icc μ r, ‖u (0, t)‖ ≤ B' := by
  set c : ℝ := (μ' + μ) / 2
  have hc : μ' < c := by simp only [c]; linarith
  have hcμ : c < μ := by simp only [c]; linarith
  obtain ⟨C, hC⟩ := exists_integral_speed_le (ε := ε) (a := (μ' + c) / 2) (c := c) (r := r)
    (b := (r + R) / 2) hK (by linarith) (by linarith) (by linarith)
  refine ⟨B + 2 * C + C / (μ - c) + ε, fun {u} hu hA hε hB t ht => ?_⟩
  set O : Set (ℝ × ℝ) := univ ×ˢ Ioo μ' R
  have hO : IsOpen O := isOpen_univ.prod isOpen_Ioo
  have hcO {s t : ℝ} (ht : t ∈ Icc c r) : (s, t) ∈ O :=
    ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  have hN := continuousOn_speed hO hu
  have hC := hC hO hu hA hε fun x hx => ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  set Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc c r
  have hNQ : IntegrableOn (speed u) Q := (hN.mono fun x hx => hcO hx.2).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have hN0 (x : ℝ × ℝ) : 0 ≤ speed u x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsub {A : Set (ℝ × ℝ)} (hA : A ⊆ Q) : ∫ x in A, speed u x ≤ C :=
    (setIntegral_mono_set hNQ (.of_forall hN0) hA.eventuallyLE).trans hC
  have hC0 : 0 ≤ C := (integral_nonneg hN0).trans hC
  have hd {x : ℝ × ℝ} (hx : x ∈ O) :=
    ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hV {s t : ℝ} (ht : t ∈ Icc c r) :
      ‖u (s, r) - u (s, t)‖ ≤ ∫ t in Icc c r, speed u (s, t) := by
    refine norm_sub_le_integral (f := fun t => u (s, t)) ht.1 ht.2 le_rfl (fun τ hτ => ?_)
      (hN.comp (by fun_prop) fun τ hτ => hcO hτ)
    have h1 := (hd (hcO hτ)).comp_hasDerivAt τ ((hasDerivAt_const τ s).prodMk (hasDerivAt_id τ))
    have h2 : deriv (fun t => u (s, t)) τ = _ := h1.deriv
    exact ⟨h1.differentiableAt, h2 ▸ le_add_of_nonneg_left (norm_nonneg _)⟩
  have hH {s s' t : ℝ} (hs : -1 ≤ s) (hss : s ≤ s') (hs' : s' ≤ 1) (ht : t ∈ Icc c r) :
      ‖u (s', t) - u (s, t)‖ ≤ ∫ s in Icc (-1) 1, speed u (s, t) := by
    refine norm_sub_le_integral (f := fun s => u (s, t)) hs hss hs' (fun τ hτ => ?_)
      (hN.comp (by fun_prop) fun τ hτ => hcO ht)
    have h1 := (hd (hcO ht)).comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ t))
    have h2 : deriv (fun s => u (s, t)) τ = _ := h1.deriv
    exact ⟨h1.differentiableAt, h2 ▸ le_add_of_nonneg_right (norm_nonneg _)⟩
  have hside {a b : ℝ} (ha : -1 ≤ a) (hab : b = a + 1 / 2) (hb : b ≤ 1) :
      ∃ s ∈ Icc a b, ∀ t ∈ Icc c r, |(u (s, t)).re| ≤ B + 2 * C := by
    have hsub' : Icc a b ×ˢ Icc c r ⊆ Q := prod_mono_left (Icc_subset_Icc ha hb)
    obtain ⟨s, hs, h1⟩ := exists_mem_integral_le (by linarith) (hNQ.mono_set hsub')
    refine ⟨s, hs, fun t ht => ?_⟩
    have h2 := (abs_re_le_norm _).trans (hV (s := s) ht)
    have h3 : (∫ x in Icc a b ×ˢ Icc c r, speed u x) / (b - a) ≤ 2 * C := by
      rw [hab, add_sub_cancel_left, div_le_iff₀ (by norm_num), ← hab]
      linarith [hsub hsub']
    rw [sub_re] at h2
    have h4 := abs_sub_abs_le_abs_sub (u (s, t)).re (u (s, r)).re
    rw [abs_sub_comm] at h4
    linarith [hB s]
  obtain ⟨s₁, hs₁, h1⟩ := hside (a := -1) (b := -1 / 2) le_rfl (by norm_num) (by norm_num)
  obtain ⟨s₂, hs₂, h2⟩ := hside (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
  obtain ⟨t₁, ht₁, h3⟩ : ∃ t ∈ Icc c μ, ∫ s in Icc (-1) 1, speed u (s, t) ≤ C / (μ - c) := by
    have hsub' : Icc (-1 : ℝ) 1 ×ˢ Icc c μ ⊆ Q := prod_mono_right (Icc_subset_Icc_right hμr.le)
    obtain ⟨t, ht, h3⟩ := exists_mem_integral_le (N := fun x => speed u x.swap) (c := -1) (d := 1)
      hcμ ((hN.comp continuous_swap.continuousOn fun x hx => hcO ⟨hx.1.1, hx.1.2.trans hμr.le⟩
        ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    refine ⟨t, ht, h3.trans (div_le_div_of_nonneg_right ?_ (sub_pos.2 hcμ).le)⟩
    rw [Measure.volume_eq_prod, setIntegral_prod_swap, ← Measure.volume_eq_prod]
    exact hsub hsub'
  have ht₁c {t : ℝ} (ht : t ∈ Icc t₁ r) : t ∈ Icc c r := ⟨ht₁.1.trans ht.1, ht.2⟩
  have hμc : 0 ≤ C / (μ - c) := div_nonneg hC0 (sub_pos.2 hcμ).le
  have h4 (s : ℝ) (hs : s ∈ Icc s₁ s₂) : |(u (s, t₁)).re| ≤ B + 2 * C + C / (μ - c) := by
    have ht₁' : t₁ ∈ Icc c r := ⟨ht₁.1, ht₁.2.trans hμr.le⟩
    have h5 := (abs_re_le_norm _).trans (hH hs₁.1 hs.1 (hs.2.trans hs₂.2) ht₁')
    rw [sub_re] at h5
    linarith [h1 t₁ ht₁', abs_sub_abs_le_abs_sub (u (s, t₁)).re (u (s₁, t₁)).re]
  have hR : Icc s₁ s₂ ×ˢ Icc t₁ r ⊆ O := fun x hx => hcO (ht₁c hx.2)
  have hs : s₁ < s₂ := by linarith [hs₁.2, hs₂.1]
  have ht₁r : t₁ < r := ht₁.2.trans_lt hμr
  have h0 : ((0, t) : ℝ × ℝ) ∈ Icc s₁ s₂ ×ˢ Icc t₁ r :=
    ⟨⟨by linarith [hs₁.2], by linarith [hs₂.1]⟩, ht₁.2.trans ht.1, ht.2⟩
  have h5 : (u (0, t)).re ≤ B + 2 * C + C / (μ - c) :=
    re_le_of_sides hO hu hK hA hs ht₁r hR
      (fun t ht => ⟨by linarith [(abs_le.1 (h1 t (ht₁c ht))).2],
        by linarith [(abs_le.1 (h2 t (ht₁c ht))).2]⟩)
      (fun s hs => ⟨(abs_le.1 (h4 s hs)).2, by linarith [(abs_le.1 (hB s)).2]⟩) h0
  have h6 : (-u (0, t)).re ≤ B + 2 * C + C / (μ - c) :=
    re_le_of_sides (u := fun x => -u x) hO hu.neg hK
      (fun x hx => by simpa [speed, area] using hA x hx) hs ht₁r hR
      (fun t ht => ⟨by rw [neg_re]; linarith [(abs_le.1 (h1 t (ht₁c ht))).1],
        by rw [neg_re]; linarith [(abs_le.1 (h2 t (ht₁c ht))).1]⟩)
      (fun s hs => ⟨by rw [neg_re]; linarith [(abs_le.1 (h4 s hs)).1],
        by rw [neg_re]; linarith [(abs_le.1 (hB s)).1]⟩) h0
  rw [neg_re] at h6
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add (abs_le.2 ⟨by linarith, h5⟩) ?_)
  exact hε _ (hR h0)

/-- **A holomorphic curve in a collar is bounded** at all depths up to the edge of its domain, if it
is bounded at one depth. -/
theorem IsSqueeze.exists_norm_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {w δ σ μ' R r μ ε : ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {Y : ℝ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
    (hw : 0 < w) (hσ : σ = 1 ∨ σ = -1) (hε : ε < δ) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ Ioo μ' R))
    (h : ∀ s, ∀ t ∈ Ioo μ' R, |(Y (s, t)).im| ≤ ε ∧ fderiv ℝ Y (s, t) (0, 1) =
      σ * quarterTurn (ν (Y (s, t), 0)) (fderiv ℝ Y (s, t) (1, 0))) (hr : r ∈ Ioo μ' R)
    (hB : ∃ B, ∀ s, ∀ t ∈ Ico r R, ‖Y (s, t)‖ ≤ B) (hμ : μ' < μ) :
    ∃ B, ∀ s, ∀ t ∈ Ico μ R, ‖Y (s, t)‖ ≤ B := by
  obtain ⟨B, hB⟩ := hB
  rcases le_or_gt r μ with hμr | hμr
  · exact ⟨B, fun s t ht => hB s t ⟨hμr.trans ht.1, ht.2⟩⟩
  obtain ⟨L, hL, hJ⟩ := hν.exists_quarterTurn_le hw hε
  obtain ⟨B', hB'⟩ := exists_norm_le_of_depth (K := L * (1 + L) ^ 2) (ε := ε) (B := B)
    (by positivity) hμ hμr hr.2
  have hσ' : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨max B B', fun s t ht => ?_⟩
  rcases le_or_gt r t with h1 | h1
  · exact (hB s t ⟨h1, ht.2⟩).trans (le_max_left _ _)
  let A (x : ℝ × ℝ) : ℝ × ℝ := (s + σ * x.1, x.2)
  have hA : ContDiff ℝ ∞ A := by fun_prop
  have hO : IsOpen (univ ×ˢ Ioo μ' R : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hd {x : ℝ × ℝ} (hx : x.2 ∈ Ioo μ' R) (v : ℝ × ℝ) :
      fderiv ℝ (Y ∘ A) x v = fderiv ℝ Y (A x) (σ * v.1, v.2) := by
    have h2 : HasFDerivAt A _ x := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul σ).const_add
      s).prodMk hasFDerivAt_snd
    have h3 := ((hY.contDiffAt (x := A x) (hO.mem_nhds ⟨mem_univ _, hx⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp x h2
    rw [h3.fderiv]
    simp
  refine le_trans (le_of_eq ?_) ((hB' (u := Y ∘ A) (hY.comp hA.contDiffOn fun x hx =>
    ⟨mem_univ _, hx.2⟩) (fun x hx => ?_) (fun x hx => (h _ _ hx.2).1) (fun s' =>
      (abs_re_le_norm _).trans (hB _ _ ⟨le_rfl, hr.2⟩)) t ⟨ht.1, h1.le⟩).trans (le_max_right _ _))
  · simp [A]
  · have h2 := h (A x).1 (A x).2 hx.2
    set a := fderiv ℝ Y (A x) (1, 0)
    set z := Y (A x)
    obtain ⟨j1, j2, -⟩ := hJ z z h2.1 h2.1 a
    have h3 : fderiv ℝ (Y ∘ A) x (1, 0) = σ * a := by
      have h4 := (fderiv ℝ Y (A x)).map_smul σ (1, 0)
      rw [hd hx.2]
      simpa using h4
    have h4 : fderiv ℝ (Y ∘ A) x (0, 1) = σ * quarterTurn (ν (z, 0)) a := by
      rw [hd hx.2, mul_zero]
      exact h2.2
    have h5 : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    have h6 : area (Y ∘ A) x = (conj a * quarterTurn (ν (z, 0)) a).im := by
      rw [area, h3, h4, map_mul, conj_ofReal, mul_mul_mul_comm, hσ', one_mul]
    have h7 : speed (Y ∘ A) x ≤ (1 + L) * ‖a‖ := by
      rw [speed, h3, h4, norm_mul, norm_mul, h5]
      linarith
    calc speed (Y ∘ A) x ^ 2 ≤ ((1 + L) * ‖a‖) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) h7 2
      _ = (1 + L) ^ 2 * ‖a‖ ^ 2 := mul_pow _ _ _
      _ ≤ (1 + L) ^ 2 * (L * area (Y ∘ A) x) := mul_le_mul_of_nonneg_left (h6 ▸ j1) (sq_nonneg _)
      _ = L * (1 + L) ^ 2 * area (Y ∘ A) x := by ring

end SeibergWitten.HeegaardPlug

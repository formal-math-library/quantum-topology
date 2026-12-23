/-
The derivative of the difference of two holomorphic curves in a collar.
-/
import Canon.Lemmas.FloerAnalysis.NearbyStrips.StripSize
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide

/-!
# The energy of a difference of holomorphic curves

We compare a holomorphic curve with the edge of a disc in the coordinates of a collar. All quarter
turns are positive for the same area form, and the area between two vectors that are the derivatives
of a map is a divergence. So the mean square of the derivative of the difference is controlled by
that of the difference on a larger part of the strip.

## Main result

* `SeibergWitten.HeegaardPlug.IsEdge.exists_integral_fderiv_sq_le`
-/

open Complex Filter FloerAnalysis.NearbyStrips MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {w δ κ ℓ σ : ℝ} {C : ℕ → ℝ}
  {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}

/-- A quarter turn is positive for the standard area. -/
private theorem norm_sq_le_mul {ν : ℂ} (hν : 0 < ν.im) {L : ℝ} (hL : ‖ν‖ + ‖quarterTurn ν I‖ ≤ L)
    (a : ℂ) : ‖a‖ ^ 2 ≤ L * (conj a * quarterTurn ν a).im := by
  have h1 : (conj a * quarterTurn ν a).im =
      ((a.re * ν.im - a.im * ν.re) ^ 2 + a.im ^ 2) / ν.im := by
    rw [eq_div_iff hν.ne']
    simp [quarterTurn]
    field_simp
    ring
  have h2 : (1 + ν.re ^ 2 + ν.im ^ 2) / ν.im ≤ L := by
    have h3 : (quarterTurn ν I).re = -((1 + ν.re ^ 2) / ν.im) := by
      simp [quarterTurn, ← ofReal_inv]
      field_simp
      ring
    have h4 : (1 + ν.re ^ 2 + ν.im ^ 2) / ν.im = ν.im + -(quarterTurn ν I).re := by
      rw [h3]
      field_simp
      ring
    rw [h4]
    refine le_trans ?_ hL
    exact add_le_add ((le_abs_self _).trans (abs_im_le_norm _))
      ((neg_le_abs _).trans (abs_re_le_norm _))
  have h3 : 0 ≤ (conj a * quarterTurn ν a).im := by
    rw [h1]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h3)
  rw [h1, div_mul_div_comm, le_div_iff₀ (by positivity), Complex.sq_norm, normSq_apply]
  nlinarith [sq_nonneg (ν.re * (a.re * ν.im - a.im * ν.re) - a.im),
    sq_nonneg (ν.im * (a.re * ν.im - a.im * ν.re))]

/-- A quarter turn is linear. -/
private theorem quarterTurn_eq_add (ν a : ℂ) :
    quarterTurn ν a = a.re • quarterTurn ν 1 + a.im • quarterTurn ν I := by
  simp [quarterTurn]
  ring

/-- The quarter turns of a collar are bounded, change slowly, and are positive for the standard
area. -/
theorem IsSqueeze.exists_quarterTurn_le (hν : IsSqueeze w δ P ν) (hw : 0 < w) {ε : ℝ}
    (hε : ε < δ) : ∃ L : ℝ, 0 < L ∧ ∀ z z' : ℂ, |z.im| ≤ ε → |z'.im| ≤ ε → ∀ a : ℂ,
      ‖a‖ ^ 2 ≤ L * (conj a * quarterTurn (ν (z, 0)) a).im ∧
      ‖quarterTurn (ν (z, 0)) a‖ ≤ L * ‖a‖ ∧
      ‖quarterTurn (ν (z, 0)) a - quarterTurn (ν (z', 0)) a‖ ≤ L * ‖z - z'‖ * ‖a‖ := by
  set O : Set ℂ := {z | |z.im| < δ}
  have hO : IsOpen O := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  set T : Set ℂ := {z | |z.im| ≤ ε}
  have hTO : T ⊆ O := fun z hz => lt_of_le_of_lt hz hε
  have hT : Convex ℝ T := by
    have h1 : T = imCLM ⁻¹' Icc (-ε) ε := by
      ext z
      simp [T, abs_le]
    rw [h1]
    exact (convex_Icc _ _).linear_preimage imCLM.toLinearMap
  let h (z : ℂ) : ℂ × ℂ := (quarterTurn (ν (z, 0)) 1, quarterTurn (ν (z, 0)) I)
  have h1 : ContDiffOn ℝ ∞ h O := by
    intro z hz
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ν (z, 0)) z :=
      (hν.contDiffOn.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).comp z
        (contDiffAt_id.prodMk contDiffAt_const)
    have h3 (a : ℂ) : ContDiffAt ℝ ∞ (fun z : ℂ => quarterTurn (ν (z, 0)) a) z :=
      ContDiffAt.comp (g := fun p : ℂ × ℂ => quarterTurn p.1 p.2) z
        (contDiffAt_quarterTurn (hν.im_pos z 0 hz).ne' a) (h2.prodMk contDiffAt_const)
    exact ((h3 1).prodMk (h3 I)).contDiffWithinAt
  have h2 : DerivBoundOn 1 (fun _ => 1) h T := by
    refine DerivBoundOn.of_invariant hO h1
      ((isCompact_Icc (a := 0) (b := w)).reProdIm (isCompact_Icc (a := -ε) (b := ε)))
      (fun z hz => hTO (abs_le.2 hz.2)) fun z hz => ⟨(⌊z.re / w⌋ * w : ℝ), ⟨⟨?_, ?_⟩, ?_⟩,
        fun y => ?_⟩
    · have := (le_div_iff₀ hw).1 (Int.floor_le (z.re / w))
      simpa using this
    · have := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (z.re / w))
      simp only [sub_re, ofReal_re]
      linarith
    · simpa using abs_le.1 hz
    · have h4 : Function.Periodic (fun z : ℂ => ν (z, 0)) w := fun z => hν.add_period z 0
      have h5 := h4.int_mul ⌊z.re / w⌋ y
      push_cast
      simp only [h, show ν (y + ⌊z.re / w⌋ * w, 0) = ν (y, 0) from h5]
  obtain ⟨B, hB, h3⟩ := h2.exists_le fun _ _ => zero_le_one
  simp only [mul_one] at h3
  have h4 (z : ℂ) (hz : z ∈ T) : ‖h z‖ ≤ B := by
    simpa using h3 0 zero_le_one z hz
  have h5 (z z' : ℂ) (hz : z ∈ T) (hz' : z' ∈ T) : ‖h z - h z'‖ ≤ B * ‖z - z'‖ :=
    hT.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx => (h1.contDiffAt (hO.mem_nhds (hTO hx))).differentiableAt (by simp))
      (fun x hx => by simpa [norm_iteratedFDeriv_one] using h3 1 le_rfl x hx) hz' hz
  have h6 (a : ℂ) (p : ℂ × ℂ) : ‖a.re • p.1 + a.im • p.2‖ ≤ 2 * ‖p‖ * ‖a‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_fst_le p, norm_snd_le p, abs_re_le_norm a, abs_im_le_norm a, norm_nonneg p.1,
      norm_nonneg p.2, abs_nonneg a.re, abs_nonneg a.im, norm_nonneg p, norm_nonneg a,
      mul_le_mul (abs_re_le_norm a) (norm_fst_le p) (norm_nonneg _) (norm_nonneg _),
      mul_le_mul (abs_im_le_norm a) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _)]
  refine ⟨2 * B + 1, by linarith, fun z z' hz hz' a => ⟨?_, ?_, ?_⟩⟩
  · refine norm_sq_le_mul (hν.im_pos z 0 (hTO hz)) ?_ a
    have h7 := h4 z hz
    have h9 : ‖ν (z, 0)‖ ≤ ‖h z‖ := by
      refine le_trans (le_of_eq ?_) (norm_fst_le (h z))
      simp [h, quarterTurn]
    have h10 : ‖quarterTurn (ν (z, 0)) I‖ ≤ ‖h z‖ := norm_snd_le (h z)
    linarith
  · rw [quarterTurn_eq_add]
    refine (h6 a (h z)).trans ?_
    have := h4 z hz
    gcongr
    linarith
  · rw [quarterTurn_eq_add, quarterTurn_eq_add (ν (z', 0))]
    have h7 := h6 a (h z - h z')
    have h8 := h5 z z' hz hz'
    refine le_trans (le_of_eq ?_) (h7.trans ?_)
    · congr 1
      simp [h, smul_sub]
      ring
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
      nlinarith [norm_nonneg (z - z')]

/-- The area between the derivatives of a map, with a weight that vanishes on the boundary of a
rectangle. -/
private theorem integral_area_eq_zero {a b : ℝ × ℝ} (hab : a ≤ b) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hR : Icc a b ⊆ O) {u : ℝ × ℝ → ℂ} (hu : ContDiffOn ℝ ∞ u O) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h1 : ∀ t, φ (a.1, t) = 0 ∧ φ (b.1, t) = 0)
    (h2 : ∀ s, φ (s, a.2) = 0 ∧ φ (s, b.2) = 0) :
    ∫ x in Icc a b, (fderiv ℝ φ x (1, 0) * (conj (u x) * fderiv ℝ u x (0, 1)).im -
      fderiv ℝ φ x (0, 1) * (conj (u x) * fderiv ℝ u x (1, 0)).im +
      2 * φ x * (conj (fderiv ℝ u x (1, 0)) * fderiv ℝ u x (0, 1)).im) = 0 := by
  let F (v : ℝ × ℝ) (x : ℝ × ℝ) : ℝ := φ x * (conj (u x) * fderiv ℝ u x v).im
  have hu' (v : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ u x v) O :=
    (hu.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hF (v : ℝ × ℝ) : ContDiffOn ℝ ∞ (F v) O :=
    hφ.contDiffOn.mul (imCLM.contDiff.comp_contDiffOn
      ((conjCLE.contDiff.comp_contDiffOn hu).mul (hu' v)))
  have hF' (v e : ℝ × ℝ) {x : ℝ × ℝ} (hx : x ∈ O) : fderiv ℝ (F v) x e =
      fderiv ℝ φ x e * (conj (u x) * fderiv ℝ u x v).im +
        φ x * (conj (fderiv ℝ u x e) * fderiv ℝ u x v +
          conj (u x) * fderiv ℝ (fun x => fderiv ℝ u x v) x e).im := by
    have h3 := ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h4 := (((hu' v).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h5 := imCLM.hasFDerivAt.comp x ((conjCLE.hasFDerivAt.comp x h3).mul h4)
    have h6 := ((hφ.differentiable (by simp) x).hasFDerivAt).mul h5
    have h7 : fderiv ℝ (F v) x = _ := h6.fderiv
    rw [h7]
    simp
    ring
  have hd (v : ℝ × ℝ) {x : ℝ × ℝ} (hx : x ∈ O) : HasFDerivAt (F v) (fderiv ℝ (F v) x) x :=
    (((hF v).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hc (v e : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ (F v) x e) O :=
    ((hF v).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hI : Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ ∅ ⊆ O := fun x hx =>
    hR ⟨⟨hx.1.1.1.le, hx.1.2.1.le⟩, hx.1.1.2.le, hx.1.2.2.le⟩
  have h3 := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le (F (0, 1))
    (fun x => -F (1, 0) x) (fderiv ℝ (F (0, 1))) (fun x => -fderiv ℝ (F (1, 0)) x) a b hab ∅
    countable_empty ((hF _).continuousOn.mono hR) ((hF _).continuousOn.neg.mono hR)
    (fun x hx => hd _ (hI hx)) (fun x hx => (hd _ (hI hx)).neg)
    ((((hc (0, 1) (1, 0)).add (hc (1, 0) (0, 1)).neg).mono hR).integrableOn_compact isCompact_Icc)
  simp only [F, h1, h2, zero_mul, neg_zero, intervalIntegral.integral_zero, sub_zero,
    add_zero] at h3
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_) h3
  have h4 : IsSymmSndFDerivAt ℝ u x := (hu.contDiffAt (hO.mem_nhds (hR hx))).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have h5 (v e : ℝ × ℝ) : fderiv ℝ (fun x => fderiv ℝ u x v) x e = fderiv ℝ (fderiv ℝ u) x e v := by
    have h6 := (((hu.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
      (hO.mem_nhds (hR hx))).differentiableAt (by simp)).hasFDerivAt
    rw [(h6.clm_apply (hasFDerivAt_const v x)).fderiv]
    simp
  have h6 := hF' (0, 1) (1, 0) (hR hx)
  have h7 := hF' (1, 0) (0, 1) (hR hx)
  simp only [F] at h6 h7
  simp only [neg_apply, h6, h7, h5, h4.eq (0, 1) (1, 0)]
  simp
  ring

/-- The area between the derivatives of the difference `v` of two curves controls one of them. -/
private theorem sq_mul_norm_sq_le {J : ℂ → ℂ} {v a b : ℂ} {p p₁ p₂ L D M h : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hL : 0 ≤ L) (hD : 0 ≤ D) (hp : |p| ≤ M * h) (hp₁ : |p₁| ≤ M * h)
    (hp₂ : |p₂| ≤ M * h) (h1 : ‖a‖ ^ 2 ≤ L * (conj a * J a).im) (h2 : ‖J a‖ ≤ L * ‖a‖)
    (h3 : ‖b - σ * J a‖ ≤ D * ‖v‖) :
    p ^ 2 * ‖a‖ ^ 2 ≤ ((M * L * (L + 1 + D)) ^ 2 + 2 * D * M ^ 2 * L) * (h * ‖v‖) ^ 2 +
      L * σ * (2 * p * p₁ * (conj v * b).im - 2 * p * p₂ * (conj v * a).im +
        2 * p ^ 2 * (conj a * b).im) := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  set e : ℂ := b - σ * J a with he
  have hb : b = σ * J a + e := by simp [he]
  have hn (x y : ℂ) : |(conj x * y).im| ≤ ‖x‖ * ‖y‖ := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_conj]
  have hA : 0 ≤ |p| * ‖a‖ := by positivity
  have hMh : 0 ≤ M * h := (abs_nonneg p).trans hp
  have hV : 0 ≤ M * h * ‖v‖ := by positivity
  have hb' : ‖b‖ ≤ L * ‖a‖ + D * ‖v‖ := by
    rw [hb]
    refine (norm_add_le _ _).trans (add_le_add ?_ h3)
    rwa [norm_mul, norm_real, Real.norm_eq_abs, hσ1, one_mul]
  have k1 : |σ * (p * p₁ * (conj v * b).im)| ≤
      M * h * ‖v‖ * (L * (|p| * ‖a‖) + D * (M * h * ‖v‖)) := by
    rw [abs_mul, hσ1, one_mul, abs_mul, abs_mul]
    calc |p| * |p₁| * |(conj v * b).im|
        ≤ |p| * (M * h) * (‖v‖ * (L * ‖a‖ + D * ‖v‖)) := by
          gcongr
          exact (hn v b).trans (by gcongr)
      _ = M * h * ‖v‖ * (L * (|p| * ‖a‖) + D * (|p| * ‖v‖)) := by ring
      _ ≤ _ := by gcongr
  have k2 : |σ * (p * p₂ * (conj v * a).im)| ≤ M * h * ‖v‖ * (|p| * ‖a‖) := by
    rw [abs_mul, hσ1, one_mul, abs_mul, abs_mul]
    calc |p| * |p₂| * |(conj v * a).im| ≤ |p| * (M * h) * (‖v‖ * ‖a‖) := by
          gcongr
          exact hn v a
      _ = _ := by ring
  have k3 : |σ * (p ^ 2 * (conj a * e).im)| ≤ |p| * ‖a‖ * (D * (M * h * ‖v‖)) := by
    rw [abs_mul, hσ1, one_mul, abs_mul, abs_pow]
    calc |p| ^ 2 * |(conj a * e).im| ≤ |p| ^ 2 * (‖a‖ * (D * ‖v‖)) := by
          gcongr
          exact (hn a e).trans (by gcongr)
      _ = |p| * ‖a‖ * (D * (|p| * ‖v‖)) := by ring
      _ ≤ _ := by gcongr
  have k4 : σ * (p ^ 2 * (conj a * b).im) =
      p ^ 2 * (conj a * J a).im + σ * (p ^ 2 * (conj a * e).im) := by
    have k5 : (conj a * b).im = σ * (conj a * J a).im + (conj a * e).im := by
      rw [hb]
      simp
      ring
    rw [k5]
    linear_combination (p ^ 2 * (conj a * J a).im) * hσ2
  have k6 : (|p| * ‖a‖) ^ 2 ≤ L * (p ^ 2 * (conj a * J a).im) := by
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg p)]
  have l1 := mul_le_mul_of_nonneg_left (abs_le.1 k1).1 hL
  have l2 := mul_le_mul_of_nonneg_left (abs_le.1 k2).2 hL
  have l3 := mul_le_mul_of_nonneg_left (abs_le.1 k3).1 hL
  have l4 : p ^ 2 * ‖a‖ ^ 2 = (|p| * ‖a‖) ^ 2 := by rw [mul_pow, sq_abs]
  rw [l4]
  have l5 : L * σ * (2 * p * p₁ * (conj v * b).im - 2 * p * p₂ * (conj v * a).im +
      2 * p ^ 2 * (conj a * b).im) = 2 * (L * (σ * (p * p₁ * (conj v * b).im))) -
      2 * (L * (σ * (p * p₂ * (conj v * a).im))) + 2 * (L * (p ^ 2 * (conj a * J a).im)) +
      2 * (L * (σ * (p ^ 2 * (conj a * e).im))) := by
    linear_combination 2 * L * k4
  rw [l5]
  nlinarith [sq_nonneg (|p| * ‖a‖ - L * (L + 1 + D) * (M * h * ‖v‖))]

/-- A weight that vanishes on the boundary of a rectangle. -/
private theorem exists_weight {γ N r : ℝ} (hγ : γ ∈ Ioc 0 1) (hN : 1 ≤ N) (hr : 0 < r) :
    ∃ p : ℝ × ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ t, p (-(2 * N), t) = 0 ∧ p (2 * N, t) = 0) ∧
      (∀ s, p (s, 3 * r / 8) = 0 ∧ p (s, 3 * r / 2) = 0) ∧
      (∀ x ∈ Icc (-(2 * N)) (2 * N) ×ˢ Icc (3 * r / 8) (3 * r / 2),
        let h := 2 * (3 + 9 / r) * (Real.cosh (γ * x.1))⁻¹
        |p x| ≤ h ∧ |fderiv ℝ p x (1, 0)| ≤ h ∧ |fderiv ℝ p x (0, 1)| ≤ h) ∧
      ∀ x ∈ Icc (-N) N ×ˢ Icc (r / 2) r, (Real.cosh (γ * x.1) ^ 2)⁻¹ ≤ 2 * p x ^ 2 := by
  let χ (t : ℝ) : ℝ := (t - 3 * r / 8) * (3 * r / 2 - t) * (8 / r ^ 2)
  let c (s : ℝ) : ℝ := 1 - (s / (2 * N)) ^ 2
  let β (s : ℝ) : ℝ := c s / Real.cosh (γ * s)
  have hN0 : 0 < N := by linarith
  have hc (s : ℝ) : HasDerivAt c (-(s / (2 * N ^ 2))) s := by
    refine ((((hasDerivAt_id s).div_const (2 * N)).pow 2).const_sub 1).congr_deriv ?_
    simp
    field_simp
  have hβ (s : ℝ) : HasDerivAt β ((-(s / (2 * N ^ 2)) * Real.cosh (γ * s) -
      c s * (Real.sinh (γ * s) * γ)) / Real.cosh (γ * s) ^ 2) s := by
    refine (hc s).div ?_ (Real.cosh_pos _).ne'
    simpa using ((hasDerivAt_id s).const_mul γ).cosh
  have hχ (t : ℝ) : HasDerivAt χ ((15 * r / 8 - 2 * t) * (8 / r ^ 2)) t := by
    refine ((((hasDerivAt_id t).sub_const (3 * r / 8)).mul
      ((hasDerivAt_id t).const_sub (3 * r / 2))).mul_const (8 / r ^ 2)).congr_deriv ?_
    simp only [id]
    ring
  let p (x : ℝ × ℝ) : ℝ := χ x.2 * β x.1
  have hp (x : ℝ × ℝ) := ((hχ x.2).comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).mul
    ((hβ x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x)))
  have hp' (x : ℝ × ℝ) : fderiv ℝ p x = _ := (hp x).fderiv
  refine ⟨p, ?_, fun t => ?_, fun s => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.cosh (γ * x.1) :=
      Real.contDiff_cosh.comp (by fun_prop)
    exact (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => χ x.2).mul
      ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => c x.1).div h1 fun x => (Real.cosh_pos _).ne')
  · constructor <;> simp [p, β, c, hN0.ne', div_self]
  · simp [p, χ]
  · set e := Real.cosh (γ * x.1)
    have he : 0 < e := Real.cosh_pos _
    have h1 := hx.1
    have h2 := hx.2
    have c0 : |c x.1| ≤ 1 := by
      have h3 : |x.1 / (2 * N)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N), div_le_one (by positivity)]
        exact abs_le.2 h1
      have h4 := (sq_le_one_iff_abs_le_one _).2 h3
      rw [abs_le]
      constructor <;> simp only [c] <;> nlinarith [sq_nonneg (x.1 / (2 * N))]
    have c1 : |x.1 / (2 * N ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N ^ 2), div_le_one (by positivity)]
      exact (abs_le.2 h1).trans (by nlinarith)
    have b0 : |β x.1| ≤ e⁻¹ := by
      rw [abs_div, abs_of_pos he, div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) c0
    have b1 : |(-(x.1 / (2 * N ^ 2)) * e - c x.1 * (Real.sinh (γ * x.1) * γ)) / e ^ 2| ≤
        2 * e⁻¹ := by
      have h3 : |Real.sinh (γ * x.1)| ≤ e := by
        rw [← sq_le_sq₀ (abs_nonneg _) he.le, sq_abs]
        nlinarith [Real.cosh_sq (γ * x.1)]
      rw [abs_div, abs_of_pos (by positivity : 0 < e ^ 2), div_le_iff₀ (by positivity)]
      have h4 : 2 * e⁻¹ * e ^ 2 = 1 * e + 1 * (e * 1) := by
        field_simp
        ring
      rw [h4]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_pos he]
        gcongr
      · rw [abs_mul, abs_mul, abs_of_pos hγ.1]
        exact mul_le_mul c0 (mul_le_mul h3 hγ.2 hγ.1.le he.le) (mul_nonneg (abs_nonneg _) hγ.1.le)
          zero_le_one
    have d0 : |χ x.2| ≤ 3 := by
      have h3 : 0 ≤ (x.2 - 3 * r / 8) * (3 * r / 2 - x.2) :=
        mul_nonneg (by linarith [h2.1]) (by linarith [h2.2])
      rw [abs_of_nonneg (mul_nonneg h3 (by positivity)), mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * x.2 - 15 * r / 8)]
    have d1 : |(15 * r / 8 - 2 * x.2) * (8 / r ^ 2)| ≤ 9 / r := by
      have h3 : |15 * r / 8 - 2 * x.2| ≤ 9 * r / 8 := by
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 / r ^ 2)]
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hr9 : 0 < 9 / r := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul (by linarith) b0 (abs_nonneg _) (by positivity)
    · have h3 : fderiv ℝ p x (1, 0) = χ x.2 *
          ((-(x.1 / (2 * N ^ 2)) * e - c x.1 * (Real.sinh (γ * x.1) * γ)) / e ^ 2) := by
        simp [hp', e]
      rw [h3, abs_mul]
      refine (mul_le_mul d0 b1 (abs_nonneg _) (by positivity)).trans ?_
      nlinarith [mul_pos hr9 (inv_pos.2 he)]
    · have h3 : fderiv ℝ p x (0, 1) = β x.1 * ((15 * r / 8 - 2 * x.2) * (8 / r ^ 2)) := by
        simp [hp']
      rw [h3, abs_mul, mul_comm]
      exact mul_le_mul (by linarith) b0 (abs_nonneg _) (by positivity)
  · have h1 : 3 / 4 ≤ c x.1 := by
      have h3 : |x.1 / (2 * N)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
        exact (abs_le.2 hx.1).trans (by linarith)
      have h4 := sq_le_sq' (by linarith [abs_nonneg (x.1 / (2 * N))]) h3
      rw [sq_abs] at h4
      simp only [c]
      linarith
    have h2 : 1 ≤ χ x.2 := by
      simp only [χ]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hx.2.1) (sub_nonneg.2 hx.2.2)]
    have h3 : 3 / 4 ≤ χ x.2 * c x.1 := by nlinarith
    simp only [p, β]
    rw [← mul_div_assoc, div_pow, ← mul_div_assoc, inv_eq_one_div]
    gcongr
    nlinarith

/-- **The energy of the difference**: inside the strip the derivative of the difference is square
integrable with a weight, and it is controlled by the difference. -/
theorem IsEdge.exists_integral_fderiv_sq_le (hw : 0 < w) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hκ : 0 < κ)
    (hσ : σ = 1 ∨ σ = -1) (hν : IsSqueeze w δ P ν) (hf : IsEdge σ κ ℓ C ν f) :
    ∃ ε ∈ Ioo 0 (min δ ℓ), ∀ r ∈ Ioo 0 (ε / 2), ∃ K : ℝ, ∀ (γ : ℝ) (Y : ℝ × ℝ → ℂ), γ ∈ Ioc 0 1 →
      ContDiffOn ℝ ∞ Y (univ ×ˢ Ioo (r / 4) (2 * r)) →
      (∃ B, ∀ s, ∀ t ∈ Ioo (r / 4) (2 * r), ‖Y (s, t)‖ ≤ B) →
      (∀ s, ∀ t ∈ Ioo (r / 4) (2 * r), |(Y (s, t)).im| ≤ ε ∧ fderiv ℝ Y (s, t) (0, 1) =
        σ * quarterTurn (ν (Y (s, t), 0)) (fderiv ℝ Y (s, t) (1, 0))) →
      let D (x : ℝ × ℝ) : ℝ :=
        (‖fderiv ℝ (fun q => Y q - f q) x (1, 0)‖ / Real.cosh (γ * x.1)) ^ 2
      IntegrableOn D (univ ×ˢ Icc (r / 2) r) ∧ ∫ s, ∫ t in r / 2..r, D (s, t) ≤
        K * ∫ s, ∫ t in r / 4..2 * r, (‖Y (s, t) - f (s, t)‖ / Real.cosh (γ * s)) ^ 2 := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨L, hL, hJ⟩ := hν.exists_quarterTurn_le hw (half_lt_self hδ)
  set B : ℝ := |C 1|
  have hB : 0 ≤ B := abs_nonneg _
  set ε : ℝ := min (min (δ / 2) (ℓ / 2)) (δ / (2 * (B + 1))) with hε
  have hεδ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεℓ : ε ≤ ℓ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := by positivity
  have hεB : B * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨ε, ⟨hε0, lt_min (by linarith) (by linarith)⟩, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr2 : 2 * r < ε := by linarith [hr.2]
  set M : ℝ := 2 * (3 + 9 / r)
  set K : ℝ := (M * L * (L + 1 + L * B)) ^ 2 + 2 * (L * B) * M ^ 2 * L
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * K, fun γ Y hγ hY ⟨B', hB'⟩ hYe => ?_⟩
  intro D
  set O : Set (ℝ × ℝ) := univ ×ˢ Ioo (r / 4) (2 * r)
  have hO : IsOpen O := isOpen_univ.prod isOpen_Ioo
  have hOℓ {x : ℝ × ℝ} (hx : x ∈ O) : x.2 ∈ Ioo (-ℓ) ℓ :=
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  set u : ℝ × ℝ → ℂ := fun q => Y q - f q
  have hfO : ContDiffOn ℝ ∞ f O := hf.contDiffOn.mono fun x hx => ⟨mem_univ _, hOℓ hx⟩
  have hu : ContDiffOn ℝ ∞ u O := hY.sub hfO
  let D₀ (x : ℝ × ℝ) : ℝ := (‖u x‖ / Real.cosh (γ * x.1)) ^ 2
  have hc (g : ℝ × ℝ → ℂ) (hg : ContinuousOn g O) :
      ContinuousOn (fun x => (‖g x‖ / Real.cosh (γ * x.1)) ^ 2) O :=
    (hg.norm.div (by fun_prop) fun x _ => (Real.cosh_pos _).ne').pow 2
  have hu' (e : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ u x e) O :=
    (hu.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hD₀ : IntegrableOn D₀ O := by
    have h1 : (volume : Measure (ℝ × ℝ)).restrict O =
        (volume : Measure ℝ).prod (volume.restrict (Ioo (r / 4) (2 * r))) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have h2 : IntegrableOn (fun x : ℝ × ℝ => (Real.cosh (γ * x.1) ^ 2)⁻¹) O := by
      rw [IntegrableOn, h1]
      exact (integrable_inv_cosh_sq hγ.1.ne').comp_fst _
    refine (h2.const_mul ((B' + C 0) ^ 2)).mono'
      ((hc u hu.continuousOn).aestronglyMeasurable hO.measurableSet)
      ((ae_restrict_mem hO.measurableSet).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hB' x.1 x.2 hx.2) (hf.norm_le x.1 x.2 (hOℓ hx)))
  have key (N : ℝ) (hN : 1 ≤ N) :
      ∫ x in Icc (-N) N ×ˢ Icc (r / 2) r, D x ≤ 2 * K * ∫ x in O, D₀ x := by
    obtain ⟨p, hp, hp1, hp2, hp3, hp4⟩ := exists_weight hγ hN hr0
    set R : Set (ℝ × ℝ) := Icc (-(2 * N), 3 * r / 8) (2 * N, 3 * r / 2)
    have hR : R = Icc (-(2 * N)) (2 * N) ×ˢ Icc (3 * r / 8) (3 * r / 2) := Icc_prod_eq _ _
    have hRO : R ⊆ O := fun x hx =>
      ⟨mem_univ _, by linarith [(hR ▸ hx).2.1], by linarith [(hR ▸ hx).2.2]⟩
    let φ (x : ℝ × ℝ) : ℝ := p x ^ 2
    have hφ : ContDiff ℝ ∞ φ := hp.pow 2
    have hφ' (x e : ℝ × ℝ) : fderiv ℝ φ x e = 2 * p x * fderiv ℝ p x e := by
      have h1 : fderiv ℝ φ x = _ := ((hp.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
      simp [h1]
    let E (x : ℝ × ℝ) : ℝ := fderiv ℝ φ x (1, 0) * (conj (u x) * fderiv ℝ u x (0, 1)).im -
      fderiv ℝ φ x (0, 1) * (conj (u x) * fderiv ℝ u x (1, 0)).im +
      2 * φ x * (conj (fderiv ℝ u x (1, 0)) * fderiv ℝ u x (0, 1)).im
    have hE : ∫ x in R, E x = 0 :=
      integral_area_eq_zero (Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩) hO hRO hu hφ
        (fun t => by simp [φ, hp1]) fun s => by simp [φ, hp2]
    have hEc : ContinuousOn E O := by
      have h1 (e : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ φ x e) O :=
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      have h2 {g g' : ℝ × ℝ → ℂ} (hg : ContinuousOn g O) (hg' : ContinuousOn g' O) :
          ContinuousOn (fun x => (conj (g x) * g' x).im) O :=
        continuous_im.comp_continuousOn ((continuous_conj.comp_continuousOn hg).mul hg')
      exact (((h1 _).mul (h2 hu.continuousOn (hu' _))).sub ((h1 _).mul (h2 hu.continuousOn
        (hu' _)))).add ((continuousOn_const.mul hφ.continuous.continuousOn).mul
          (h2 (hu' _) (hu' _)))
    have h1 (x : ℝ × ℝ) (hx : x ∈ R) :
        φ x * ‖fderiv ℝ u x (1, 0)‖ ^ 2 ≤ K * D₀ x + L * σ * E x := by
      have hxO := hRO hx
      obtain ⟨q0, q1, q2⟩ := hp3 x (hR ▸ hx)
      obtain ⟨hY1, hY2⟩ := hYe x.1 x.2 hxO.2
      have hf1 : |(f x).im| ≤ δ / 2 := by
        refine (hf.abs_im_le hκ x.1 (hOℓ hxO)).trans (le_trans ?_ hεB)
        refine mul_le_mul_of_nonneg_left ?_ hB
        rw [abs_of_nonneg (by linarith [hxO.2.1])]
        linarith [hxO.2.2]
      have hf2 := hf.fderiv_apply x.1 x.2 ⟨by linarith [hxO.2.1], (hOℓ hxO).2⟩
      have hf3 : ‖fderiv ℝ f x (1, 0)‖ ≤ B := by
        have h1 := hf.norm_iteratedFDeriv_le 0 x.1 x.2 (hOℓ hxO)
        rw [zero_add, norm_iteratedFDeriv_one] at h1
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
        refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 ?_)))
        nlinarith [abs_nonneg x.1]
      have hux (e : ℝ × ℝ) : fderiv ℝ u x e = fderiv ℝ Y x e - fderiv ℝ f x e := by
        have h1 := ((hY.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp))
        have h2 := ((hfO.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp))
        rw [fderiv_fun_sub h1 h2]
        rfl
      obtain ⟨j1, j2, -⟩ := hJ (Y x) (f x) (hY1.trans hεδ) hf1 (fderiv ℝ u x (1, 0))
      obtain ⟨-, -, j3⟩ := hJ (Y x) (f x) (hY1.trans hεδ) hf1 (fderiv ℝ f x (1, 0))
      have h2 := sq_mul_norm_sq_le (v := u x) (b := fderiv ℝ u x (0, 1)) (D := L * B) hσ hL.le
        (by positivity) q0 q1 q2 j1 j2 (by
          have h3 : fderiv ℝ u x (0, 1) - σ * quarterTurn (ν (Y x, 0)) (fderiv ℝ u x (1, 0)) =
              σ * (quarterTurn (ν (Y x, 0)) (fderiv ℝ f x (1, 0)) -
                quarterTurn (ν (f x, 0)) (fderiv ℝ f x (1, 0))) := by
            rw [hux, hux, hY2, hf2]
            simp only [quarterTurn, sub_re, sub_im]
            push_cast
            ring
          rw [h3, norm_mul, norm_real, Real.norm_eq_abs, hσ1, one_mul]
          refine j3.trans ?_
          rw [mul_right_comm]
          gcongr)
      refine h2.trans (le_of_eq ?_)
      simp only [D₀, E, hφ', φ]
      ring
    have h2 : IntegrableOn (fun x => φ x * ‖fderiv ℝ u x (1, 0)‖ ^ 2) R :=
      ((hφ.continuous.continuousOn.mul ((hu' _).norm.pow 2)).mono hRO).integrableOn_compact
        isCompact_Icc
    have h3 : IntegrableOn D₀ R := hD₀.mono_set hRO
    have h4 : IntegrableOn E R := (hEc.mono hRO).integrableOn_compact isCompact_Icc
    have h5 : ∫ x in R, φ x * ‖fderiv ℝ u x (1, 0)‖ ^ 2 ≤ K * ∫ x in O, D₀ x := by
      refine (setIntegral_mono_on h2 ((h3.const_mul K).add (h4.const_mul (L * σ))) measurableSet_Icc
        h1).trans ?_
      rw [integral_add' (h3.const_mul K) (h4.const_mul (L * σ)), integral_const_mul,
        integral_const_mul, hE, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hD₀ (.of_forall fun x => sq_nonneg _)
        hRO.eventuallyLE) hK
    rw [mul_assoc]
    refine (setIntegral_le_mul (c := 2) (measurableSet_Icc.prod measurableSet_Icc) (fun x hx => ?_)
      zero_le_two (fun x => sq_nonneg _) (fun x => by positivity) h2 fun x hx => ?_).trans
        (mul_le_mul_of_nonneg_left h5 zero_le_two)
    · rw [hR]
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, by linarith [hx.2.1],
        by linarith [hx.2.2]⟩
    · simp only [φ]
      rw [div_pow, div_eq_mul_inv, ← mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right (hp4 x hx) (sq_nonneg _)
  have hI : ∫ x in O, D₀ x =
      ∫ s, ∫ t in r / 4..2 * r, (‖Y (s, t) - f (s, t)‖ / Real.cosh (γ * s)) ^ 2 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hD₀, setIntegral_univ]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  set Q : Set (ℝ × ℝ) := univ ×ˢ Icc (r / 2) r
  have hcov : AECover (volume.restrict Q) atTop fun N : ℝ => Icc (-N) N ×ˢ (univ : Set ℝ) :=
    ⟨.of_forall fun x => (eventually_ge_atTop |x.1|).mono fun N hN => ⟨abs_le.1 hN, mem_univ _⟩,
      fun N => measurableSet_Icc.prod .univ⟩
  have hres (N : ℝ) : (volume.restrict Q).restrict (Icc (-N) N ×ˢ (univ : Set ℝ)) =
      volume.restrict (Icc (-N) N ×ˢ Icc (r / 2) r) := by
    rw [Measure.restrict_restrict (measurableSet_Icc.prod .univ), prod_inter_prod, inter_univ,
      univ_inter]
  have hbound : ∀ᶠ N : ℝ in atTop, ∫ x in Icc (-N) N ×ˢ (univ : Set ℝ), D x ∂(volume.restrict Q) ≤
      2 * K * ∫ x in O, D₀ x := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hres]
    exact key N hN
  have hD : IntegrableOn D Q := hcov.integrable_of_integral_bounded_of_nonneg_ae _ (fun N => by
    rw [IntegrableOn, hres]
    exact ((hc _ (hu' (1, 0))).mono fun x hx => ⟨mem_univ _, by linarith [hx.2.1],
      by linarith [hx.2.2]⟩).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (.of_forall fun x => sq_nonneg _) hbound
  refine ⟨hD, ?_⟩
  rw [← hI]
  refine le_trans (le_of_eq ?_) (le_of_tendsto (hcov.integral_tendsto_of_countably_generated hD)
    hbound)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hD, setIntegral_univ]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

end SeibergWitten.HeegaardPlug

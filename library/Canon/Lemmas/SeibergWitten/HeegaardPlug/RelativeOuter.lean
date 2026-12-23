/-
The one-form relative to the curve from an edge to a handle, far from the curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeOuterEstimate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WholeStrip

/-!
# The one-form far from the curve, before the neck

The one-form that vanishes on the surface of the curve from an edge to a handle is cut off in the
outer half of the strips. There its derivative is positive, too, if the one-form does not grow too
fast behind the pages.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isPositiveForm_far`
-/

open Complex Manifold Set Topology
open scoped Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivative of the factor that cuts a one-form off. -/
private theorem exists_fderiv_cut {B η s t : ℝ} {g : ℝ → ℝ} {z : ℂ}
    (hB : ∀ q, |deriv Real.smoothTransition q| ≤ B) (hη : 0 < η) (hg : DifferentiableAt ℝ g t)
    (hg0 : 0 < g t) (hz : |z.im| ≤ η * g t) : DifferentiableAt ℝ (neckFactor η g) (s, z, t) ∧
      ∃ k k', |k| ≤ 8 * B / η / g t ∧ |k'| ≤ 8 * B * (|deriv g t| / g t) ∧ ∀ v : ℝ × ℂ × ℝ,
        fderiv ℝ (neckFactor η g) (s, z, t) v = k * v.2.1.im + k' * v.2.2 := by
  have hi : HasFDerivAt (fun x : ℝ × ℂ × ℝ => x.2.1.im) (imCLM.comp
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))) (s, z, t) :=
    (imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))).hasFDerivAt
  have ht : HasFDerivAt (fun x : ℝ × ℂ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))) (s, z, t) :=
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))).hasFDerivAt
  have hr := (((hg.hasDerivAt.const_mul η).div_const 2).inv (by positivity)).comp_hasFDerivAt
    (s, z, t) ht
  have hT : HasDerivAt Real.smoothTransition _ (2 - (z.im / (η * g t / 2)) ^ 2) :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
  have h1 : HasFDerivAt (neckFactor η g) _ (s, z, t) :=
    hT.comp_hasFDerivAt (s, z, t) (((hi.mul hr).pow 2).const_sub 2)
  have hr0 : 0 < η * g t / 2 := by positivity
  have hq : |z.im / (η * g t / 2)| ≤ 2 := by
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    linarith
  refine ⟨h1.differentiableAt, -(deriv Real.smoothTransition (2 - (z.im / (η * g t / 2)) ^ 2) *
    (2 * (z.im / (η * g t / 2)) / (η * g t / 2))), deriv Real.smoothTransition
      (2 - (z.im / (η * g t / 2)) ^ 2) * (2 * (z.im / (η * g t / 2)) ^ 2 * (deriv g t / g t)),
        ?_, ?_, fun v => ?_⟩
  · rw [abs_neg, abs_mul, abs_div, abs_mul, abs_two, abs_of_pos hr0]
    have hB0 := (abs_nonneg _).trans (hB 0)
    calc _ ≤ B * (2 * 2 / (η * g t / 2)) := by
          gcongr
          exact hB _
      _ = _ := by
          field_simp
          norm_num
  · have hB0 := (abs_nonneg _).trans (hB 0)
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_pow, abs_div (deriv g t), abs_of_pos hg0]
    calc _ ≤ B * (2 * 2 ^ 2 * (|deriv g t| / g t)) := by
          gcongr
          exact hB _
      _ = _ := by ring
  · rw [h1.fderiv]
    simp
    field_simp

/-- The distance from the curve, where the one-form is cut off. -/
private theorem abs_sub_cut_mem {χ l y Y e η g : ℝ} (hχ : |χ| ≤ 1) (hg : 0 < g) (hη : η ≤ 1)
    (hl : |1 - l| ≤ e) (hY : |Y| ≤ e * g) (he : 12 * e ≤ η)
    (hy : |y| ∈ Icc (η * g / 2) (η * g)) :
    |y - χ * (y - l * (y - Y))| ∈ Icc (η * g / 4) (2 * (η * g)) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans hl
  have h1 : |l| ≤ 2 := by
    have h1 := abs_le.1 hl
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |y - l * (y - Y)| ≤ η * g / 4 := by
    have h2 : |y| ≤ g := hy.2.trans (mul_le_of_le_one_left hg.le hη)
    have h3 := add_bound (mul_bound hl h2) (mul_bound h1 hY)
    have h4 := mul_le_mul_of_nonneg_right he hg.le
    rw [show y - l * (y - Y) = (1 - l) * y + l * Y by ring]
    linarith
  have h3 := mul_bound hχ h2
  have h4 := abs_sub_abs_le_abs_sub y (χ * (y - l * (y - Y)))
  have h5 := abs_sub y (χ * (y - l * (y - Y)))
  constructor <;> linarith [hy.1, hy.2]

/-- The growth is large against the errors. -/
private theorem growth_bounds {K R b X μ g e k G : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hb : 0 ≤ b)
    (hX : 2 * K ^ 2 * R ^ 4 * (1 + b) ≤ X) (hμ : μ ∈ Ioc 0 1) (hg : 0 < g) (he : 0 ≤ e)
    (hk : 0 ≤ k) (h : (1 ≤ R * g ∧ X * g ≤ R * G ∧ K * e ≤ 1 ∧ k = 0) ∨
      (μ ^ 2 ≤ R * g ∧ X * g ≤ μ * G ∧ e ≤ R * μ ∧ k * μ ≤ b)) :
    K ^ 2 * (g + e ^ 2) ≤ G ∧ K * ((1 + k) * g) ≤ G := by
  have hR3 : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have hKR : K ≤ K ^ 2 * R ^ 3 :=
    hK2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  have hXg := mul_le_mul_of_nonneg_right hX hg.le
  have h1 : K ^ 2 * R ^ 3 * g ≤ K ^ 2 * R ^ 3 * (1 + b) * g :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) hg.le
  have h2 : g ≤ K ^ 2 * R ^ 3 * g := le_mul_of_one_le_left hg.le (hK.trans hKR)
  rcases h with ⟨h3, h4, h5, rfl⟩ | ⟨h3, h4, h5, h6⟩
  · have h6 : 2 * K ^ 2 * R ^ 3 * (1 + b) * g ≤ G := by
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hXg.trans h4)) (by linarith : 0 < R)
      ring
    constructor
    · have h7 : (K * e) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h5
      have h8 : R * g ≤ K ^ 2 * R ^ 3 * g := by
        gcongr
        exact hR3.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK))
      have h9 : K ^ 2 * g ≤ K ^ 2 * R ^ 3 * g := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
      linarith
    · have h7 := mul_le_mul_of_nonneg_right hKR hg.le
      have h8 : 0 ≤ K ^ 2 * R ^ 3 * g := by positivity
      linarith
  · have hμ0 := hμ.1
    have hG : 2 * K ^ 2 * R ^ 3 * (1 + b) * g ≤ μ * G := by
      refine le_trans ?_ (hXg.trans h4)
      gcongr
      norm_num
    have hG0 : 0 ≤ G := by
      refine nonneg_of_mul_nonneg_right (le_trans ?_ hG) hμ0
      positivity
    constructor
    · have h7 : K ^ 2 * e ^ 2 ≤ K ^ 2 * R ^ 3 * g := by
        calc K ^ 2 * e ^ 2 ≤ K ^ 2 * (R * μ) ^ 2 := by gcongr
          _ = K ^ 2 * R ^ 2 * μ ^ 2 := by ring
          _ ≤ K ^ 2 * R ^ 2 * (R * g) := by gcongr
          _ = _ := by ring
      have h8 : K ^ 2 * g ≤ K ^ 2 * R ^ 3 * g := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
      linarith [mul_le_of_le_one_left hG0 hμ.2]
    · refine le_of_mul_le_mul_left (le_trans ?_ hG) hμ0
      calc μ * (K * ((1 + k) * g)) = K * (μ + k * μ) * g := by ring
        _ ≤ K ^ 2 * R ^ 3 * (1 + b) * g := by
            gcongr
            exact hμ.2
        _ ≤ 2 * K ^ 2 * R ^ 3 * (1 + b) * g := by
            have : 0 ≤ K ^ 2 * R ^ 3 * (1 + b) * g := by positivity
            linarith

/-- The growth is not too large for the slope of the field. -/
private theorem mul_sq_mul_le_one {K R P μ g N Y : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hP : 0 ≤ P)
    (hμ : 0 < μ) (hg : 0 < g) (hgR : g ≤ R) (hN : 0 ≤ N) (hNR : N ≤ R * μ) (hY : |Y| ≤ 2 * g)
    (h : μ ^ 2 * g * P ≤ 1 / (4 * K ^ 2 * R ^ 3)) : (K * N) ^ 2 * (P * Y ^ 2) ≤ 1 := by
  have h1 : Y ^ 2 ≤ (2 * g) ^ 2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
  calc (K * N) ^ 2 * (P * Y ^ 2) ≤ (K * (R * μ)) ^ 2 * (P * (2 * g) ^ 2) := by gcongr
    _ = 4 * K ^ 2 * R ^ 2 * g * (μ ^ 2 * g * P) := by ring
    _ ≤ 4 * K ^ 2 * R ^ 2 * R * (1 / (4 * K ^ 2 * R ^ 3)) := by gcongr
    _ = 1 := by field_simp

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
  (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
  (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)

include hν hP hw hδ hσ hκ hℓ

/-- **The one-form is positive far from the curve**, before the neck. -/
theorem IsSqueeze.exists_isPositiveForm_far : ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∀ B : ℝ,
    ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₀ > 0, ∃ C₁ ℓ₁ : ℝ, 0 < ℓ₁ ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        ∀ p s t z, t ∈ Ioc (-ℓ₁) (D - μ * d) →
          |z.im| ∈ Icc (η * collarHeight μ h t / 2) (η * collarHeight μ h t) →
          IsSteepAt C₀ C₁ η μ E.turn h p t →
            let A := E.edgeRelativeForm B η μ d D h p
            ∃ m > 0, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
              IsPositiveForm σ m (E.turn (z, t)) (E.field η μ h (s, z, t)) A (s, z, t) := by
  obtain ⟨d₁, hdata⟩ := hν.exists_edgeGuide_le hP hw hδ hσ hκ hℓ C
  obtain ⟨d₂, hfield⟩ := hν.exists_stripNorm_field_le hP hw hδ hσ hκ hℓ C
  refine ⟨max (max d₁ d₂) 3, fun d hd H B => ?_⟩
  have hd2 : 2 < d := by linarith [(le_max_right (max d₁ d₂) 3).trans hd]
  have hd1 := (le_max_left (max d₁ d₂) 3).trans hd
  obtain ⟨R₁, η₂, ℓ₂, hR₁, hη₂, hℓ₂, hdata⟩ := hdata d ((le_max_left _ _).trans hd1) H
  obtain ⟨η₃, hη₃, hfield⟩ := hfield d ((le_max_right _ _).trans hd1) H
  obtain ⟨R₂, hR₂, hheight⟩ := hν.exists_collarHeight_le hδ hd2 H
  obtain ⟨R₃, hR₃, hturn⟩ := hν.exists_stripTurn_le hP hw hδ hd2 H
  obtain ⟨R₄, hR₄, hslow⟩ := H.exists_deriv_collarHeight_le
  obtain ⟨b, hb, hb', -⟩ := exists_jetLE_neckFade
  refine ⟨min (min η₂ η₃) (min 1 (δ / (2 * R₂))), by positivity, fun η hη => ?_⟩
  have hη0 := hη.1
  have hη1 : η ≤ 1 := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η * R₂ ≤ δ / 2 := by
    have h1 := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη5 := hη.2.trans (min_le_left _ _)
  obtain ⟨K₁, hfield⟩ := hfield η ⟨hη0, hη5.trans (min_le_right _ _)⟩
  replace hdata := hdata η ⟨hη0, hη5.trans (min_le_left _ _)⟩
  obtain ⟨R, hR1, hR2, hR3, hR4, hR5⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R ∧ R₄ ≤ R ∧ K₁ ≤ R :=
    ⟨max (max R₁ R₂) (max R₃ (max R₄ K₁)), by simp, by simp, by simp, by simp, by simp⟩
  have hR : 1 ≤ R := hR₁.trans hR1
  obtain ⟨M, hM1, hM2, hM3, hM4, hM5⟩ : ∃ M, R ≤ M ∧ 8 * b / η ≤ M ∧ 8 * b * R * R ≤ M ∧
      |2 * π / w| ≤ M ∧ |B| * (R + 1) ≤ M :=
    ⟨max (max R (8 * b / η)) (max (8 * b * R * R) (max |2 * π / w| (|B| * (R + 1)))), by simp,
      by simp, by simp, by simp, by simp⟩
  have hM : 1 ≤ M := hR.trans hM1
  obtain ⟨K, hK, hfar⟩ := Guide.exists_isPositiveForm_far hM
  have hKR : 0 < η / (24 * K * R) := by positivity
  refine ⟨1 / (4 * K ^ 2 * R ^ 3), by positivity,
    16 * (2 * K ^ 2 * R ^ 4 * (1 + 8 * b * R)) / η ^ 2, min ℓ₂ (min 1 (η / (24 * K * R))),
      by positivity, ?_⟩
  filter_upwards [hdata, hfield, hheight, hturn, Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hKR]
    with μ hdata hfield hheight hturn hμ hμ' D f hf hN
  have hμ0 := hμ.1
  intro h E p s t z ht hz hp A
  obtain ⟨ht1, ht2, ht3⟩ : -t < ℓ₂ ∧ -t < 1 ∧ -t < η / (24 * K * R) := by
    have h1 := neg_lt.1 ht.1
    exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have htD : t ≤ D := ht.2.trans (sub_le_self D (mul_nonneg hμ0.le (by linarith)))
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hdata D f hf hN s t ⟨by linarith, ht.2⟩
  obtain ⟨hg, hg1, hg2, hg3, hg4⟩ := hheight D hN t htD
  obtain ⟨s1, s2, s3, s4⟩ := hslow μ hμ0 D t
  have hV := hfield D f hf hN s z t ht.2 hz.2
  obtain ⟨c1, k, k', c2, c3, c4⟩ := exists_fderiv_cut (s := s) hb' hη0 s1 hg hz.2
  have hzδ : |z.im| ≤ δ / 2 := hz.2.trans ((mul_le_mul_of_nonneg_left hg1 hη0.le).trans hη4)
  have hν' := (hturn D hN t htD z hzδ).1
  clear hdata hfield hheight hturn hslow
  set g := collarHeight μ h t with hg0
  -- the size of the errors
  obtain ⟨e, he⟩ : ∃ e, e = R * (μ + max (-t) 0) := ⟨_, rfl⟩
  have hmax : 0 ≤ max (-t) 0 := le_max_right _ _
  have hRμ : R * μ ≤ e := by
    rw [he]
    gcongr
    linarith
  have he0 : 0 ≤ e := le_trans (by positivity) hRμ
  have he1 : 12 * (K * e) ≤ η := by
    have h6 : μ + max (-t) 0 ≤ η / (24 * K * R) + η / (24 * K * R) :=
      add_le_add hμ'.2 (max_le ht3.le hKR.le)
    calc 12 * (K * e) ≤ 12 * (K * (R * (η / (24 * K * R) + η / (24 * K * R)))) := by
          rw [he]
          gcongr
      _ = η := by
          field_simp
          norm_num
  have he2 : 12 * e ≤ η := by linarith [le_mul_of_one_le_left he0 hK]
  set ξ := E.curve (s, t)
  set l := (E.vector (s, t)).2
  have hξ : |ξ.im| ≤ e * g := by
    refine h3.trans ?_
    rw [he]
    gcongr
  have hl : |1 - l| ≤ e := by
    rw [abs_sub_comm]
    refine le_trans ?_ (h4.trans ((mul_le_mul_of_nonneg_right hR1 hμ0.le).trans hRμ))
    exact le_add_of_nonneg_left (by positivity)
  have hV' : stripNorm g (E.field η μ h (s, z, t) - (0, 1)) ≤ R * μ :=
    hV.trans (mul_le_mul_of_nonneg_right hR5 hμ0.le)
  have hA : (A (s, z, t)).1.1 = neckFactor η (collarHeight μ h) (s, z, t) *
      (z.im - l * (z.im - ξ.im)) := by
    simp only [A, Guide.edgeRelativeForm, Guide.relativeForm, neckFactor, sub_im, l, ξ]
    ring
  have hχ : |neckFactor η (collarHeight μ h) (s, z, t)| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  obtain ⟨y1, y2⟩ := abs_sub_cut_mem hχ hg hη1 hl hξ he2 hz
  rw [← hA] at y1 y2
  set y := z.im - (A (s, z, t)).1.1 with hy
  -- the growth
  set X := 2 * K ^ 2 * R ^ 4 * (1 + 8 * b * R) with hX
  have hX0 : 0 < X := by positivity
  have hC := hp.le_deriv
  have hP0 : 0 < deriv p t := lt_of_lt_of_le (by positivity) hC
  have hη2 : 16 * X / η ^ 2 * (η * g / 4) ^ 2 = X * g * g := by
    field_simp
    norm_num
  have hy2 : (η * g / 4) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by positivity) y1 2
  have hk : |k'| * μ ≤ 8 * b * R := by
    calc |k'| * μ ≤ 8 * b * (|deriv (collarHeight μ h) t| / g) * μ := by gcongr
      _ = 8 * b * (μ * |deriv (collarHeight μ h) t| / g) := by ring
      _ ≤ 8 * b * R := by
          gcongr
          rw [div_le_iff₀ hg]
          exact s3.trans (mul_le_mul_of_nonneg_right hR4 hg.le)
  obtain ⟨G1, G2⟩ := growth_bounds (G := deriv p t * y ^ 2) (k := |k'|) (μ := μ) hK hR
    (by positivity) hX.ge hμ hg he0 (abs_nonneg k') (by
      rcases le_or_gt t 0 with h6 | h6
      · have h7 : 1 ≤ R * g :=
          (hg2 (h6.trans hμ0.le)).trans (mul_le_mul_of_nonneg_right hR2 hg.le)
        refine .inl ⟨h7, ?_, by linarith, ?_⟩
        · calc X * g ≤ R * g * (X * g) := le_mul_of_one_le_left (by positivity) h7
            _ = R * (16 * X / η ^ 2 * (η * g / 4) ^ 2) := by
                rw [hη2]
                ring
            _ ≤ R * (deriv p t * y ^ 2) := by gcongr
        · rw [s4 (h6.trans (by positivity)), abs_zero, zero_div, mul_zero] at c3
          exact le_antisymm c3 (abs_nonneg _)
      · refine .inr ⟨s2.trans (mul_le_mul_of_nonneg_right hR4 hg.le), ?_, ?_, hk⟩
        · refine le_of_mul_le_mul_right ?_ hg
          calc X * g * g = 16 * X / η ^ 2 * (η * g / 4) ^ 2 := hη2.symm
            _ ≤ μ * h t * deriv p t * y ^ 2 := mul_le_mul (hp.le_mul h6) hy2 (sq_nonneg _)
                (le_trans (by positivity) (hp.le_mul h6))
            _ ≤ μ * g * deriv p t * y ^ 2 := by
                gcongr
                exact hg3 h6.le
            _ = _ := by ring
        · rw [he, max_eq_right (by linarith), add_zero])
  have hG : 0 < deriv p t * y ^ 2 := mul_pos hP0 (lt_of_lt_of_le (by positivity) hy2)
  refine ⟨49 / 64 * (deriv p t * y ^ 2) / 16, by positivity, by linarith, ?_⟩
  have hν0 : 0 < (E.turn (z, t)).im := pos_of_mul_pos_right (hg.trans_le hν'.2.2) (by linarith)
  have hcont : Continuous h := (contDiff_neckHeight H.contDiff_stretch).continuous
  have hq := hasDerivAt_collarWeight (B := B) (μ := μ) (d := d) (D := D) (t := t) hcont
  refine hfar E (η := η) (h := collarHeight μ h) (q := collarWeight B μ d D h) (e := e) h1 h2
    hp.differentiableAt hq.differentiableAt c1 c4 ?_ hg (hg1.trans (hR2.trans hM1)) ?_
      (hz.2.trans (mul_le_of_le_one_left hg.le hη1)) hξ hl (hV'.trans hRμ) ?_ hM4 ?_ ?_
        (c2.trans (div_le_div_of_nonneg_right hM2 hg.le)) ?_ (hp.mul_sq_le z hz.2) ?_ G1 G2 ?_
  · change σ ^ 2 = 1
    rcases hσ with rfl | rfl <;> norm_num
  · have hR3 := hR3.trans hM1
    exact ⟨hν'.1.trans hR3, hν'.2.1.trans (mul_le_mul_of_nonneg_right hR3 hg.le),
      hν'.2.2.trans (mul_le_mul_of_nonneg_right hR3 hν0.le)⟩
  · have hR1 := hR1.trans hM1
    exact fun a ha => ⟨(abs_re_le_norm _).trans ((h5 a ha).1.trans hR1),
      (h5 a ha).2.1.trans (mul_le_mul_of_nonneg_right hR1 hg.le), (h5 a ha).2.2.trans hR1⟩
  · have h6 := hg4 |B| (abs_nonneg B)
    rw [collarWeight, abs_mul, abs_abs, ← abs_mul] at h6
    refine h6.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hM5) hg.le)
    gcongr
    · exact (mul_le_of_le_one_right (by linarith) hμ.2).trans hR2
    · exact max_le ht2.le zero_le_one
  · rw [hq.deriv, abs_neg, abs_mul, abs_mul, abs_of_pos hg, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hM5) hg.le
    exact mul_le_mul_of_nonneg_left ((abs_neckCut_le t).trans (by linarith)) (abs_nonneg B)
  · rcases le_or_gt t 0 with h6 | h6
    · rw [s4 (h6.trans (by positivity)), abs_zero, zero_div, mul_zero] at c3
      rw [le_antisymm c3 (abs_nonneg _), zero_mul]
      linarith
    · rw [he, max_eq_right (by linarith), add_zero]
      refine le_trans ?_ hM3
      calc |k'| * (R * μ) = |k'| * μ * R := by ring
        _ ≤ _ := by gcongr
  · linarith
  · rcases le_or_gt t (μ / 16) with h6 | h6
    · have h7 : E.field η μ h (s, z, t) = (0, 1) := if_pos h6
      rw [h7]
      simp [stripNorm]
    · refine mul_sq_mul_le_one hK hR hP0.le hμ0 hg (hg1.trans hR2) ?_ hV' (y2.trans ?_) ?_
      · unfold stripNorm
        positivity
      · gcongr
        exact mul_le_of_le_one_left hg.le hη1
      · rw [hg0, collarHeight_eq hμ0 h6.le]
        exact hp.mul_le (by linarith)

end SeibergWitten.HeegaardPlug

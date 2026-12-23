/-
The entries of the zero modes along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative

/-!
# The entries of modes along a curve

The modes of both types consist of a one-form and a spinor. Near the curve both have nearly the
length of the normal field, or of the conormal spinor, on the curve.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_norm_mode_sub_le`: the variations of vortices.
* `SeibergWitten.VortexSurface.exists_abs_norm_comode_sub_le`: the modes of the second type.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The first entry of a mode of the second type at the curve, for a conormal spinor `w`. -/
theorem norm_sum_unit_mul {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {D : Fin 4 → ℍ[ℝ]} (hD : ∀ k, imQ v * D k = D k * imQ n) (h0 : ∑ k, star (unit k) * D k = 0)
    (h1 : ∀ a, imQ v * a = a * imQ n → ‖∑ k, ⟪D k, a⟫ • unit k‖ = ‖a‖) {w : ℍ[ℝ]}
    (hw : ∀ a b, imQ v * a = a * imQ n → imQ v * b = b * imQ n →
      ⟪w, star (∑ k, ⟪D k, a⟫ • unit k) * b⟫ = 0) :
    ‖(1 / 2 : ℝ) • (∑ k, unit k * w * imQ n * star (D k)).im‖ = ‖w‖ := by
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v n
  obtain ⟨τ, hτ, hτ1⟩ : ∃ τ, imQ v * τ = τ * imQ n ∧ ‖τ‖ = 1 := by
    refine ⟨‖alphaPart v n q‖⁻¹ • alphaPart v n q, ?_, ?_⟩
    · rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart hv hn]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  have hN : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  have hτ2 : τ * star τ = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hτ1, mul_one,
      Quaternion.coe_one]
  set ν := ∑ k, ⟪D k, τ⟫ • unit k with hν
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℝ, ∀ k, D k = ⟪D k, τ⟫ • τ + b k • (τ * imQ n) := by
    refine ⟨fun k => ⟪D k * star τ, imQ v⟫, fun k => ?_⟩
    have h2 := (norm_sq_smul_eq hv hτ (hD k)).1
    rwa [hτ1, one_pow, one_smul] at h2
  set ν' := ∑ k, b k • unit k with hν'
  have h2 : star ν * τ + star ν' * (imQ v * τ) = 0 := by
    rw [← h0, hν, hν', star_sum, star_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [hb k]
    rw [hτ, Quaternion.star_smul, Quaternion.star_smul, mul_add, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc]
  have h3 : ν = imQ v * ν' := by
    have h4 := congrArg (fun x => star (x * star τ)) h2
    simp only [add_mul, mul_assoc, hτ2, mul_one, zero_mul, star_add, star_zero, star_star, star_mul,
      star_imQ] at h4
    rw [neg_mul] at h4
    exact add_neg_eq_zero.1 h4
  have h4 : ∑ k, unit k * w * imQ n * star (D k) =
      ν * w * imQ n * star τ + ν' * w * star τ := by
    rw [hν, hν']
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [hb k]
    rw [star_add, Quaternion.star_smul, Quaternion.star_smul, star_mul, star_imQ, mul_add,
      mul_smul_comm, mul_smul_comm, mul_assoc _ (imQ n) (-imQ n * star τ), ← mul_assoc (imQ n),
      mul_neg, hN, neg_neg, one_mul]
    simp only [smul_mul_assoc]
  -- the product `ν w` is in the other line
  have h5 : imQ v * (ν * w) = -(ν * w * imQ n) := by
    have h6 := hw τ _ hτ (imQ_mul_alphaPart (φ := ν * w) hv hn)
    have h7 (a b : ℍ[ℝ]) : ⟪w, star a * b⟫ = ⟪a * w, b⟫ := by
      simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, star_mul, star_star]
      ring
    have h8 : alphaPart v n (ν * w) = 0 := by
      rw [h7] at h6
      nth_rw 1 [← alphaPart_add_betaPart v n (ν * w)] at h6
      rwa [inner_add_left, real_inner_comm _ (betaPart v n (ν * w)), inner_alphaPart_betaPart hv hn,
        add_zero, inner_self_eq_zero] at h6
    rw [← alphaPart_add_betaPart v n (ν * w), h8, zero_add, imQ_mul_betaPart hv hn]
  have h6 : ν' * w = ν * w * imQ n := by
    have h7 : ν' = -(imQ v * ν) := by
      rw [h3, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_mul, one_mul, neg_neg]
    rw [h7, neg_mul, mul_assoc, h5, neg_neg]
  have h7 : (ν * w * imQ n * star τ).re = 0 := by
    refine re_mul_star_eq_zero hv hτ ?_
    rw [← mul_assoc, h5, neg_mul]
  have h8 : (ν * w * imQ n * star τ).im = ν * w * imQ n * star τ := by
    nth_rw 2 [← Quaternion.re_add_im (ν * w * imQ n * star τ)]
    rw [h7, Quaternion.coe_zero, zero_add]
  have h9 : ‖ν‖ = 1 := (h1 τ hτ).trans hτ1
  rw [h4, h6, ← two_smul ℝ, Quaternion.im_smul, smul_smul, h8, norm_smul]
  simp only [norm_mul, h9, norm_star, hτ1, norm_imQ hn]
  norm_num

/-- Spinors of a line are nearly in the nearby lines. -/
theorem norm_betaPart_le_of_mul_eq {a b a' b' : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (hb' : b' ⬝ᵥ b' = 1) {w : ℍ[ℝ]} (hw : imQ a' * w = w * imQ b') :
    ‖betaPart a b w‖ ≤ (‖imQ a - imQ a'‖ + ‖imQ b - imQ b'‖) * ‖w‖ := by
  have h1 : w = -(imQ a' * w * imQ b') := by
    rw [hw, mul_assoc, imQ_mul_self_of_dotProduct_self hb', mul_neg, mul_one, neg_neg]
  have h2 : betaPart a b w =
      (1 / 2 : ℝ) • ((imQ a - imQ a') * w * imQ b' + imQ a * w * (imQ b - imQ b')) := by
    rw [betaPart]
    nth_rw 1 [h1]
    congr 1
    noncomm_ring
  rw [h2, norm_smul]
  have h3 := norm_add_le ((imQ a - imQ a') * w * imQ b') (imQ a * w * (imQ b - imQ b'))
  simp only [norm_mul, norm_imQ ha, norm_imQ hb', mul_one, one_mul] at h3
  rw [Real.norm_of_nonneg (by norm_num)]
  nlinarith [norm_nonneg (imQ a - imQ a'), norm_nonneg (imQ b - imQ b'), norm_nonneg w,
    mul_nonneg (norm_nonneg (imQ a - imQ a')) (norm_nonneg w),
    mul_nonneg (norm_nonneg (imQ b - imQ b')) (norm_nonneg w)]

/-- The first entry of a mode of the second type depends continuously on the curve. -/
theorem norm_sum_unit_mul_sub_le {a b : Fin 3 → ℝ} (hb : b ⬝ᵥ b = 1) {D D' : Fin 4 → ℍ[ℝ]}
    {ε M : ℝ} (hab : ‖imQ a - imQ b‖ ≤ ε) (hM : ∀ k, ‖D k‖ ≤ M) (hD : ∀ k, ‖D k - D' k‖ ≤ ε)
    (w : ℍ[ℝ]) : ‖(∑ k, unit k * w * imQ a * star (D k)).im -
      (∑ k, unit k * w * imQ b * star (D' k)).im‖ ≤ 4 * (M + 1) * ε * ‖w‖ := by
  have h1 (q : ℍ[ℝ]) : ‖q.im‖ ≤ ‖q‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp [sq_nonneg]
  have hε : 0 ≤ ε := (norm_nonneg _).trans hab
  rw [← Quaternion.im_sub, ← Finset.sum_sub_distrib]
  refine (h1 _).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (Finset.sum_const ((M + 1) * ε * ‖w‖)) |>.trans_eq (by simp; ring)))
  have h2 : unit k * w * imQ a * star (D k) - unit k * w * imQ b * star (D' k) =
      unit k * w * ((imQ a - imQ b) * star (D k)) + unit k * w * imQ b * star (D k - D' k) := by
    rw [star_sub]
    noncomm_ring
  have h3 : ‖unit k‖ = 1 := by rw [← unitBasis_apply, unitBasis.norm_eq_one]
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_star, h3, norm_imQ hb, one_mul, mul_one]
  have h4 := mul_le_mul hab (hM k) (norm_nonneg _) hε
  nlinarith [mul_le_mul_of_nonneg_left h4 (norm_nonneg w),
    mul_le_mul_of_nonneg_left (hD k) (norm_nonneg w)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Where a spinor on a normal disc is not zero. -/
theorem IsTestField.foot_mem (hd : IsRetraction e σ d foot R) {w : ℝ → Y → ℍ[ℝ]}
    (hW : IsTestField Ω (spread σ d foot w)) {p : ℝ × Y} (hp : spread σ d foot w p.1 p.2 ≠ 0) :
    p ∈ Ω ∧ ‖σ p.1 p.2‖ < d ∧ σ (foot p).1 (foot p).2 = 0 ∧ foot p ∈ Ω := by
  have hd0 := hd.pos
  have h1 : ‖σ p.1 p.2‖ < d := by
    by_contra h
    refine hp ?_
    rw [spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos, zero_smul]
    rw [sub_nonpos, le_div_iff₀ hd0]
    linarith [not_lt.1 h]
  have h2 := hd.eq_zero p h1
  refine ⟨hW.2.2 (subset_tsupport _ hp), h1, h2, hW.2.2 (subset_tsupport _ ?_)⟩
  show spread σ d foot w (foot p).1 (foot p).2 ≠ 0
  rw [spread, show foot ((foot p).1, (foot p).2) = foot p from hd.eq_self _ h2, tubeCutoff, h2,
    norm_zero, mul_zero, zero_div, sub_zero, Real.smoothTransition.one_of_one_le one_le_two,
    one_smul]
  exact right_ne_zero_of_smul hp

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hv1 hσ

/-- At the curve the two entries of a conormal mode have the same length. -/
theorem IsNormalSection.norm_sum_unit_mul {p : ℝ × Y} (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0) {w : ℍ[ℝ]}
    (hw : ∀ a b : ℍ[ℝ], imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) →
      imQ (v p.1 p.2) * b = b * imQ (direction he u p.2) →
        ⟪w, star (normalVector e σ p.1 p.2 a) * b⟫ = 0) :
    ‖(1 / 2 : ℝ) • (∑ k, unit k * w * imQ (direction he u p.2) *
      star (pathDeriv e σ p.1 p.2 (unit k))).im‖ = ‖w‖ := by
  have hs := hσ.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hN (a : ℍ[ℝ]) (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2)) :
      ‖normalVector e σ p.1 p.2 a‖ = ‖a‖ := by
    obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
    have h1 := hC p.1 p.2 hp a ha
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (sub_eq_zero.1 (abs_nonpos_iff.1 h1))
  have hD (k : Fin 4) : imQ (v p.1 p.2) * pathDeriv e σ p.1 p.2 (unit k) =
      pathDeriv e σ p.1 p.2 (unit k) * imQ (direction he u p.2) := by
    have h1 := pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (f := fun s z => imQ (v s z))
      ((imQCLM.contMDiff.comp hv).mdifferentiableAt (x := p) (by simp)) hs (unit k)
    have h2 := pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (g := fun _ z => imQ (direction he u z)) hs (((imQCLM.contMDiff.comp hn).comp
        contMDiff_snd).mdifferentiableAt (x := p) (by simp)) (unit k)
    simp only [ContinuousLinearMap.mul_apply', h0, mul_zero, zero_mul, zero_add, add_zero] at h1 h2
    rw [← h1, ← h2]
    simp only [hσ.imQ_mul]
  have h0' : ∑ k, star (unit k) * pathDeriv e σ p.1 p.2 (unit k) = 0 := by
    obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
    have h1 := hC p.1 p.2 hp
    have h2 (h : ℍ[ℝ]) : pathDeriv e (fun s z => ‖σ s z‖ ^ 2) p.1 p.2 h = 0 := by
      rw [pathDeriv_norm_sq hs, h0, inner_zero_right, mul_zero]
    simp only [pathGradient, h2, zero_smul, Finset.sum_const_zero, star_zero, zero_mul, smul_zero,
      sub_zero, h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
    simpa [pathDirac_eq_sum, spinorDeriv, h0, dirac, SeibergWitten.spinorDeriv, clifford] using
      norm_le_zero_iff.1 h1
  exact VortexSurface.norm_sum_unit_mul (hv1 _ _) (hn1 _) hD h0' hN hw

variable [T2Space Y] [CompactSpace Y]

include hd hc

/-- Spinors with bounded derivatives are near their values on the curve. -/
theorem exists_norm_sub_foot_le (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ X : ℝ → Y → ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => X p.1 p.2) →
      (∀ t y k, ‖pathDeriv e X t y (unit k)‖ ≤ K) → ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Ω →
        ‖X p.1 p.2 - X (foot p).1 (foot p).2‖ ≤ C * ‖σ p.1 p.2‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  refine ⟨4 * |K| * C, by positivity, fun X hX hK p hp hf => ?_⟩
  set x := X p.1 p.2 - X (foot p).1 (foot p).2
  have hr := hσ.mem_regularSet hn1 hv1 hf (hd.eq_zero p hp)
  have h1 (q : ℝ × Y) (h : ℍ[ℝ]) :
      pathDeriv e (fun t y => ⟪x, X t y⟫) q.1 q.2 h = ⟪x, pathDeriv e X q.1 q.2 h⟫ := by
    have h2 := pathDeriv_comp (e := e) (g := innerSL ℝ x) (hX.mdifferentiableAt (x := q) (by simp))
      (innerSL ℝ x).differentiableAt h
    rwa [(innerSL ℝ x).fderiv] at h2
  have h2 := abs_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hp hr
    (G := fun t y => ⟪x, X t y⟫) (K := ‖x‖ * (4 * |K|)) fun q _ _ => ⟨.of_forall fun z =>
      (innerSL ℝ x).contDiff.contMDiff.contMDiffAt.comp z (hX z), fun h => ?_⟩
  · have h3 : ⟪x, X p.1 p.2⟫ - ⟪x, X (foot p).1 (foot p).2⟫ = ‖x‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    rw [h3, abs_of_nonneg (sq_nonneg _)] at h2
    rcases eq_or_ne ‖x‖ 0 with h4 | h4
    · rw [h4]
      positivity
    · refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg x) h4.symm)
      linarith
  · rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [pathDeriv_eq_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      (Finset.sum_const (|K| * ‖h‖)) |>.trans_eq (by simp; ring))
    rw [norm_smul, mul_comm]
    refine mul_le_mul ((hK _ _ k).trans (le_abs_self K)) ?_ (norm_nonneg _) (abs_nonneg K)
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [← unitBasis_apply, unitBasis.norm_eq_one, one_mul]

include hvl

/-- The unit fields near the curve are near their values on the curve. -/
theorem exists_norm_field_sub_foot_le : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Ω →
    ‖imQ (v p.1 p.2) - imQ (v (foot p).1 (foot p).2)‖ ≤ C * ‖σ p.1 p.2‖ ∧
      ‖imQ (direction he u p.2) - imQ (direction he u (foot p).2)‖ ≤ C * ‖σ p.1 p.2‖ := by
  obtain ⟨K₁, hK₁⟩ : ∃ K, ∀ t y k, ‖pathDeriv e (fun t y => imQ (v t y)) t y (unit k)‖ ≤ K := by
    choose K hK using fun k : Fin 4 => hvl [k]
    refine ⟨∑ k, ‖imQCLM‖ * |K k|, fun t y k => ?_⟩
    have h1 := pathDeriv_comp (e := e) (g := imQCLM) (hv.mdifferentiableAt (x := (t, y)) (by simp))
      imQCLM.differentiableAt (unit k)
    rw [imQCLM.fderiv] at h1
    refine (congrArg norm h1).trans_le ((imQCLM.le_opNorm _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((hK k t y).trans (le_abs_self _)) (norm_nonneg _)).trans ?_
    exact Finset.single_le_sum (f := fun k => ‖imQCLM‖ * |K k|)
      (fun k _ => by positivity) (Finset.mem_univ k)
  obtain ⟨K₂, -, hK₂⟩ := exists_norm_pathDeriv_le he (imQCLM.contMDiff.comp hn)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K₁
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K₂
  refine ⟨C₁ + C₂, by positivity, fun p hp hf => ⟨?_, ?_⟩⟩
  · refine (h1 _ (imQCLM.contMDiff.comp hv) hK₁ p hp hf).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · refine (h2 (fun _ => imQCLM ∘ direction he u) ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)
      (fun t y k => hK₂ k t y) p hp hf).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The entries of the variation of a vortex have nearly the length of the normal field. -/
theorem exists_abs_norm_mode_sub_le : ∃ K : ℝ, ∀ w : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot w) →
    (∀ t y, imQ (v t y) * w t y = w t y * imQ (direction he u y)) → ∀ t y,
      |‖star (normalVector e σ t y (normalField he u v σ d foot w t y)) * imQ (v t y)‖ ^ 2 -
        ‖spread σ d foot w t y‖ ^ 2| ≤ K * ‖σ t y‖ * ‖spread σ d foot w t y‖ ^ 2 ∧
      |‖normalField he u v σ d foot w t y‖ ^ 2 - ‖spread σ d foot w t y‖ ^ 2| ≤
        K * ‖σ t y‖ * ‖spread σ d foot w t y‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_norm_field_sub_foot_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C', h2⟩ := hσ.exists_normalVector_le
  refine ⟨(4 * C ^ 2 + |C'|) * d, fun w hW hw t y => ?_⟩
  rw [norm_mul, norm_star, norm_imQ (hv1 t y), mul_one]
  rcases eq_or_ne (spread σ d foot w t y) 0 with h0 | h0
  · simp [normalField, h0, alphaPart, normalVector]
  obtain ⟨hp, hp1, hp2, hp3⟩ := hW.foot_mem hd (p := (t, y)) h0
  obtain ⟨h3, h4⟩ := h1 (t, y) hp1 hp3
  have h5 : imQ (v (foot (t, y)).1 (foot (t, y)).2) * spread σ d foot w t y =
      spread σ d foot w t y * imQ (direction he u (foot (t, y)).2) := by
    rw [spread, mul_smul_comm, hw, smul_mul_assoc]
  have h6 := norm_betaPart_le_of_mul_eq (hv1 t y) (hn1 _) h5 (b := direction he u y)
  have h7 := norm_sq_eq (φ := spread σ d foot w t y) (hv1 t y) (hn1 y)
  have h8 := h2 t y hp _ (imQ_mul_alphaPart (φ := spread σ d foot w t y) (hv1 t y) (hn1 y))
  rw [normalField]
  generalize alphaPart (v t y) (direction he u y) (spread σ d foot w t y) = a at *
  generalize betaPart (v t y) (direction he u y) (spread σ d foot w t y) = b at *
  generalize spread σ d foot w t y = W at *
  have hd0 := hd.pos
  have h9 : ‖b‖ ≤ 2 * C * ‖σ t y‖ * ‖W‖ :=
    h6.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h10 : ‖b‖ ^ 2 ≤ 4 * C ^ 2 * d * ‖σ t y‖ * ‖W‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h9 2).trans ?_
    have h11 : ‖σ t y‖ ^ 2 ≤ d * ‖σ t y‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hp1.le (norm_nonneg _)
    calc (2 * C * ‖σ t y‖ * ‖W‖) ^ 2 = 4 * C ^ 2 * ‖W‖ ^ 2 * ‖σ t y‖ ^ 2 := by ring
      _ ≤ 4 * C ^ 2 * ‖W‖ ^ 2 * (d * ‖σ t y‖) := mul_le_mul_of_nonneg_left h11 (by positivity)
      _ = _ := by ring
  have h11 : C' * ‖σ t y‖ ^ 2 * ‖a‖ ^ 2 ≤ |C'| * d * ‖σ t y‖ * ‖W‖ ^ 2 := by
    have h12 : ‖a‖ ^ 2 ≤ ‖W‖ ^ 2 := by linarith [sq_nonneg ‖b‖]
    have h13 : ‖σ t y‖ ^ 2 ≤ d * ‖σ t y‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hp1.le (norm_nonneg _)
    calc C' * ‖σ t y‖ ^ 2 * ‖a‖ ^ 2 ≤ |C'| * ‖σ t y‖ ^ 2 * ‖a‖ ^ 2 := by
          gcongr
          exact le_abs_self C'
      _ ≤ |C'| * (d * ‖σ t y‖) * ‖W‖ ^ 2 := by gcongr
      _ = _ := by ring
  have h12 : (4 * C ^ 2 + |C'|) * d * ‖σ t y‖ * ‖W‖ ^ 2 =
      4 * C ^ 2 * d * ‖σ t y‖ * ‖W‖ ^ 2 + |C'| * d * ‖σ t y‖ * ‖W‖ ^ 2 := by ring
  have h13 : 0 ≤ |C'| * d * ‖σ t y‖ * ‖W‖ ^ 2 := by positivity
  have h14 := sq_nonneg ‖b‖
  obtain ⟨h15, h16⟩ := abs_le.1 h8
  rw [h12, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The first entry of a mode of the second type has nearly the length of the spinor. -/
theorem exists_abs_norm_comode_sub_le : ∃ K : ℝ, ∀ w : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w → ∀ t y,
      |‖-(1 / 2 : ℝ) • (∑ k, unit k * spread σ d foot w t y * imQ (direction he u y) *
          star (pathDeriv e σ t y (unit k))).im‖ ^ 2 - ‖spread σ d foot w t y‖ ^ 2| ≤
        K * ‖σ t y‖ * ‖spread σ d foot w t y‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_norm_field_sub_foot_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ t y k, ‖pathDeriv e σ t y (unit k)‖ ≤ M ∧ ∀ l,
      ‖pathDeriv e (fun t y => pathDeriv e σ t y (unit k)) t y (unit l)‖ ≤ M := by
    choose A hA using hσ.exists_norm_le
    refine ⟨∑ k, |A [k]| + ∑ k, ∑ l, |A [l, k]|, by positivity, fun t y k => ⟨?_, fun l => ?_⟩⟩
    · refine ((hA [k] t y).1.trans (le_abs_self _)).trans ?_
      have h2 := Finset.single_le_sum (f := fun k => |A [k]|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
      have h3 : 0 ≤ ∑ k, ∑ l, |A [l, k]| := by positivity
      exact h2.trans (le_add_of_nonneg_right h3)
    · refine ((hA [l, k] t y).1.trans (le_abs_self _)).trans ?_
      have h2 := Finset.single_le_sum (f := fun k => ∑ l, |A [l, k]|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      have h3 := Finset.single_le_sum (f := fun l => |A [l, k]|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
      have h4 : 0 ≤ ∑ k, |A [k]| := by positivity
      exact (h3.trans h2).trans (le_add_of_nonneg_left h4)
  obtain ⟨C', hC', h2⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc M
  have hd0 := hd.pos
  set L := 2 * (M + 1) * (C + C') with hL
  refine ⟨L * (2 + L * d), fun w hW hw t y => ?_⟩
  rcases eq_or_ne (spread σ d foot w t y) 0 with h0 | h0
  · simp [h0]
  obtain ⟨hp, hp1, hp2, hp3⟩ := hW.foot_mem hd (p := (t, y)) h0
  have h3 := hσ.norm_sum_unit_mul hn hn1 hv hv1 hp3 hp2 (w := spread σ d foot w t y)
    fun a b ha hb => by
      rw [spread, real_inner_smul_left]
      exact mul_eq_zero_of_right _ (hw _ _ hp2 a b ha hb)
  have h4 := norm_sum_unit_mul_sub_le (hn1 (foot (t, y)).2) (ε := (C + C') * ‖σ t y‖) (M := M)
    (D := fun k => pathDeriv e σ t y (unit k))
    (D' := fun k => pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k))
    ((h1 (t, y) hp1 hp3).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun k => (hM t y k).1) (fun k => (h2 _ (contMDiff_pathDeriv he hσ.contMDiff (unit k))
      (fun t y l => (hM t y k).2 l) (t, y) hp1 hp3).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (spread σ d foot w t y)
  generalize (∑ k, unit k * spread σ d foot w t y * imQ (direction he u y) *
    star (pathDeriv e σ t y (unit k))).im = x at *
  generalize (∑ k, unit k * spread σ d foot w t y * imQ (direction he u (foot (t, y)).2) *
    star (pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k))).im = x' at *
  generalize ‖spread σ d foot w t y‖ = W at *
  have hs : 0 ≤ ‖σ t y‖ := norm_nonneg _
  have hW0 : 0 ≤ W := h3 ▸ norm_nonneg _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h3
  have h5 : |‖x‖ - ‖x'‖| ≤ 2 * L * ‖σ t y‖ * W :=
    (abs_norm_sub_norm_le _ _).trans (h4.trans_eq (by rw [hL]; ring))
  obtain ⟨h6, h7⟩ := abs_le.1 h5
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
  have hL0 : 0 ≤ L := by positivity
  have h8 : L * ‖σ t y‖ ≤ L * d := mul_le_mul_of_nonneg_left hp1.le hL0
  have h9 : |1 / 2 * ‖x‖ - W| ≤ L * ‖σ t y‖ * W := abs_le.2 ⟨by linarith, by linarith⟩
  have h10 : 1 / 2 * ‖x‖ + W ≤ (2 + L * d) * W := by
    nlinarith [(abs_le.1 h9).2, mul_le_mul_of_nonneg_right h8 hW0]
  have h11 : (1 / 2 * ‖x‖) ^ 2 - W ^ 2 = (1 / 2 * ‖x‖ - W) * (1 / 2 * ‖x‖ + W) := by ring
  rw [h11, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * ‖x‖ + W)]
  exact (mul_le_mul h9 h10 (by positivity) (by positivity)).trans_eq (by ring)

end SeibergWitten.VortexSurface

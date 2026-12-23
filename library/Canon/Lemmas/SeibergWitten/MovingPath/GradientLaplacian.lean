/-
The Laplacian of the derivative of the spinor for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorSpinor
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureBounds
import Canon.Lemmas.SeibergWitten.MovingPath.Holomorphic

/-!
# The Laplacian of the derivative of the spinor for a moving field

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. If the spinor is bounded and the curvature is at most a multiple of `r`, then
the formula of Bochner bounds the Laplacian of `|∇ φ|²` from below by `|∇ ∇ φ|²` and
`- r (|∇ φ|² + 1)`.

## Main results

* `SeibergWitten.MovingPath.exists_le_metricLaplacian_gradientNorm_sq`: the formula of Bochner.
* `SeibergWitten.MovingPath.exists_le_metricLaplacian_gradient_spinor`: the bound.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The inequality behind the bound of the Laplacian of `|∇ φ|²`. -/
theorem le_of_bochner {K r G H x : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r) (hG : 0 ≤ G)
    (h : 2 * H ^ 2 - K * G * (r * (1 + G) + H) ≤ x) :
    3 / 2 * H ^ 2 - (K ^ 2 + 2 * K) * r * (G ^ 2 + 1) ≤ x := by
  have h1 : K * G * (r * (1 + G)) ≤ K * (2 * (r * (G ^ 2 + 1))) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have h2 : G * (1 + G) ≤ 2 * (G ^ 2 + 1) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hr)]
  have h2 : K ^ 2 * G ^ 2 ≤ K ^ 2 * (r * (G ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg G]) (sq_nonneg K)
  linarith [sq_nonneg (H - K * G), mul_nonneg (sq_nonneg K) (sq_nonneg G)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The formula of Bochner** for the Laplacian of the metric. Here `L` bounds the curvature, `M`
its divergence and `P` the derivative of the Laplacian of the spinor. -/
theorem exists_le_metricLaplacian_gradientNorm_sq : ∃ K, 0 ≤ K ∧ ∀ a f,
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily f → ∀ t y L M P,
      (∀ i j, |pathCurvature he u a i j t y| ≤ L) →
      (∀ j, |∑ i, pathDeriv e i (pathCurvature he u a i j) t y| ≤ M) →
      (∀ j, ‖covariantPath he u a j (covariantLaplacian he u a f) t y‖ ≤ P) →
      2 * hessianNorm he u a f t y ^ 2 - K * gradientNorm he u a f t y * (‖f t y‖ +
        gradientNorm he u a f t y + hessianNorm he u a f t y + L * gradientNorm he u a f t y +
          M * ‖f t y‖ + P) ≤ metricLaplacian he (fun t y => gradientNorm he u a f t y ^ 2) t y := by
  obtain ⟨K, hK, h⟩ := exists_le_pathLaplacian_gradientNorm_sq (he := fun _ : ℝ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨B, hB, hb⟩ := exists_norm_le_of_continuous
    fun i => (contMDiff_frameDivergence he i).continuous
  refine ⟨K + 8 + 24 * B, by positivity, fun a f ha hf t y L M P hL hM hP => ?_⟩
  have h1 := h 0 rfl a f ha hf t y L M hL hM
  have h2 (i : Option (Fin 3)) := abs_pathDeriv_gradientNorm_sq_le (he := he) hdir hn ha hf i t y
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := a) (f := f) t y
  have hH := hessianNorm_nonneg (he := he) (u := u) (a := a) (f := f) t y
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL none none)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM none)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP none)
  have h3 : |∑ j, ⟪covariantPath he u a j f t y,
      covariantPath he u a j (covariantLaplacian he u a f) t y⟫| ≤
        4 * (gradientNorm he u a f t y * P) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (gradientNorm he u a f t y * P) fun j _ => ?_).trans_eq (by simp))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_covariantPath_le j t y) (hP j)
      (norm_nonneg _) hG)
  have h4 : |∑ j, frameDivergence he j y *
      frameDeriv e j (fun y => gradientNorm he u a f t y ^ 2) y| ≤
        3 * (B * (8 * (gradientNorm he u a f t y * hessianNorm he u a f t y))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (B * (8 * (gradientNorm he u a f t y * hessianNorm he u a f t y))) fun j _ => ?_).trans_eq
        (by simp))
    rw [abs_mul]
    exact mul_le_mul (hb j y) (h2 (some j)) (abs_nonneg _) hB
  rw [metricLaplacian]
  have hf0 := norm_nonneg (f t y)
  set G := gradientNorm he u a f t y
  set H := hessianNorm he u a f t y
  have h5 : 0 ≤ G * (‖f t y‖ + G + H + L * G + M * ‖f t y‖) := by positivity
  have h6 : 0 ≤ B * (G * (‖f t y‖ + G + L * G + M * ‖f t y‖ + P)) := by positivity
  have h7 : 0 ≤ K * (G * P) := by positivity
  linarith [(abs_le.1 h3).1, (abs_le.1 h4).1]

include hdir hn in
/-- The derivative of the terms of lower order in the Laplacian of the spinor. -/
theorem exists_norm_covariantPath_laplacianRemainder_le : ∃ C, 0 ≤ C ∧ ∀ a f,
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily f →
      IsSmoothFunctionFamily (laplacianRemainder he u 0 a f) ∧ ∀ j t y,
        ‖covariantPath he u a j (laplacianRemainder he u 0 a f) t y‖ ≤
          C * (‖f t y‖ + gradientNorm he u a f t y + hessianNorm he u a f t y) := by
  have hR := isLowerOrderOn_laplacianRemainder (he := fun _ : ℝ => he) (u := fun _ => u)
    (b := fun _ => (0 : Y → Fin 3 → ℝ)) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    (isCompact_singleton (x := (0 : ℝ))) (contMDiff_const (c := (0 : Fin 3 → ℝ)))
  obtain ⟨K, hK, h⟩ := hR.bound 1
  refine ⟨16 * K, by positivity, fun a f ha hf => ⟨hR.smooth 0 ha hf, fun j t y => ?_⟩⟩
  refine (jetSize_covariantPath_le (he := he) (u := u) 0 j t y).trans
    ((h 0 rfl a f ha hf t y).trans ((mul_le_mul_of_nonneg_left (jetSize_two_le t y) hK).trans ?_))
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := a) (f := f) t y
  have h1 : 0 ≤ K * (15 * ‖f t y‖ + 12 * gradientNorm he u a f t y) := by positivity
  linarith

include hdir hn in
omit [CompactSpace Y] in
/-- The derivative of the length of the derivative of a path of spinors. -/
theorem sum_pathDeriv_gradientNorm_sq_sq_le {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    ∑ i, pathDeriv e i (fun t y => gradientNorm he u a f t y ^ 2) t y ^ 2 ≤
      4 * gradientNorm he u a f t y ^ 2 * hessianNorm he u a f t y ^ 2 := by
  have hd (j : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath (he := he) hdir ha j hf
  have h1 (i : Option (Fin 3)) : pathDeriv e i (fun t y => gradientNorm he u a f t y ^ 2) t y ^ 2 ≤
      4 * gradientNorm he u a f t y ^ 2 *
        ∑ j, ‖covariantPath he u a i (covariantPath he u a j f) t y‖ ^ 2 := by
    have h2 (j : Option (Fin 3)) : pathDeriv e i (fun t y => ‖covariantPath he u a j f t y‖ ^ 2) t y
        = 2 * ⟪covariantPath he u a j f t y,
          covariantPath he u a i (covariantPath he u a j f) t y⟫ := by
      have h3 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn i (hd j) (hd j)) t) y
      simp only [real_inner_self_eq_norm_sq] at h3
      rw [h3, real_inner_comm, two_mul]
    have h3 : |∑ j, ⟪covariantPath he u a j f t y,
        covariantPath he u a i (covariantPath he u a j f) t y⟫| ≤
        ∑ j, ‖covariantPath he u a j f t y‖ *
          ‖covariantPath he u a i (covariantPath he u a j f) t y‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => abs_real_inner_le_norm _ _)
    have h4 := (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h3 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _))
    simp only [gradientNorm_sq]
    rw [pathDeriv_sum _ fun j => isSmoothFunctionFamily_norm_sq (hd j)]
    simp only [h2, ← Finset.mul_sum]
    linarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp only [hessianNorm_sq, gradientNorm_sq, ← Finset.mul_sum]
  rw [Finset.sum_comm]

variable [T2Space Y]

include hdir hn in
/-- **The Laplacian of the derivative of the spinor.** -/
theorem exists_le_metricLaplacian_gradient_spinor (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v r z t y, 1 ≤ r →
    IsSizedAt he u D l v r z t y →
      3 / 2 * hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 - C * r *
        (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 + 1) ≤
      metricLaplacian he (fun t y =>
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) t y := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_metricLaplacian_gradientNorm_sq (he := he) hdir hn
  obtain ⟨K₂, hK₂, h₂⟩ := exists_curvature_bounds (he := he) hdir hn D
  obtain ⟨Q, hQ, h₃⟩ := exists_norm_unitPath_imQ_le he D
  obtain ⟨K₄, hK₄, h₄⟩ := exists_norm_covariantPath_laplacianRemainder_le (he := he) hdir hn
  set B := 1 + |D|
  have hB : 0 ≤ B := by positivity
  set K₅ := 3 * B ^ 2 + |D| + |D| * B * (1 + Q)
  have hK₅ : 0 ≤ K₅ := by positivity
  set P := K₅ + K₄ * (B + 1)
  have hP : 0 ≤ P := by positivity
  set K := K₁ * (B + 2 + K₂ + K₂ * B + P)
  refine ⟨K ^ 2 + 2 * K, by positivity, fun l v r z t y hr hz => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  obtain ⟨h5, h6⟩ := h₂ l v r z t y hr hz
  have hN0 := norm_nonneg ((z t).2 y)
  have hN : ‖(z t).2 y‖ ≤ B := by nlinarith [hz.norm_sq_le, le_abs_self D]
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hH := hessianNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have h7 (j : Option (Fin 3)) : ‖covariantPath he u (fun t => (z t).1) j
      (covariantLaplacian he u (fun t => (z t).1) fun t => (z t).2) t y‖ ≤
        P * (r * (1 + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) +
          hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) := by
    have f0 := isSmoothFunctionFamily_imQ hz.smooth_direction
    have f1 := isSmoothFunctionFamily_norm_sq hφ
    have f2 : IsSmoothFunctionFamily fun t y => imQ (v t y) * (z t).2 y :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) f0 hφ
    have f3 : IsSmoothFunctionFamily
        fun t y => imQ (v t y) * (z t).2 y * imQ (direction he u y) :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) f2
        (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
    have f4 : IsSmoothFunctionFamily fun t y => ‖(z t).2 y‖ ^ 2 • (z t).2 y := f1.smul hφ
    have f5 : IsSmoothFunctionFamily
        fun t y => l t y • (imQ (v t y) * (z t).2 y * imQ (direction he u y)) :=
      hz.smooth_length.smul f3
    have hv1 := hz.eventually_dotProduct_self.self_of_nhds
    rw [covariantPath_congr (g := fun t y => (r / 2) • (‖(z t).2 y‖ ^ 2 • (z t).2 y +
        l t y • (imQ (v t y) * (z t).2 y * imQ (direction he u y))) +
        laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y)
      (hz.toIsPathAt.eventually.mono fun p hp => covariantLaplacian_eq hdir hn hp),
      covariantPath_add j ((f4.add f5).const_smul _) (h₄ _ _ ha hφ).1,
      covariantPath_const_smul _ j (f4.add f5), covariantPath_add j f4 f5,
      covariantPath_smul j f1 hφ, covariantPath_smul j hz.smooth_length f3,
      covariantPath_mul_direction hdir hn j f2, covariantPath_mul f0 hφ j]
    have g1 := abs_pathDeriv_norm_sq_le (a := fun t => (z t).1) hdir hn hφ j t y
    have g2 := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1)
      (f := fun t => (z t).2) j t y
    have g3 := (derivSize_pathDeriv_le 2 l j t y).trans hz.derivSize_length_le
    have g4 := h₃ l v t y hz.toIsFieldAt j
    have g5 := (h₄ _ _ ha hφ).2 j t y
    have hl := ((norm_le_derivSize 3 l t y).trans hz.derivSize_length_le).trans (le_abs_self D)
    set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
    set H := hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
    set N := ‖(z t).2 y‖
    have g6 : ‖pathDeriv e j (fun t y => ‖(z t).2 y‖ ^ 2) t y • (z t).2 y‖ ≤ 2 * (B * G) * B := by
      rw [norm_smul]
      exact mul_le_mul (g1.trans (by gcongr)) hN hN0 (by positivity)
    have g7 : ‖N ^ 2 • covariantPath he u (fun t => (z t).1) j (fun t => (z t).2) t y‖ ≤
        B ^ 2 * G := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg N)]
      gcongr
    have g8 : ‖pathDeriv e j l t y • (imQ (v t y) * (z t).2 y * imQ (direction he u y))‖ ≤
        |D| * B := by
      rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn y), norm_imQ hv1, one_mul, mul_one]
      exact mul_le_mul ((norm_le_derivSize 2 _ t y).trans (g3.trans (le_abs_self D))) hN hN0
        (abs_nonneg D)
    have g9 : ‖l t y • ((unitPath he j (fun t y => imQ (v t y)) t y * (z t).2 y + imQ (v t y) *
        covariantPath he u (fun t => (z t).1) j (fun t => (z t).2) t y) *
          imQ (direction he u y))‖ ≤ |D| * (Q * B + G) := by
      rw [norm_smul, norm_mul, norm_imQ (hn y), mul_one]
      refine mul_le_mul hl ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
        (abs_nonneg D)
      · rw [norm_mul]
        exact mul_le_mul g4 hN hN0 hQ
      · rwa [norm_mul, norm_imQ hv1, one_mul]
    have g10 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add g6 g7))
      ((norm_add_le _ _).trans (add_le_add g8 g9)))
    refine (norm_add_le _ _).trans ((add_le_add ?_ g5).trans
      (b := K₅ * (r * (1 + G)) + K₄ * (N + G + H)) ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left g10 (by positivity)).trans ?_
      have g11 : 2 * (B * G) * B + B ^ 2 * G + (|D| * B + |D| * (Q * B + G)) ≤ K₅ * (1 + G) := by
        have : 0 ≤ 3 * B ^ 2 + |D| + |D| * B * (1 + Q) * G := by positivity
        simp only [K₅]
        linarith
      have g12 := mul_le_mul_of_nonneg_left g11 hr0
      have g13 : 0 ≤ K₅ * (r * (1 + G)) := by positivity
      linarith
    · have g11 : N + G + H ≤ (B + 1) * (r * (1 + G) + H) := by
        have g12 : 1 + G ≤ r * (1 + G) := le_mul_of_one_le_left (by positivity) hr
        have g13 : B * 1 ≤ B * (r * (1 + G) + H) := by
          gcongr
          linarith
        linarith
      have g12 := mul_le_mul_of_nonneg_left g11 hK₄
      have g13 : 0 ≤ K₅ * H := by positivity
      simp only [P]
      linarith
  have h8 := h₁ _ _ ha hφ t y _ _ _ h5 h6 h7
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set H := hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set N := ‖(z t).2 y‖
  refine le_of_bochner (by positivity) hr hG (le_trans ?_ h8)
  have e1 : G ≤ r * (1 + G) + H := by nlinarith
  have e2 : 1 ≤ r * (1 + G) + H := by nlinarith
  have e3 : N + G + H + K₂ * r * G + K₂ * r * (1 + G) * N + P * (r * (1 + G) + H) ≤
      (B + 2 + K₂ + K₂ * B + P) * (r * (1 + G) + H) := by
    have e4 : N ≤ B * (r * (1 + G) + H) := hN.trans (le_mul_of_one_le_right hB e2)
    have e5 : H ≤ r * (1 + G) + H := by linarith [mul_nonneg hr0 hG]
    have e6 : K₂ * (r * G) ≤ K₂ * (r * (1 + G) + H) :=
      mul_le_mul_of_nonneg_left (by linarith) hK₂
    have e7 : K₂ * (r * (1 + G) * N) ≤ K₂ * ((r * (1 + G) + H) * B) := by
      gcongr
      linarith
    linarith
  have e4 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hK₁ hG)
  linarith

end SeibergWitten.MovingPath

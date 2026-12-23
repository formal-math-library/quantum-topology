/-
The size of the derivatives of a solution for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Density
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorExcess
import Canon.Lemmas.SeibergWitten.MovingPath.PartGradient

/-!
# The size of the derivatives for a moving field

Let `φ = α + β` be the spinor of a solution with the perturbation `r l v`, where the unit field `v`
and the length `l` change in time. Inside a compact set `|∇ φ|²` is at most a multiple of
`r (l - |φ|²)` and `|∇ β|²` is bounded, if the spinor and the curvature have the expected size.

## Main results

* `SeibergWitten.MovingPath.exists_gradientNorm_inside`: the bounds.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The inequality of Cauchy and Schwarz for the derivatives of a sum. -/
private theorem sum_add_sq_le {ι : Type*} [Fintype ι] {x y : ι → ℝ} {a b c d : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : ∑ i, x i ^ 2 ≤ 4 * a * b)
    (hy : ∑ i, y i ^ 2 ≤ 4 * c * d) : ∑ i, (x i + y i) ^ 2 ≤ 4 * (a + c) * (b + d) := by
  have h1 : ∑ i, x i * y i ≤ 2 * (a * d + c * b) := by
    refine abs_le_of_sq_le_sq' ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y).trans
      ((mul_le_mul hx hy (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)).trans ?_))
        (by positivity) |>.2
    linarith [sq_nonneg (a * d - c * b)]
  have h2 : ∑ i, (x i + y i) ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 + 2 * ∑ i, x i * y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- The Laplacian of the length of `β`. -/
theorem exists_le_metricLaplacian_norm_sq_betaField (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v r z t y, 1 ≤ r →
    IsSizedAt he u D l v r z t y → r * ‖betaField he u v z t y‖ ^ 2 ≤ D →
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤ D * r →
      gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 - C ≤
        metricLaplacian he (fun t y => ‖betaField he u v z t y‖ ^ 2) t y := by
  obtain ⟨K, hK, h₁⟩ := exists_covariantLaplacian_betaField (he := he) hdir hn D
  obtain ⟨B, hB, hb⟩ := exists_norm_le_of_continuous
    fun i => (contMDiff_frameDivergence he i).continuous
  refine ⟨4 * (K * |D|) + 9 * B ^ 2 * |D|, by positivity, fun l v r z t y hr hz hs hG2 => ?_⟩
  have hr0 : 0 < r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hβ := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hz.smooth_direction hz.smooth
  have h2 := h₁ l v r z t y hz.toIsFieldAt hz.toIsPathAt
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hg := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaField he u v z) t y
  have hs0 := norm_nonneg (betaField he u v z t y)
  have hN := hz.norm_sq_le
  have hN0 := norm_nonneg ((z t).2 y)
  have hl := hz.toIsFieldAt.length_bounds.2.1
  have h3 : ‖∑ j, frameDivergence he j y •
      covariantPath he u (fun t => (z t).1) (some j) (betaField he u v z) t y‖ ≤
        3 * (B * gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (B * gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y) fun j _ => ?_).trans_eq
        (by simp))
    rw [norm_smul]
    exact mul_le_mul (hb j y) (norm_covariantPath_le _ _ _) (norm_nonneg _) hB
  have h4 := (abs_le.1 ((abs_real_inner_le_norm (betaField he u v z t y) _).trans
    (mul_le_mul_of_nonneg_left h2 hs0))).1
  have h5 := (abs_le.1 ((abs_real_inner_le_norm (betaField he u v z t y) _).trans
    (mul_le_mul_of_nonneg_left h3 hs0))).1
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h4
  rw [metricLaplacian_norm_sq (a := fun t => (z t).1) hdir hn ha hβ, inner_add_right]
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set g := gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y
  set s := ‖betaField he u v z t y‖
  have e1 : s ^ 2 ≤ D := (le_mul_of_one_le_left (sq_nonneg s) hr).trans hs
  have e2 : s * G ≤ |D| := by
    refine (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ hr0) (abs_nonneg D)).2
    have e3 := mul_le_mul hs hG2 (sq_nonneg G) ((sq_nonneg s).trans e1)
    rw [sq_abs]
    linarith
  have e3 : s * ‖(z t).2 y‖ ≤ |D| := by
    refine (abs_le_of_sq_le_sq' ?_ (abs_nonneg D)).2
    rw [sq_abs, mul_pow, sq D]
    exact mul_le_mul e1 hN (sq_nonneg _) ((sq_nonneg s).trans e1)
  have e4 := mul_le_mul_of_nonneg_left (add_le_add e3 e2) hK
  have e5 : B ^ 2 * s ^ 2 ≤ B ^ 2 * |D| := by
    gcongr
    exact e1.trans (le_abs_self D)
  have e6 : 0 ≤ r / 2 * (‖(z t).2 y‖ ^ 2 + l t y) * s ^ 2 := by positivity
  linarith [sq_nonneg (g - 3 * B * s)]

variable [T2Space Y] {A B : Set (ℝ × Y)}

/-- **The size of the derivative of the spinor.** -/
theorem exists_gradientNorm_sq_le_inside {D : ℝ} (hD : 1 ≤ D) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ κ, D ≤ κ ∧ ∀ l v r z, 1 ≤ r →
    (∀ p ∈ B, IsSizedAt he u D l v r z p.1 p.2 ∧ 0 ≤ defect l z p.1 p.2 + D / r) → ∀ p ∈ A,
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 ≤
        κ * r * (defect l z p.1 p.2 + κ / r) := by
  obtain ⟨C₀, hC₀, key⟩ := exists_add_le_of_density he hA hB hAB
  obtain ⟨C₁, hC₁, h₁⟩ := exists_le_metricLaplacian_gradient_spinor (he := he) hdir hn D
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) (u := u) hdir hn
  obtain ⟨C₃, hC₃, h₃⟩ := exists_abs_metricLaplacian_le he
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  set N := C₀ + C₁ + D + 1
  set X := C₁ + N * ((C₂ + C₃) * D)
  have hN : 0 ≤ N := by positivity
  have hX : 0 ≤ X := by positivity
  refine ⟨N + D + X, by linarith, fun l v r z hr hz p hp => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hp', hp0⟩ := hz p (interior_subset (hAB hp))
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hp'.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hp'.smooth.2
  have hφ2 := isSmoothFunctionFamily_norm_sq hφ
  have hd : IsSmoothFunctionFamily (defect l z) := hp'.smooth_length.sub hφ2
  have hf1 : IsSmoothFunctionFamily fun t y => -(N * r) * defect l z t y := hd.const_smul _
  have hf2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => N * D := contMDiff_const
  have h4 (q : ℝ × Y) (hq : q ∈ B) : 0 ≤ r * defect l z q.1 q.2 + D := by
    have := mul_nonneg hr0.le (hz q hq).2
    rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
  have h5 := key (fun t y => gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2)
    (fun t y => -(N * r) * defect l z t y - N * D)
    (fun t y => 3 / 4 * hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2)
    (isSmoothFunctionFamily_gradientNorm_sq hdir ha hφ) (hf1.sub hf2) (C₁ * r) (C₁ * r)
    (N * r * ((C₂ + C₃) * D)) (D * r) r (by positivity) (by positivity) (by positivity)
    (by positivity) hr0 (fun q hq => ⟨sq_nonneg _, by positivity, ?_⟩) (fun q hq => ?_)
    (fun q hq => ?_) (fun q hq => ?_) p hp
  · have h6 : (C₁ * r + N * r * ((C₂ + C₃) * D)) / r = X := by
      rw [div_eq_iff hr0.ne']
      simp only [X]
      ring
    rw [h6] at h5
    have h7 : (N + D + X) * r * (defect l z p.1 p.2 + (N + D + X) / r) =
        (N + D + X) * (r * defect l z p.1 p.2 + D) + (N + D + X) * (N + X) := by
      field_simp
      ring
    have h8 := mul_nonneg (add_nonneg hD0 hX) (h4 p (interior_subset (hAB hp)))
    have h9 : N + X ≤ (N + D + X) * (N + X) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    rw [h7]
    linarith
  · linarith [mul_nonneg hN (h4 q hq)]
  · refine (sum_pathDeriv_gradientNorm_sq_sq_le hdir hn ha hφ q.1 q.2).trans ?_
    have : 0 ≤ gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2 *
      hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2 := by positivity
    linarith
  · linarith [h₁ l v r z q.1 q.2 hr (hz q hq).1]
  · obtain ⟨hq', hq0⟩ := hz q hq
    have h6 := (abs_le.1 (h₂ l v r z q.1 q.2 hq'.toIsPathAt
      hq'.eventually_dotProduct_self.self_of_nhds)).1
    have h7 := (abs_le.1 (h₃ l q.1 q.2).2).2
    have h8 := (derivSize_mono (e := e) (Nat.le_succ 2) l q.1 q.2).trans hq'.derivSize_length_le
    have h9 := h4 q hq
    have h10 := hq'.norm_sq_le
    obtain ⟨-, h11, -⟩ := hq'.toIsFieldAt.length_bounds
    have h12 : defect l z = fun t y => l t y - ‖(z t).2 y‖ ^ 2 := rfl
    rw [metricLaplacian_sub he hf1 hf2, metricLaplacian_const, metricLaplacian_const_mul he hd]
    nth_rw 2 [h12]
    rw [metricLaplacian_sub he hq'.smooth_length hφ2]
    set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2
    set P := ‖(z q.1).2 q.2‖ ^ 2
    set h := defect l z q.1 q.2
    have hG : 0 ≤ G := sq_nonneg _
    have hP : 0 ≤ P := sq_nonneg _
    have h13 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ N * r)
    have h14 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h8 hC₃))
      (by positivity : 0 ≤ N * r)
    have h15 : N * r * (C₂ * P) ≤ N * r * (C₂ * D) := by gcongr
    have h16 : N * r * P * (r * h + D) ≤ N * r * D * (r * h + D) := by gcongr
    have h17 : 0 ≤ N * r * (2 * r * l q.1 q.2 * ‖betaField he u v z q.1 q.2‖ ^ 2) := by positivity
    have h18 : (C₁ * r + C₀ + D * r + r) * G ≤ N * r * G := by
      gcongr
      have : C₀ ≤ C₀ * r := le_mul_of_one_le_right hC₀ hr
      simp only [N]
      linarith
    have h19 : 0 ≤ N * r * G := by positivity
    have h20 : 0 ≤ N * r * P * D := by positivity
    linarith

/-- **The size of the derivative of `β`.** -/
theorem exists_gradientNorm_sq_betaField_le_inside {D : ℝ} (hD : 1 ≤ D) (hB : IsCompact B)
    (hA : IsCompact A) (hAB : A ⊆ interior B) : ∃ κ, 0 ≤ κ ∧
    ∀ l v r z, 1 ≤ r → (∀ p ∈ B, IsSizedAt he u D l v r z p.1 p.2 ∧
      r * ‖betaField he u v z p.1 p.2‖ ^ 2 ≤ D ∧
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 ≤ D * r) → ∀ p ∈ A,
      gradientNorm he u (fun t => (z t).1) (betaField he u v z) p.1 p.2 ^ 2 ≤ κ := by
  obtain ⟨C₀, hC₀, key⟩ := exists_add_le_of_density he hA hB hAB
  obtain ⟨C₁, hC₁, h₁⟩ := exists_le_metricLaplacian_gradient_betaField (he := he) hdir hn D
  obtain ⟨C₂, hC₂, h₂⟩ := exists_le_metricLaplacian_gradient_spinor (he := he) hdir hn D
  obtain ⟨C₃, hC₃, h₃⟩ := exists_le_metricLaplacian_norm_sq_betaField (he := he) hdir hn D
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  set N := C₀ + C₁ + 1
  have hN : 0 ≤ N := by positivity
  refine ⟨C₁ + 2 * C₂ * (D + 1) + (N * C₃ + 2 * N * D) + N * D, by positivity,
    fun l v r z hr hz p hp => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hp', hp0⟩ := hz p (interior_subset (hAB hp))
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hp'.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hp'.smooth.2
  have hβ := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hp'.smooth_direction
    hp'.smooth
  have hβ2 := isSmoothFunctionFamily_norm_sq hβ
  have hf1 : IsSmoothFunctionFamily fun t y => N * r * ‖betaField he u v z t y‖ ^ 2 :=
    hβ2.const_smul _
  have hf2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => N * D := contMDiff_const
  have hu1 := isSmoothFunctionFamily_gradientNorm_sq (he := he) hdir ha hβ
  have hu2 := isSmoothFunctionFamily_gradientNorm_sq (he := he) hdir ha hφ
  have hu3 : IsSmoothFunctionFamily fun t y =>
      2 / r * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 := hu2.const_smul _
  have h5 := key (fun t y => gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 +
      2 / r * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2)
    (fun t y => N * r * ‖betaField he u v z t y‖ ^ 2 - N * D)
    (fun t y => (hessianNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 +
      2 / r * hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) / 2)
    (hu1.add hu3) (hf1.sub hf2) (C₁ * r) (C₁ * r + 2 * C₂ * (D + 1) * r)
    ((N * C₃ + 2 * N * D) * r) 0 r (by positivity) (by positivity) (by positivity) le_rfl hr0
    (fun q hq => ⟨by positivity, by positivity, ?_⟩) (fun q hq => ?_) (fun q hq => ?_)
    (fun q hq => ?_) p hp
  · have h6 : (C₁ * r + 2 * C₂ * (D + 1) * r + (N * C₃ + 2 * N * D) * r) / r =
        C₁ + 2 * C₂ * (D + 1) + (N * C₃ + 2 * N * D) := by
      rw [div_eq_iff hr0.ne']
      ring
    rw [h6] at h5
    have h7 : 0 ≤ 2 / r * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 := by
      positivity
    have h8 : 0 ≤ N * r * ‖betaField he u v z p.1 p.2‖ ^ 2 := by positivity
    linarith
  · linarith [mul_le_mul_of_nonneg_left (hz q hq).2.1 hN]
  · have h6 := sum_pathDeriv_gradientNorm_sq_sq_le (he := he) hdir hn ha hφ q.1 q.2
    have h7 := sum_pathDeriv_gradientNorm_sq_sq_le (he := he) hdir hn ha hβ q.1 q.2
    have h8 := sum_add_sq_le (y := fun i => 2 / r * pathDeriv e i (fun t y => gradientNorm he u
      (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) q.1 q.2)
      (c := 2 / r * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2)
      (d := 2 / r * hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2)
      (sq_nonneg _) (sq_nonneg _) (by positivity) (by positivity) h7 (by
        simp only [mul_pow, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring))
    simp only [pathDeriv_add hu1 hu3, pathDeriv_const_mul _ hu2]
    exact h8.trans_eq (by ring)
  · obtain ⟨hq', hq1, hq2⟩ := hz q hq
    have h6 := h₁ l v r z q.1 q.2 hr hq' hq1 hq2
    have h7 := mul_le_mul_of_nonneg_left (h₂ l v r z q.1 q.2 hr hq') (by positivity : 0 ≤ 2 / r)
    rw [metricLaplacian_add he hu1 hu3, metricLaplacian_const_mul he hu2]
    set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2
    set H := hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2
    have h8 : 2 / r * (3 / 2 * H - C₂ * r * (G + 1)) = 3 * (H / r) - 2 * C₂ * (G + 1) := by
      field_simp
    have h9 : C₂ * (G + 1) ≤ C₂ * ((D + 1) * r) := mul_le_mul_of_nonneg_left (by linarith) hC₂
    have h10 : 0 ≤ C₁ * r * (2 / r * G) := by positivity
    have h11 : 2 / r * H = 2 * (H / r) := by ring
    rw [h8] at h7
    rw [h11]
    linarith
  · obtain ⟨hq', hq1, hq2⟩ := hz q hq
    have h6 := h₃ l v r z q.1 q.2 hr hq' hq1 hq2
    rw [metricLaplacian_sub he hf1 hf2, metricLaplacian_const, metricLaplacian_const_mul he hβ2]
    set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2 ^ 2
    set g := gradientNorm he u (fun t => (z t).1) (betaField he u v z) q.1 q.2 ^ 2
    have h7 : 2 / r * G ≤ 2 * D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h8 : C₁ * r + C₀ + 0 + r ≤ N * r := by
      have : C₀ ≤ C₀ * r := le_mul_of_one_le_right hC₀ hr
      simp only [N]
      linarith
    have h9 : (C₁ * r + C₀ + 0 + r) * (g + 2 / r * G) ≤ N * r * (g + 2 * D) :=
      mul_le_mul h8 (by linarith) (by positivity) (by positivity)
    have h10 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ N * r)
    linarith

/-- **The size of the derivatives** of a solution inside a compact set. -/
theorem exists_gradientNorm_inside (D : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2 ∧
        0 ≤ defect l z p.1 p.2 + D / r ∧
        r * ‖betaField he u v z p.1 p.2‖ ^ 2 ≤ D * (defect l z p.1 p.2 + D / r) ∧
        ‖imQ (antiSelfDual he u (fun t => (z t).1) p.1 p.2)‖ ≤ D * r) → ∀ p ∈ A,
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 ≤
          κ * r * (defect l z p.1 p.2 + κ / r) ∧
        gradientNorm he u (fun t => (z t).1) (betaField he u v z) p.1 p.2 ^ 2 ≤ κ := by
  by_cases hD : 1 ≤ D
  swap
  · exact ⟨1, le_rfl, fun l v r z _ h p hp =>
      absurd (h p (interior_subset (hAB hp))).1.length_bounds.1 hD⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨B', hB', hAB', hBB'⟩ := exists_compact_between hA isOpen_interior hAB
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_gradientNorm_sq_le_inside (he := he) hdir hn
    (show 1 ≤ 2 * D by linarith) hB hB' hBB'
  have hκ₀ : 0 ≤ κ₁ := by linarith
  set M := 2 * D + 2 * D ^ 2 + κ₁ * D + κ₁ ^ 2
  have hM : 2 * D ≤ M := by
    have : 0 ≤ 2 * D ^ 2 + κ₁ * D + κ₁ ^ 2 := by positivity
    linarith
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_gradientNorm_sq_betaField_le_inside (he := he) hdir hn
    (show 1 ≤ M by linarith) hB' hA hAB'
  refine ⟨1 + κ₁ + κ₂, by linarith, fun l v r z hr h p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hsize (q : ℝ × Y) (hq : q ∈ B) (E : ℝ) (hE : 2 * D ≤ E) :
      IsSizedAt he u E l v r z q.1 q.2 := by
    obtain ⟨h3, h4, h5, h6, h7⟩ := h q hq
    refine { h3.mono (by linarith), h4 with
      norm_sq_le := ?_
      norm_antiSelfDual_le := h7.trans (mul_le_mul_of_nonneg_right (by linarith) hr0.le) }
    rw [defect] at h5
    linarith [h3.length_bounds.2.2, div_le_self hD0 hr1]
  have hgrad (q : ℝ × Y) (hq : q ∈ B') := h₁ l v r z hr1 (fun x hx => ⟨hsize x hx _ le_rfl, by
    refine (h x hx).2.2.1.trans (add_le_add_right ?_ _)
    gcongr
    linarith⟩) q hq
  have hdefect (q : ℝ × Y) (hq : q ∈ B) : defect l z q.1 q.2 ≤ D := by
    rw [defect]
    linarith [(h q hq).1.length_bounds.2.2, sq_nonneg ‖(z q.1).2 q.2‖]
  refine ⟨(hgrad p (interior_subset (hAB' hp))).trans ?_, (h₂ l v r z hr1 (fun q hq => ?_) p
    hp).trans (by linarith)⟩
  · have h3 := (h p (interior_subset (hAB hp))).2.2.1
    have h4 : 0 ≤ defect l z p.1 p.2 + κ₁ / r := h3.trans (by gcongr; linarith)
    have h5 : defect l z p.1 p.2 + κ₁ / r ≤ defect l z p.1 p.2 + (1 + κ₁ + κ₂) / r := by
      gcongr
      linarith
    exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by gcongr; linarith) (h4.trans h5))
  · have hqB : q ∈ B := interior_subset (hBB' hq)
    refine ⟨hsize q hqB _ hM, (h q hqB).2.2.2.1.trans ?_, (hgrad q hq).trans ?_⟩
    · have h3 : D * (defect l z q.1 q.2 + D / r) ≤ D * (D + D) :=
        mul_le_mul_of_nonneg_left (add_le_add (hdefect q hqB) (div_le_self hD0 hr1)) hD0
      have h4 : 0 ≤ 2 * D + κ₁ * D + κ₁ ^ 2 := by positivity
      linarith
    · have h3 : κ₁ * r * (defect l z q.1 q.2 + κ₁ / r) ≤ κ₁ * r * (D + κ₁) :=
        mul_le_mul_of_nonneg_left (add_le_add (hdefect q hqB) (div_le_self hκ₀ hr1))
          (by positivity)
      have h4 : 0 ≤ (2 * D + 2 * D ^ 2) * r := by positivity
      linarith

end SeibergWitten.MovingPath

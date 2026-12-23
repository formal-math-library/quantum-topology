/-
The derivative of the spinor of a solution near the zeros of the field of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.GradientLaplacian
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The derivative of the spinor near the zeros of the field

Let `φ` be the spinor of a solution on a closed three-manifold with the perturbation `r v - b` for
large `r`, where the field `v` may have zeros.  The maximum principle shows that `|∇ φ|²` is at most
a multiple of `r |v|² + r ^ (1/3)`.  For a smooth family of structures the constants are the same
for all parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_gradientNorm_sq_le_add`,
  `SeibergWitten.LargeField.exists_gradientNorm_sq_le_add_family`: the bound of the derivative.
-/

open scoped Manifold ContDiff
open Set Quaternion FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the bound of the Laplacian of `|∇ φ|²` near the zeros of the field: `N`,
`G`, `H` are the lengths of the spinor and of its derivatives, `w` bounds the length of the field,
`S` is the scalar product of `∇ φ` and `∇ Δ φ` and `x` the Laplacian. -/
theorem le_of_bochner_zeros {K₁ K₄ L D B c r w N G H S x : ℝ} (hK₁ : 0 ≤ K₁) (hK₄ : 0 ≤ K₄)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 ≤ c) (hr : 1 ≤ r) (hrw : 1 ≤ r * w)
    (hNw : N ^ 2 ≤ c * w)
    (hx : 2 * H ^ 2 + 2 * S - K₁ * G * (N + G + H + L * (r * w) * G + D * r * (1 + N * G) * N) ≤ x)
    (hS : 4 * -(G * (r / 2 * (B * N + (3 * N ^ 2 + w) * G) + K₄ * (N + 4 * G + 16 * H))) ≤ S) :
    H ^ 2 - (K₁ * (2 + c + L + D * (1 + 2 * c)) + 4 * (B * (1 + c) + 3 * c + 1) +
      8 * K₄ * (5 + c) + (K₁ + 128 * K₄) ^ 2) * (r * (w * G ^ 2 + 1)) ≤ x := by
  have hr0 : 0 < r := by linarith
  have hw : 0 < w := (mul_pos_iff_of_pos_left hr0).1 (zero_lt_one.trans_le hrw)
  set E := r * (w * G ^ 2 + 1)
  have e1 : r * w * G ^ 2 ≤ E := by
    simp only [E]
    linarith
  have e2 : G ^ 2 ≤ E := (le_mul_of_one_le_left (sq_nonneg G) hrw).trans e1
  have e3 : r * (N * G) ^ 2 ≤ c * E := by
    have h1 : (N * G) ^ 2 ≤ c * w * G ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hNw (sq_nonneg G)
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h3 := mul_le_mul_of_nonneg_left e1 hc
    linarith
  have e0 : r ≤ E := by
    simp only [E]
    have : 0 ≤ r * (w * G ^ 2) := by positivity
    linarith
  have e4 : r * |N * G| ≤ (1 + c) * E := by
    have h1 : |N * G| ≤ 1 + (N * G) ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|N * G| - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    linarith
  have e5 : |N * G| ≤ (1 + c) * E := (le_mul_of_one_le_left (abs_nonneg _) hr).trans e4
  have e6 := (abs_le.1 (le_refl |N * G|)).2
  have e7 := e6.trans e5
  have e8 := (mul_le_mul_of_nonneg_left e6 hr0.le).trans e4
  have f1 : (K₁ + 128 * K₄) * (G * H) ≤ H ^ 2 + (K₁ + 128 * K₄) ^ 2 * E := by
    have h1 := mul_le_mul_of_nonneg_left e2 (sq_nonneg (K₁ + 128 * K₄))
    nlinarith [sq_nonneg (H - (K₁ + 128 * K₄) * G), sq_nonneg H, sq_nonneg ((K₁ + 128 * K₄) * G)]
  have f2 : K₁ * (N * G + G ^ 2 + L * (r * w * G ^ 2) + D * (r * (N * G) + r * (N * G) ^ 2)) ≤
      K₁ * (((1 + c) + 1 + L + D * ((1 + c) + c)) * E) := by
    refine mul_le_mul_of_nonneg_left ?_ hK₁
    have h1 := mul_le_mul_of_nonneg_left e1 hL
    have h2 := mul_le_mul_of_nonneg_left (add_le_add e8 e3) hD
    linarith
  have f3 : r * (B * (N * G) + (3 * N ^ 2 + w) * G ^ 2) ≤ (B * (1 + c) + 3 * c + 1) * E := by
    have h1 := mul_le_mul_of_nonneg_left e8 hB
    linarith
  have f4 : K₄ * (N * G + 4 * G ^ 2) ≤ K₄ * ((5 + c) * E) :=
    mul_le_mul_of_nonneg_left (by linarith) hK₄
  linarith

/-- The inequality behind the bound of `∇ φ` near the zeros of the field: `N`, `G` are the lengths
of the spinor and of its derivative, `w` is the length of the field, made smooth, and `x`, `h`, `W`,
`q` are the Laplacians of `G ^ 2`, `N ^ 2`, `w`, `w ^ 2`. -/
theorem one_le_of_gradient_bounds_zeros {C C₁ K c l k k' κ r w v N G x h W P q : ℝ} (hC : 0 ≤ C)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hc : 0 ≤ c) (hl : l = C₁ + 2) (hk : k = l * c * (2 + K))
    (hk' : k' = C₁ + l * c * C + 64 * l ^ 2 * C ^ 2 * c)
    (hκ : κ = k * (2 * C + 8 * C ^ 2 + 1) + k' + 1) (hr : 1 ≤ r) (hrw : 1 ≤ r * w)
    (hrw3 : 2 * C + 8 * C ^ 2 + 1 ≤ r * w ^ 3) (hNw : N ^ 2 ≤ c * w) (hvw : v ≤ w)
    (hx : -(C₁ * (r * (w * G ^ 2 + 1))) ≤ x) (hh : G ^ 2 + (r * (N ^ 2 - v) - K) * N ^ 2 ≤ h)
    (hW : |W| * w ≤ C) (hP : |P| ≤ 8 * C * (N * G)) (hq : q ≤ 2 * C + 8 * C ^ 2)
    (h0 : 0 < G ^ 2 + l * r * (w * N ^ 2) - κ * r * (w * w)) :
    1 ≤ x + l * r * (w * h + W * N ^ 2 + 2 * P) - κ * r * q := by
  have hr0 : 0 < r := by linarith
  have hw : 0 < w := (mul_pos_iff_of_pos_left hr0).1 (by linarith)
  have hl0 : 0 ≤ l := by linarith
  have hN2 := sq_nonneg N
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hk'0 : 0 ≤ k' := by rw [hk']; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have a1 : w * G ^ 2 - (1 + K) * c * (r * w ^ 3) ≤ w * h := by
    have h1 : -((1 + K) * (r * w)) * N ^ 2 ≤ (r * (N ^ 2 - v) - K) * N ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hN2
      have h2 : r * -w ≤ r * (N ^ 2 - v) := by gcongr; linarith
      have h3 := le_mul_of_one_le_right hK hrw
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hh.trans' (add_le_add_right h1 _)) hw.le
    have h3 := mul_le_mul_of_nonneg_left hNw (by positivity : 0 ≤ (1 + K) * (r * w) * w)
    linarith
  have a2 : -(c * C) ≤ W * N ^ 2 := by
    have h1 : |W * N ^ 2| ≤ c * C := by
      rw [abs_mul, abs_of_nonneg hN2]
      have h2 := mul_le_mul_of_nonneg_left hNw (abs_nonneg W)
      have h3 := mul_le_mul_of_nonneg_left hW hc
      linarith
    exact neg_le_of_abs_le h1
  have a3 : -(w * G ^ 2 + 64 * l ^ 2 * C ^ 2 * c) ≤ l * (2 * P) := by
    have h1 : 16 * l * C * (N * G) ≤ w * G ^ 2 + 64 * l ^ 2 * C ^ 2 * c := by
      refine le_of_mul_le_mul_left ?_ hw
      have h2 := mul_le_mul_of_nonneg_left hNw (by positivity : 0 ≤ 64 * l ^ 2 * C ^ 2)
      nlinarith [sq_nonneg (w * G - 8 * l * C * N)]
    have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hP) hl0
    linarith
  have a4 : r * (w * G ^ 2) - k * (r * (r * w ^ 3)) + l * c * (r * (r * w ^ 3)) - k' * r ≤
      x + l * r * (w * h + W * N ^ 2 + 2 * P) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (mul_nonneg hl0 hr0.le)
    have h2 := mul_le_mul_of_nonneg_left a3 hr0.le
    rw [hk, hk']
    subst hl
    linarith
  have a5 : (κ - l * c) * (r * (r * w ^ 3)) ≤ r * (w * G ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hNw (by positivity : 0 ≤ l * r * w)
    have h2 : (κ - l * c) * (r * w ^ 2) ≤ G ^ 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r * w)
    linarith
  have a6 : κ * r * q ≤ κ * r * (2 * C + 8 * C ^ 2) := by gcongr
  have a7 : (κ - k) * (r * (2 * C + 8 * C ^ 2 + 1)) ≤ (κ - k) * (r * (r * w ^ 3)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrw3 hr0.le) ?_
    rw [hκ]
    have : 0 ≤ k * (2 * C + 8 * C ^ 2) := by positivity
    linarith
  have a8 : κ - k * (2 * C + 8 * C ^ 2 + 1) - k' = 1 := by rw [hκ]; ring
  have a9 := congrArg (· * r) a8
  simp only [one_mul] at a9
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The derivative of the spinor of a constant path does not depend on the time. -/
theorem gradientNorm_const {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (x : MonopoleFloer.Field Y) (t : ℝ) (y : Y) :
    gradientNorm he u (fun _ => x.1) (fun _ => x.2) t y =
      gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y := by
  simp only [gradientNorm, Fintype.sum_option, covariantPath_none, deriv_const]
  rfl

variable [CompactSpace Y] [T2Space Y]

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)
include hE hdir hn hΩ hv hb

omit [T2Space Y] in
/-- The derivative of the Laplacian of the spinor of a solution. -/
theorem exists_norm_covariantPath_covariantLaplacian_le : ∃ K, 0 ≤ K ∧ ∀ p ∈ Ω, ∀ r, 0 ≤ r →
    ∀ z t y, IsPathAt (he p) (u p) (v p) (b p) r z t y → ∀ j,
      ‖covariantPath (he p) (u p) (fun t => (z t).1) j
      (covariantLaplacian (he p) (u p) (fun t => (z t).1) fun t => (z t).2) t y‖ ≤
        r / 2 * (K * ‖(z t).2 y‖ + (3 * ‖(z t).2 y‖ ^ 2 + √(v p y ⬝ᵥ v p y)) *
          gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y) +
        K * (‖(z t).2 y‖ + 4 * gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y +
          16 * hessianNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y) := by
  obtain ⟨K, hK, h⟩ := exists_norm_covariantPath_potential_le_add hE hdir hn hΩ hv
  have hR := isLowerOrderOn_laplacianRemainder (u := u) hE hdir hn hΩ hb
  obtain ⟨L, hL, h'⟩ := hR.bound 1
  refine ⟨K + L, by positivity, fun p hp r hr z t y hz j => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hV : IsSmoothFunctionFamily fun t y => ‖(z t).2 y‖ ^ 2 • (z t).2 y +
      imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y) :=
    ((isSmoothFunctionFamily_norm_sq hφ).smul hφ).add
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hv.contMDiff p))) hφ)
        (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir p))))
  rw [covariantPath_congr (g := fun t y => (r / 2) • (‖(z t).2 y‖ ^ 2 • (z t).2 y +
      imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y)) +
      laplacianRemainder (he p) (u p) (b p) (fun t => (z t).1) (fun t => (z t).2) t y)
    (hz.eventually.mono fun _ hz => covariantLaplacian_eq (hdir p) (hn p) hz),
    covariantPath_add j (hV.const_smul _) (hR.smooth p ha hφ), covariantPath_const_smul _ j hV]
  have hN := norm_nonneg ((z t).2 y)
  have hG := gradientNorm_nonneg (he := he p) (u := u p) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hH := hessianNorm_nonneg (he := he p) (u := u p) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((h p hp _ _ ha hφ j t y).trans ?_) (by positivity)
    rw [norm_imQ_eq]
    gcongr
    exact le_add_of_nonneg_right hL
  · refine (jetSize_covariantPath_le 0 j t y).trans ((h' p hp _ _ ha hφ t y).trans ?_)
    exact mul_le_mul (le_add_of_nonneg_left hK) (jetSize_two_le t y) (jetSize_nonneg _ _ _ _)
      (by positivity)

/-- The Laplacian of the derivative of the spinor near the zeros of the field.  Here `w` bounds the
length of the field and the square of the length of the spinor. -/
theorem exists_le_pathLaplacian_gradientNorm_sq_of_le {c : ℝ} (hc : 0 ≤ c) : ∃ C, 0 ≤ C ∧
    ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x, IsPath (he p) (u p) (v p) (b p) r (fun _ => x) → ∀ y w,
      √(v p y ⬝ᵥ v p y) ≤ w → 1 ≤ r * w → ‖x.2 y‖ ^ 2 ≤ c * w → ‖x.2 y‖ ^ 2 ≤ c → ∀ t,
        hessianNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y ^ 2 -
          C * (r * (w * gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y ^ 2 + 1)) ≤
            pathLaplacian (e p)
              (fun t y => gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y ^ 2) t y := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_pathLaplacian_gradientNorm_sq (u := u) hE hdir hn hΩ
  obtain ⟨K₂, hK₂, h₂⟩ := exists_curvature_bounds hE hdir hn hΩ hv hb
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_covariantPath_covariantLaplacian_le hE hdir hn hΩ hv hb
  obtain ⟨B, hB, hbB⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hb
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hv
  refine ⟨K₁ * (2 + c + (c + 1 + B) + K₂ * (1 + 2 * c + V + B) * (1 + 2 * c)) +
    4 * (K₃ * (1 + c) + 3 * c + 1) + 8 * K₃ * (5 + c) + (K₁ + 128 * K₃) ^ 2, by positivity,
    fun p hp r hr x hx y w hvw hrw hNw hNc t => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ha : IsSmoothFunctionFamily fun _ : ℝ => x.1 := hx.smooth.1
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  have hz := hx.isPathAt t y
  have hF := (isPath_const_iff.1 hx).2.1 y
  have hbk (k : Fin 3) : |b p y k| ≤ B := (norm_le_pi_norm (b p y) k).trans (hbB () p hp y)
  have hvk (k : Fin 3) : |v p y k| ≤ w := by
    refine le_trans (Real.abs_le_sqrt ?_) hvw
    rw [sq]
    exact Finset.single_le_sum (f := fun k => v p y k * v p y k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have hvV' (k : Fin 3) : |v p y k| ≤ V := (norm_le_pi_norm (v p y) k).trans (hvV () p hp y)
  have hξ (k : Fin 3) := abs_spinorVector_le (hn p y) (x.2 y) k
  have hF0 (k : Fin 3) : |MonopoleFloer.starCurvature (he p) (u p) x.1 y k| ≤
      r * (‖x.2 y‖ ^ 2 + |v p y k|) + B := by
    rw [hF k]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hbk k))
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hξ k) le_rfl)) hr0.le
  have hF1 (k : Fin 3) :
      |MonopoleFloer.starCurvature (he p) (u p) x.1 y k| ≤ (c + 1 + B) * (r * w) := by
    have h5 := mul_le_mul_of_nonneg_left (add_le_add hNw (hvk k)) hr0.le
    have h6 := le_mul_of_one_le_right hB hrw
    linarith [hF0 k]
  have hF2 (k : Fin 3) : |MonopoleFloer.starCurvature (he p) (u p) x.1 y k| ≤ (c + V + B) * r := by
    have h5 := mul_le_mul_of_nonneg_left (add_le_add hNc (hvV' k)) hr0.le
    have h6 := le_mul_of_one_le_right hB hr
    linarith [hF0 k]
  have hL (i j : Option (Fin 3)) :
      |pathCurvature (he p) (u p) (fun _ => x.1) i j t y| ≤ (c + 1 + B) * (r * w) := by
    have h0 : 0 ≤ (c + 1 + B) * (r * w) := by positivity
    rcases i with _ | i <;> rcases j with _ | j
    · simpa [pathCurvature] using h0
    · simpa [pathCurvature] using h0
    · simpa [pathCurvature] using h0
    · rcases eq_or_exists_eq_add i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · rw [pathCurvature_self, abs_zero]
        exact h0
      · exact hF1 k
      · rw [pathCurvature_swap, abs_neg]
        exact hF1 k
  have hN := norm_nonneg (x.2 y)
  have hG := gradientNorm_nonneg (he := he p) (u := u p) (a := fun _ => x.1) (f := fun _ => x.2) t y
  have hD (j : Option (Fin 3)) :
      |∑ i, pathDeriv (e p) i (pathCurvature (he p) (u p) (fun _ => x.1) i j) t y| ≤
        K₂ * (1 + 2 * c + V + B) * r * (1 + ‖x.2 y‖ *
          gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y) := by
    refine ((h₂ p hp r hr _ t y hz _ hF2).2 j).trans ?_
    rw [mul_assoc K₂, mul_assoc K₂]
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    have h5 := mul_le_mul_of_nonneg_left hNc hr0.le
    have h6 : 0 ≤ (2 * c + V + B) * r * (‖x.2 y‖ *
      gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y) := by positivity
    linarith
  have h7 := h₁ p hp _ _ ha hφ t y _ _ hL hD
  have h8 (j : Option (Fin 3)) : ‖covariantPath (he p) (u p) (fun _ => x.1) j
      (covariantLaplacian (he p) (u p) (fun _ => x.1) fun _ => x.2) t y‖ ≤
        r / 2 * (K₃ * ‖x.2 y‖ + (3 * ‖x.2 y‖ ^ 2 + w) *
          gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y) +
        K₃ * (‖x.2 y‖ + 4 * gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y +
          16 * hessianNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y) :=
    (h₃ p hp r hr0.le _ t y hz j).trans (by gcongr)
  have h9 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (abs_le.1 ((abs_real_inner_le_norm
    (covariantPath (he p) (u p) (fun _ => x.1) j (fun _ => x.2) t y) _).trans
      (mul_le_mul (norm_covariantPath_le j t y) (h8 j) (norm_nonneg _) hG))).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul] at h9
  push_cast at h9
  exact le_of_bochner_zeros hK₁ hK₃ (by positivity) (by positivity) hK₃ hc hr hrw hNw h7 h9

/-- **The derivative of the spinor near the zeros of the field**, with one constant for a smooth
family. -/
theorem exists_gradientNorm_sq_le_add_family : ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x,
    IsPath (he p) (u p) (v p) (b p) r (fun _ => x) → ∀ y,
      gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ≤
        κ * (r * (v p y ⬝ᵥ v p y) + r ^ (1 / 3 : ℝ)) := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le_sqrt_family hE hdir hn hΩ hv hb
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ =>
    (show IsSmoothFunctionFamily fun p y => imQ (v p y) from imQCLM.contMDiff.comp hv)
  obtain ⟨K, hK, h₂⟩ := exists_gradientNorm_sq_add_le (v := v) hE hdir hn hΩ hb
  obtain ⟨C, hC, hW⟩ := exists_pathLaplacian_sqrt_le hE hΩ hv he
  set c := 1 + κ₁ + V
  obtain ⟨C₁, hC₁, h₃⟩ := exists_le_pathLaplacian_gradientNorm_sq_of_le hE hdir hn hΩ hv hb
    (by positivity : 0 ≤ c)
  set l := C₁ + 2 with hl
  set k := l * c * (2 + K) with hk
  set k' := C₁ + l * c * C + 64 * l ^ 2 * C ^ 2 * c with hk'
  set A := 2 * C + 8 * C ^ 2 + 1 with hA
  set κ := k * A + k' + 1 with hκ
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2 * C + 8 * C ^ 2 := by positivity
    linarith
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ * A ^ 2, by positivity, fun p hp r hr x hx y => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set σ := r ^ (-(1 / 3) : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hr0 _
  have hrσ : r * σ ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hr0.ne'
  have hrσ2 : r * σ ^ 2 = r ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, mul_comm, ← Real.rpow_add_one hr0.ne']
    norm_num
  have hσ1 : σ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  set s := A * σ
  have hs : 0 < s := by positivity
  set w : Y → ℝ := fun y => √(v p y ⬝ᵥ v p y + s ^ 2) with hw
  have hvv (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsw (y : Y) : s ≤ w y := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (hvv y))
  have hvw (y : Y) : √(v p y ⬝ᵥ v p y) ≤ w y := Real.sqrt_le_sqrt (by nlinarith)
  have hww (y : Y) : w y * w y = v p y ⬝ᵥ v p y + s ^ 2 :=
    Real.mul_self_sqrt (add_nonneg (hvv y) (sq_nonneg s))
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  have ha : IsSmoothFunctionFamily fun _ : ℝ => x.1 := hx.smooth.1
  have f1 := isSmoothFunctionFamily_gradientNorm_sq (he := he p) (hdir p) ha hφ
  have f2 := isSmoothFunctionFamily_norm_sq hφ
  have f3 : IsSmoothFunctionFamily fun _ : ℝ => w :=
    isSmoothFunctionFamily_const (contMDiff_sqrt (hv.contMDiff p) hs)
  have f4 : IsSmoothFunctionFamily fun (_ : ℝ) y => w y * ‖x.2 y‖ ^ 2 := ContMDiff.mul f3 f2
  have f5 : IsSmoothFunctionFamily fun (_ : ℝ) y => w y * w y := ContMDiff.mul f3 f3
  have f6 : IsSmoothFunctionFamily fun (_ : ℝ) y => l * r * (w y * ‖x.2 y‖ ^ 2) :=
    f4.const_smul (l * r)
  have f7 : IsSmoothFunctionFamily fun (_ : ℝ) y => κ * r * (w y * w y) := f5.const_smul (κ * r)
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (((f1.add f6).sub f7).contMDiff 0).continuous
  obtain ⟨B', -, hB'⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (hφ.contMDiff 0).continuous
  have key := nonpos_of_le_pathLaplacian (he p) ((f1.add f6).sub f7) (B := B) (fun t y => ?_)
    one_pos (fun t y h0 => ?_) 0 y
  · have h4 : 0 ≤ l * r * (w y * ‖x.2 y‖ ^ 2) := by positivity
    have h5 : κ * r * (w y * w y) = κ * (r * (v p y ⬝ᵥ v p y) + A ^ 2 * r ^ (1 / 3 : ℝ)) := by
      rw [hww, ← hrσ2]
      ring
    have h6 : r * (v p y ⬝ᵥ v p y) ≤ A ^ 2 * (r * (v p y ⬝ᵥ v p y)) :=
      le_mul_of_one_le_left (mul_nonneg hr0.le (hvv y)) (one_le_pow₀ hA1)
    have h7 := mul_le_mul_of_nonneg_left h6 hκ0.le
    linarith
  · simp only [gradientNorm_const x t y]
    exact (le_abs_self _).trans (hB () y)
  · rw [pathLaplacian_sub (he p) (f1.add f6) f7, pathLaplacian_add (he p) f1 f6,
      pathLaplacian_const_mul (he p) f4, pathLaplacian_const_mul (he p) f5,
      pathLaplacian_mul (he p) f3 f2]
    have hrσ1 : 1 ≤ r * σ := by
      have : r * σ * σ ^ 2 ≤ r * σ * 1 := by gcongr; exact pow_le_one₀ hσ.le hσ1
      linarith
    have hσs : σ ≤ s := le_mul_of_one_le_left hσ.le hA1
    have hrw : 1 ≤ r * w y := hrσ1.trans (by gcongr; exact hσs.trans (hsw y))
    have hrw3 : A ≤ r * w y ^ 3 := by
      calc A ≤ A ^ 3 := le_self_pow₀ hA1 (by norm_num)
        _ = r * s ^ 3 := by linear_combination -A ^ 3 * hrσ
        _ ≤ r * w y ^ 3 := by gcongr; exact hsw y
    have h4 := h₁ p hp r hr _ B' hx (fun _ => hB' ()) t y
    have h5 : √(v p y ⬝ᵥ v p y) ≤ V := norm_imQ_eq (v p y) ▸ hvV () p hp y
    have hw0 : 0 ≤ w y := hs.le.trans (hsw y)
    have hNw : ‖x.2 y‖ ^ 2 ≤ c * w y := by
      have h6 : κ₁ * σ ≤ κ₁ * w y := by gcongr; exact hσs.trans (hsw y)
      have h7 : 0 ≤ V * w y := by positivity
      linarith [hvw y]
    have hNc : ‖x.2 y‖ ^ 2 ≤ c := by
      have h6 : κ₁ * σ ≤ κ₁ * 1 := by gcongr
      linarith
    obtain ⟨h6, h7, -⟩ := hW p hp s hs w rfl t y
    have h8 (i : Option (Fin 3)) :=
      abs_pathDeriv_norm_sq_le (a := fun _ => x.1) (hdir p) (hn p) hφ i t y
    have h9 : |∑ i, pathDeriv (e p) i (fun _ => w) t y *
        pathDeriv (e p) i (fun _ y => ‖x.2 y‖ ^ 2) t y| ≤
          8 * C * (‖x.2 y‖ * gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        (abs_mul _ _).trans_le (mul_le_mul (h6 i) (h8 i) (abs_nonneg _) hC)).trans_eq ?_)
      simp
      ring
    have h10 : pathLaplacian (e p) (fun _ y => w y * w y) t y ≤ 2 * C + 8 * C ^ 2 := by
      have h11 : ∑ i, pathDeriv (e p) i (fun _ => w) t y * pathDeriv (e p) i (fun _ => w) t y ≤
          4 * C ^ 2 := by
        refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
          (b := ∑ _ : Option (Fin 3), C ^ 2) (by simp)
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h6 i) 2
      have h12 := mul_le_mul_of_nonneg_right
        (le_abs_self (pathLaplacian (e p) (fun _ => w) t y)) hw0
      rw [pathLaplacian_mul (he p) f3 f3]
      linarith
    have h11 := (neg_le_sub_iff_le_add.2 (le_add_of_nonneg_left (sq_nonneg _))).trans
      (h₃ p hp r hr x hx y _ (hvw y) hrw hNw hNc t)
    exact one_le_of_gradient_bounds_zeros hC hC₁ hK (by positivity) hl hk hk' hκ hr hrw hrw3 hNw
      (hvw y) h11 (h₂ p hp r _ hr0.le hx t y) h7 h9 h10 h0

end Family

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- **The derivative of the spinor near the zeros of the field.** -/
theorem exists_gradientNorm_sq_le_add (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ κ, 0 < κ ∧ ∀ r, 1 ≤ r → ∀ x, IsPath he u v b r (fun _ => x) → ∀ y,
      gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ≤
        κ * (r * (v y ⬝ᵥ v y) + r ^ (1 / 3 : ℝ)) := by
  obtain ⟨κ, hκ, h⟩ := exists_gradientNorm_sq_le_add_family (Λ := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField

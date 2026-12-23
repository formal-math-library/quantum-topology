/-
The Laplacian of the derivative of the spinor of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Bochner
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBounds

/-!
# The Laplacian of the derivative of the spinor

Let `(a, φ)` be a solution with the perturbation `r v - b` whose curvature is bounded by a multiple
of `r`.  The formula of Bochner bounds the Laplacian of `|∇ φ|²` from below by `|∇ ∇ φ|²` and
`- r (|∇ φ|² + 1)`, and that of `|∇ β|²` by similar terms.  The constants are the same for all
structures of a smooth family with parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_le_pathLaplacian_gradient_spinor`,
  `SeibergWitten.LargeField.exists_le_pathLaplacian_gradient_betaPath`: the bounds.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the bound of the Laplacian of `|∇ φ|²`: `N`, `G`, `H` are the lengths of
the spinor and of its derivatives, `S` is the scalar product of `∇ φ` and `∇ Δ φ` and `x` the
Laplacian. -/
theorem le_of_bochner {K₁ K₂ K₃ K₄ L r N G H S x : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hK₄ : 0 ≤ K₄) (hL : 0 ≤ L) (hr : 1 ≤ r) (hN : 0 ≤ N) (hG : 0 ≤ G)
    (hN2 : N ^ 2 ≤ 2)
    (hx : 2 * H ^ 2 + 2 * S - K₁ * G * (N + G + H + (K₂ * r * (1 + N ^ 2) + L * r) * G +
      K₂ * (r * (1 + N ^ 2 + N * G) + L * r) * N) ≤ x)
    (hS : 4 * -(G * (r / 2 * (K₃ * (1 + N ^ 2) * (N + G)) + K₄ * (N + 4 * G + 16 * H))) ≤ S) :
    H ^ 2 - (30 * K₃ + 320 * K₄ + 5 / 2 * K₁ + K₁ * (3 * K₂ + L) + 2 * K₁ * K₂ * (5 + L) +
      (128 * K₄ + K₁) ^ 2) * r * (G ^ 2 + 1) ≤ x := by
  have hr0 : 0 ≤ r := by linarith
  have hN1 : N ≤ 3 / 2 := by nlinarith
  have hG1 : G ≤ G ^ 2 + 1 := by nlinarith
  set E := r * (G ^ 2 + 1)
  have e1 : r * G ≤ E := mul_le_mul_of_nonneg_left hG1 hr0
  have e2 : r * G ^ 2 ≤ E := mul_le_mul_of_nonneg_left (by linarith) hr0
  have e3 : G ≤ E := (le_mul_of_one_le_left hG hr).trans e1
  have e4 : G ^ 2 ≤ E := (le_mul_of_one_le_left (sq_nonneg G) hr).trans e2
  have e0 : 0 ≤ E := hG.trans e3
  have f1 : r * K₃ * ((1 + N ^ 2) * (N + G) * G) ≤ K₃ * (15 / 2 * E) := by
    have h1 : (1 + N ^ 2) * (N + G) * G ≤ 3 * (3 / 2 + G) * G := by gcongr; linarith
    have h2 : r * (3 * (3 / 2 + G) * G) ≤ 15 / 2 * E := by linarith
    calc _ = K₃ * (r * ((1 + N ^ 2) * (N + G) * G)) := by ring
      _ ≤ K₃ * (r * (3 * (3 / 2 + G) * G)) := by gcongr
      _ ≤ _ := by gcongr
  have f2 : K₄ * (G * (N + 4 * G)) ≤ K₄ * (11 / 2 * E) := by
    have h1 : G * (N + 4 * G) ≤ G * (3 / 2 + 4 * G) := by gcongr
    exact mul_le_mul_of_nonneg_left (by linarith) hK₄
  have f3 : K₁ * (G * (N + G)) ≤ K₁ * (5 / 2 * E) := by
    have h1 : G * (N + G) ≤ G * (3 / 2 + G) := by gcongr
    exact mul_le_mul_of_nonneg_left (by linarith) hK₁
  have f4 : K₁ * ((K₂ * (1 + N ^ 2) + L) * (r * G ^ 2)) ≤ K₁ * ((3 * K₂ + L) * E) := by
    have h1 : K₂ * (1 + N ^ 2) + L ≤ 3 * K₂ + L := by linarith [mul_le_mul_of_nonneg_left hN2 hK₂]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 e2 (by positivity) (by positivity)) hK₁
  have f5 : K₁ * (K₂ * (r * G * (1 + N ^ 2 + N * G + L) * N)) ≤ K₁ * (K₂ * (2 * (5 + L) * E)) := by
    have h1 : r * G * (1 + N ^ 2 + N * G + L) * N ≤ r * G * (3 + 3 / 2 * G + L) * (3 / 2) := by
      gcongr
      linarith
    have h2 : L * (r * G) ≤ L * E := by gcongr
    have h3 : 0 ≤ L * E := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK₂) hK₁
  have f6 : (128 * K₄ + K₁) * (G * H) ≤ H ^ 2 + (128 * K₄ + K₁) ^ 2 * E := by
    have h1 : (128 * K₄ + K₁) ^ 2 * G ^ 2 ≤ (128 * K₄ + K₁) ^ 2 * E := by gcongr
    have h2 : 0 ≤ (128 * K₄ + K₁) ^ 2 * G ^ 2 := by positivity
    linarith [sq_nonneg (H - (128 * K₄ + K₁) * G / 2)]
  have f7 : 0 ≤ K₄ * E := by positivity
  rw [mul_assoc _ r]
  linarith

/-- The inequality behind the bound of the Laplacian of `|∇ β|²`: `N`, `G`, `H` are the lengths of
the spinor and of its derivatives, `s`, `B`, `D` those of `β`, `S` is the scalar product of `∇ β`
and `∇ Δ β` and `x` the Laplacian. -/
theorem le_of_bochner_beta {K₁ K₂ K₄ L r N G H s B D S x : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₄ : 0 ≤ K₄) (hL : 0 ≤ L) (hr : 1 ≤ r) (hN : 0 ≤ N) (hG : 0 ≤ G) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hN2 : N ^ 2 ≤ 2) (hsN : s ≤ N)
    (hx : 2 * D ^ 2 + 2 * S - K₁ * B * (s + B + D + (K₂ * r * (1 + N ^ 2) + L * r) * B +
      K₂ * (r * (1 + N ^ 2 + N * G) + L * r) * s) ≤ x)
    (hS : 4 * -(B * (r / 2 * (2 * (N * G) * s + (N ^ 2 + 1) * B) + K₄ * (N + 4 * G + 16 * H))) ≤
      S) :
    -((H ^ 2 + G ^ 2) / r) - (18 + 6 * K₄ + 4352 * K₄ ^ 2 + 2 * K₁ + K₁ ^ 2 + K₁ * (3 * K₂ + L) +
      K₁ * K₂ * (4 + L)) * r * (B ^ 2 + 1 + (G * s) ^ 2) ≤ x := by
  have hr0 : 0 < r := by linarith
  have hN1 : N ≤ 3 / 2 := by nlinarith
  set E := r * (B ^ 2 + 1 + (G * s) ^ 2)
  have hGs := sq_nonneg (G * s)
  have e0 : 0 ≤ E := by positivity
  have e1 : r * (B ^ 2 + 1) ≤ E := mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have e2 : r * (B ^ 2 + (G * s) ^ 2) ≤ E := mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have e3 : r * B ^ 2 ≤ E := mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have e4 : B ^ 2 ≤ r * B ^ 2 := le_mul_of_one_le_left (sq_nonneg B) hr
  have e5 : 2 * B ≤ B ^ 2 + 1 := by linarith [sq_nonneg (B - 1)]
  have e6 : B ^ 2 + 1 ≤ r * (B ^ 2 + 1) := le_mul_of_one_le_left (by positivity) hr
  have f1 : r * (N * (B * (G * s))) ≤ 3 / 4 * E := by
    have h1 : N * (B * (G * s)) ≤ 3 / 2 * (B * (G * s)) := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h3 : r * (2 * (B * (G * s))) ≤ r * (B ^ 2 + (G * s) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (B - G * s)]) hr0.le
    linarith
  have f2 : r * ((N ^ 2 + 1) * B ^ 2) ≤ 3 * E := by
    have h1 : (N ^ 2 + 1) * B ^ 2 ≤ 3 * B ^ 2 := by gcongr; linarith
    linarith [mul_le_mul_of_nonneg_left h1 hr0.le]
  have f3 : K₄ * (B * N) ≤ 3 / 4 * (K₄ * E) := by
    have h1 : B * N ≤ B * (3 / 2) := by gcongr
    have h2 : B * N ≤ 3 / 4 * E := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 hK₄]
  have f4 (X c : ℝ) : 2 * (c * (B * X)) ≤ X ^ 2 / r + c ^ 2 * E := by
    have h1 : c ^ 2 * (r * B ^ 2) ≤ c ^ 2 * E := by gcongr
    have h2 : 0 ≤ (X - c * r * B) ^ 2 / r := by positivity
    have h3 : (X - c * r * B) ^ 2 / r = X ^ 2 / r - 2 * (c * (B * X)) + c ^ 2 * (r * B ^ 2) := by
      field_simp
      ring
    linarith
  have f5 : K₁ * (B * s) ≤ K₁ * E := by
    have h1 : B * s ≤ B * (3 / 2) := by gcongr; linarith
    exact mul_le_mul_of_nonneg_left (by linarith) hK₁
  have f6 : K₁ * B ^ 2 ≤ K₁ * E := mul_le_mul_of_nonneg_left (e4.trans e3) hK₁
  have f7 : K₁ * (B * D) ≤ 2 * D ^ 2 + K₁ ^ 2 * E := by
    have h1 : K₁ ^ 2 * B ^ 2 ≤ K₁ ^ 2 * E := by gcongr; exact e4.trans e3
    have h2 : 0 ≤ K₁ ^ 2 * B ^ 2 := by positivity
    linarith [sq_nonneg (D - K₁ * B / 4), sq_nonneg D]
  have f8 : K₁ * ((K₂ * (1 + N ^ 2) + L) * (r * B ^ 2)) ≤ K₁ * ((3 * K₂ + L) * E) := by
    have h1 : K₂ * (1 + N ^ 2) + L ≤ 3 * K₂ + L := by linarith [mul_le_mul_of_nonneg_left hN2 hK₂]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 e3 (by positivity) (by positivity)) hK₁
  have f9 : K₁ * (K₂ * (r * (B * ((1 + N ^ 2 + N * G + L) * s)))) ≤ K₁ * (K₂ * ((4 + L) * E)) := by
    have h1 : B * ((1 + N ^ 2 + L) * s) ≤ B * ((3 + L) * (3 / 2)) := by gcongr <;> linarith
    have h2 : r * (B * ((1 + N ^ 2 + L) * s)) ≤ (3 + L) * E := by
      have h3 : r * (B * ((3 + L) * (3 / 2))) = (3 + L) * (r * (B * (3 / 2))) := by ring
      have h4 : r * (B * (3 / 2)) ≤ r * (B ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      have h5 := mul_le_mul_of_nonneg_left (h4.trans e1) (show 0 ≤ 3 + L by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 hr0.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK₂) hK₁
  have f10 := f4 G (16 * K₄)
  have f11 := f4 H (64 * K₄)
  rw [mul_assoc _ r, add_div]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivative of the square of the length of a path of spinors. -/
theorem abs_pathDeriv_norm_sq_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    |pathDeriv e i (fun t y => ‖f t y‖ ^ 2) t y| ≤
      2 * (‖f t y‖ * gradientNorm he u a f t y) := by
  have h1 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn i hf hf) t) y
  simp only [real_inner_self_eq_norm_sq] at h1
  rw [h1, real_inner_comm, ← two_mul, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_covariantPath_le i t y) (norm_nonneg _))) zero_le_two

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} [CompactSpace Y]
  (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hM hv in
/-- The derivative of the main part of the Laplacian of the spinor. -/
theorem exists_norm_covariantPath_potential_le_add : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f,
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily f → ∀ i t y,
      ‖covariantPath (he w) (u w) a i (fun t y => ‖f t y‖ ^ 2 • f t y +
        imQ (v w y) * f t y * imQ (direction (he w) (u w) y)) t y‖ ≤
          K * ‖f t y‖ + (3 * ‖f t y‖ ^ 2 + ‖imQ (v w y)‖) *
            gradientNorm (he w) (u w) a f t y := by
  have hV' : IsSmoothFunctionFamily fun w y => imQ (v w y) := hv.clm_comp imQCLM
  obtain ⟨B, hB, hVB⟩ := exists_norm_le_of_isCompact hM (hE.unitDeriv he hV')
  refine ⟨B, hB, fun w hw a f ha hf i t y => ?_⟩
  have hV := hV'.contMDiff w
  have hf2 := isSmoothFunctionFamily_norm_sq hf
  have hvf : IsSmoothFunctionFamily fun t y => imQ (v w y) * f t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const hV) hf
  have hvfn : IsSmoothFunctionFamily
      fun t y => imQ (v w y) * f t y * imQ (direction (he w) (u w) y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hvf
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir w)))
  rw [covariantPath_add i (hf2.smul hf) hvfn, covariantPath_smul i hf2 hf,
    covariantPath_mul_direction (hdir w) (hn w) i hvf, covariantPath_mul_left i hV hf]
  have h1 := abs_pathDeriv_norm_sq_le (a := a) (hdir w) (hn w) hf i t y
  have h2 := norm_covariantPath_le (he := he w) (u := u w) (a := a) (f := f) i t y
  have hN := norm_nonneg (f t y)
  set N := ‖f t y‖
  set G := gradientNorm (he w) (u w) a f t y
  have h3 : ‖pathDeriv (e w) i (fun t y => ‖f t y‖ ^ 2) t y • f t y‖ ≤ 2 * (N * G) * N := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right h1 hN
  have h4 : ‖N ^ 2 • covariantPath (he w) (u w) a i f t y‖ ≤ N ^ 2 * G := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg N)]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg N)
  have h5 : ‖(unitDeriv (he w) i (fun y => imQ (v w y)) y * f t y +
      imQ (v w y) * covariantPath (he w) (u w) a i f t y) * imQ (direction (he w) (u w) y)‖ ≤
        B * N + ‖imQ (v w y)‖ * G := by
    rw [norm_mul, norm_imQ (hn w y), mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hVB i w hw y) hN
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h4))
    h5)).trans ?_
  linarith

include hE hdir hn hM hv in
/-- The derivative of the main part of the Laplacian of the spinor, for a bounded field. -/
theorem exists_norm_covariantPath_potential_le : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f,
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily f → ∀ i t y,
      ‖covariantPath (he w) (u w) a i (fun t y => ‖f t y‖ ^ 2 • f t y +
        imQ (v w y) * f t y * imQ (direction (he w) (u w) y)) t y‖ ≤
          K * (1 + ‖f t y‖ ^ 2) * (‖f t y‖ + gradientNorm (he w) (u w) a f t y) := by
  have hV' : IsSmoothFunctionFamily fun w y => imQ (v w y) := hv.clm_comp imQCLM
  obtain ⟨A, hA, hVA⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hV'
  obtain ⟨B, hB, h⟩ := exists_norm_covariantPath_potential_le_add hE hdir hn hM hv
  refine ⟨3 + A + B, by positivity, fun w hw a f ha hf i t y => (h w hw a f ha hf i t y).trans ?_⟩
  have hN := norm_nonneg (f t y)
  have hG := gradientNorm_nonneg (he := he w) (u := u w) (a := a) (f := f) t y
  set N := ‖f t y‖
  set G := gradientNorm (he w) (u w) a f t y
  have h1 : ‖imQ (v w y)‖ * G ≤ A * G := mul_le_mul_of_nonneg_right (hVA () w hw y) hG
  have h2 : 0 ≤ 3 * (N + G) + 3 * N ^ 2 * N + A * (N + N ^ 2 * (N + G)) +
    B * (G + N ^ 2 * (N + G)) := by positivity
  linarith

include hE hdir hn hM hv hb in
/-- **The Laplacian of the derivative of the spinor.**  Here `L r` bounds the curvature. -/
theorem exists_le_pathLaplacian_gradient_spinor [T2Space Y] {L : ℝ} (hL : 0 ≤ L) : ∃ C, 0 ≤ C ∧
    ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ z t y, IsPathAt (he w) (u w) (v w) (b w) r z t y → ‖(z t).2 y‖ ^ 2 ≤ 2 →
      (∀ k, |MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k| ≤ L * r) →
      hessianNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 -
        C * r * (gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 + 1) ≤
      pathLaplacian (e w) (fun t y =>
        gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) t y := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_pathLaplacian_gradientNorm_sq hE hdir hn hM
  obtain ⟨K₂, hK₂, h₂⟩ := exists_curvature_bounds hE hdir hn hM hv hb
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_covariantPath_potential_le hE hdir hn hM hv
  have hR := isLowerOrderOn_laplacianRemainder hE hdir hn hM hb
  obtain ⟨K₄, hK₄, h₄⟩ := hR.bound 1
  refine ⟨30 * K₃ + 320 * K₄ + 5 / 2 * K₁ + K₁ * (3 * K₂ + L) + 2 * K₁ * K₂ * (5 + L) +
    (128 * K₄ + K₁) ^ 2, by positivity, fun w hw r hr z t y hz hN hF => ?_⟩
  have hvw := hv.contMDiff w
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  obtain ⟨h5, h6⟩ := h₂ w hw r hr z t y hz (L * r) hF
  have h7 := h₁ w hw _ _ ha hφ t y _ _ h5 h6
  have hN0 := norm_nonneg ((z t).2 y)
  have hG := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have h8 (j : Option (Fin 3)) : ‖covariantPath (he w) (u w) (fun t => (z t).1) j
      (covariantLaplacian (he w) (u w) (fun t => (z t).1) fun t => (z t).2) t y‖ ≤
        r / 2 * (K₃ * (1 + ‖(z t).2 y‖ ^ 2) * (‖(z t).2 y‖ +
          gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y)) +
        K₄ * (‖(z t).2 y‖ +
          4 * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y +
          16 * hessianNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y) := by
    have hV : IsSmoothFunctionFamily fun t y => ‖(z t).2 y‖ ^ 2 • (z t).2 y +
        imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y) :=
      ((isSmoothFunctionFamily_norm_sq hφ).smul hφ).add
        (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
            (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hvw)) hφ)
          (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir w))))
    rw [covariantPath_congr (g := fun t y => (r / 2) • (‖(z t).2 y‖ ^ 2 • (z t).2 y +
        imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y)) +
        laplacianRemainder (he w) (u w) (b w) (fun t => (z t).1) (fun t => (z t).2) t y)
      (hz.eventually.mono fun p hp => covariantLaplacian_eq (hdir w) (hn w) hp),
      covariantPath_add j (hV.const_smul _) (hR.smooth w ha hφ),
      covariantPath_const_smul _ j hV]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (h₃ w hw _ _ ha hφ j t y) (by positivity)
    · exact (jetSize_covariantPath_le 0 j t y).trans ((h₄ w hw _ _ ha hφ t y).trans
        (mul_le_mul_of_nonneg_left (jetSize_two_le t y) hK₄))
  have h9 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (abs_le.1 ((abs_real_inner_le_norm
    (covariantPath (he w) (u w) (fun t => (z t).1) j (fun t => (z t).2) t y) _).trans
      (mul_le_mul (norm_covariantPath_le j t y) (h8 j) (norm_nonneg _) hG))).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul] at h9
  push_cast at h9
  set N := ‖(z t).2 y‖
  set G := gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y
  set H := hessianNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y
  exact le_of_bochner hK₁ hK₂ hK₃ hK₄ hL hr hN0 hG hN h7 h9

include hE hdir hn hM hv hb in
/-- **The Laplacian of the derivative of `β`.**  Here `L r` bounds the curvature. -/
theorem exists_le_pathLaplacian_gradient_betaPath [T2Space Y] (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1)
    {L : ℝ} (hL : 0 ≤ L) : ∃ C, 0 ≤ C ∧
    ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ z t y, IsPathAt (he w) (u w) (v w) (b w) r z t y → ‖(z t).2 y‖ ^ 2 ≤ 2 →
      (∀ k, |MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k| ≤ L * r) →
      -((hessianNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
          gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) / r) -
        C * r * (gradientNorm (he w) (u w) (fun t => (z t).1)
            (betaPath (he w) (u w) (v w) z) t y ^ 2 + 1 +
          (gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y *
            ‖betaPath (he w) (u w) (v w) z t y‖) ^ 2) ≤
      pathLaplacian (e w) (fun t y => gradientNorm (he w) (u w) (fun t => (z t).1)
        (betaPath (he w) (u w) (v w) z) t y ^ 2) t y := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_pathLaplacian_gradientNorm_sq hE hdir hn hM
  obtain ⟨K₂, hK₂, h₂⟩ := exists_curvature_bounds hE hdir hn hM hv hb
  have hT := isLowerOrderOn_partRemainder hE hdir hn hM hv hb 1
  obtain ⟨K₄, hK₄, h₄⟩ := hT.bound 1
  refine ⟨18 + 6 * K₄ + 4352 * K₄ ^ 2 + 2 * K₁ + K₁ ^ 2 + K₁ * (3 * K₂ + L) +
    K₁ * K₂ * (4 + L), by positivity, fun w hw r hr z t y hz hN hF => ?_⟩
  have hvw := hv.contMDiff w
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hβ := isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) hvw hz.smooth
  have hφ2 := isSmoothFunctionFamily_norm_sq hφ
  obtain ⟨h5, h6⟩ := h₂ w hw r hr z t y hz (L * r) hF
  have h7 := h₁ w hw _ _ ha hβ t y _ _ h5 h6
  have hN0 := norm_nonneg ((z t).2 y)
  have hs0 := norm_nonneg (betaPath (he w) (u w) (v w) z t y)
  have hG := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hB := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := betaPath (he w) (u w) (v w) z) t y
  have h8 (j : Option (Fin 3)) : ‖covariantPath (he w) (u w) (fun t => (z t).1) j
      (covariantLaplacian (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z)) t y‖ ≤
        r / 2 * (2 * (‖(z t).2 y‖ *
            gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y) *
          ‖betaPath (he w) (u w) (v w) z t y‖ + (‖(z t).2 y‖ ^ 2 + 1) *
            gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y) +
        K₄ * (‖(z t).2 y‖ +
          4 * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y +
          16 * hessianNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y) := by
    have hq : IsSmoothFunctionFamily fun t y => ‖(z t).2 y‖ ^ 2 + 1 := hφ2.add contMDiff_const
    have h9 : ∀ᶠ p in 𝓝 (t, y), covariantLaplacian (he w) (u w) (fun t => (z t).1)
        (betaPath (he w) (u w) (v w) z) p.1 p.2 =
          (r / 2) • ((‖(z p.1).2 p.2‖ ^ 2 + 1) • betaPath (he w) (u w) (v w) z p.1 p.2) +
          partRemainder (he w) (u w) (v w) (b w) 1 (fun t => (z t).1) (fun t => (z t).2)
            p.1 p.2 := by
      have h10 : betaPath (he w) (u w) (v w) z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
          (1 / 2 : ℝ) • (imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y)) := by
        funext t y
        rw [betaPath, betaPart, smul_add]
      refine hz.eventually.mono fun p hp => ?_
      rw [h10, covariantLaplacian_part_eq (hdir w) (hn w) hvw (hv1 w) (one_pow 2) hp, smul_smul]
    have h11 : pathDeriv (e w) j (fun t y => ‖(z t).2 y‖ ^ 2 + 1) t y =
        pathDeriv (e w) j (fun t y => ‖(z t).2 y‖ ^ 2) t y := by
      rw [pathDeriv_add hφ2 (isSmoothFunctionFamily_const contMDiff_const), pathDeriv_const]
      simp
    rw [covariantPath_congr (g := fun t y =>
        (r / 2) • ((‖(z t).2 y‖ ^ 2 + 1) • betaPath (he w) (u w) (v w) z t y) +
        partRemainder (he w) (u w) (v w) (b w) 1 (fun t => (z t).1) (fun t => (z t).2) t y) h9,
      covariantPath_add j ((hq.smul hβ).const_smul _) (hT.smooth w ha hφ),
      covariantPath_const_smul _ j (hq.smul hβ), covariantPath_smul j hq hβ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [norm_smul, h11]
        exact mul_le_mul_of_nonneg_right (abs_pathDeriv_norm_sq_le (hdir w) (hn w) hφ j t y) hs0
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_covariantPath_le j t y) (by positivity)
    · exact (jetSize_covariantPath_le 0 j t y).trans ((h₄ w hw _ _ ha hφ t y).trans
        (mul_le_mul_of_nonneg_left (jetSize_two_le t y) hK₄))
  have h9 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (abs_le.1 ((abs_real_inner_le_norm
    (covariantPath (he w) (u w) (fun t => (z t).1) j (betaPath (he w) (u w) (v w) z) t y) _).trans
      (mul_le_mul (norm_covariantPath_le j t y) (h8 j) (norm_nonneg _) hB))).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul] at h9
  push_cast at h9
  have hsN : ‖betaPath (he w) (u w) (v w) z t y‖ ≤ ‖(z t).2 y‖ := abs_le_of_sq_le_sq' (by
    linarith [norm_sq_spinor_eq (z := z) (hn w) (hv1 w) t y,
      sq_nonneg ‖alphaPath (he w) (u w) (v w) z t y‖]) hN0 |>.2
  exact le_of_bochner_beta hK₁ hK₂ hK₄ hL hr hN0 hG hs0 hB hN hsN h7 h9

end Family

end SeibergWitten.LargeField

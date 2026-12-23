/-
A smooth function close to the length of a field which has zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.MaximumPrinciple

/-!
# The length of a field near its zeros

The length `|v|` of a field on a closed three-manifold is not smooth at the zeros of `v`.  We take
the smooth function `√(|v|² + s²)` instead and bound its derivatives uniformly in `s` and in the
parameters of a smooth family.

## Main results

* `SeibergWitten.LargeField.exists_pathLaplacian_sqrt_le`: these bounds.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Manifold FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The Laplacian of a function that does not depend on the time. -/
theorem pathLaplacian_const (f : Y → ℝ) (t : ℝ) (y : Y) :
    pathLaplacian e (fun _ => f) t y = ∑ i, frameDeriv e i (frameDeriv e i f) y := by
  have h : pathDeriv e none (fun _ => f) = fun _ _ => 0 :=
    funext fun t => funext fun y => deriv_const t (f y)
  have h' : pathDeriv e none (fun (_ : ℝ) (_ : Y) => (0 : ℝ)) t y = 0 := deriv_const t _
  rw [pathLaplacian, Fintype.sum_option, h, h', zero_add]
  rfl

include he in
/-- The Laplacian of a product. -/
theorem pathLaplacian_mul {g h : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g)
    (hh : IsSmoothFunctionFamily h) (t : ℝ) (y : Y) :
    pathLaplacian e (fun t y => g t y * h t y) t y = g t y * pathLaplacian e h t y +
      pathLaplacian e g t y * h t y + 2 * ∑ i, pathDeriv e i g t y * pathDeriv e i h t y := by
  have h1 (i : Option (Fin 3)) : pathDeriv e i (fun t y => g t y * h t y) =
      fun t y => g t y * pathDeriv e i h t y + pathDeriv e i g t y * h t y := pathDeriv_smul hg hh i
  have hp {f k : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f) (hk : IsSmoothFunctionFamily k) :
      IsSmoothFunctionFamily fun t y => f t y * k t y := ContMDiff.mul hf hk
  simp only [pathLaplacian, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : pathDeriv e i (fun t y => g t y * pathDeriv e i h t y) t y =
      g t y * pathDeriv e i (pathDeriv e i h) t y + pathDeriv e i g t y * pathDeriv e i h t y :=
    congrFun (congrFun (pathDeriv_smul hg (hh.pathDeriv he i) i) t) y
  have h3 : pathDeriv e i (fun t y => pathDeriv e i g t y * h t y) t y =
      pathDeriv e i g t y * pathDeriv e i h t y + pathDeriv e i (pathDeriv e i g) t y * h t y :=
    congrFun (congrFun (pathDeriv_smul (hg.pathDeriv he i) hh i) t) y
  rw [h1]
  refine (congrFun (congrFun (pathDeriv_add (hp hg (hh.pathDeriv he i))
    (hp (hg.pathDeriv he i) hh) i) t) y).trans ?_
  rw [h2, h3]
  ring

/-- The length of an imaginary quaternion. -/
theorem norm_imQ_sq (w : Fin 3 → ℝ) : ‖imQ w‖ ^ 2 = w ⬝ᵥ w := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
  ring

variable {v : Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
theorem contMDiff_sqrt (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {s : ℝ} (hs : 0 < s) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => √(v y ⬝ᵥ v y + s ^ 2) := by
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => v y ⬝ᵥ v y := by
    simp only [dotProduct]
    exact ContMDiff.sum fun i _ => (contMDiff_pi_space.1 hv i).mul (contMDiff_pi_space.1 hv i)
  have h0 (y : Y) : 0 < v y ⬝ᵥ v y + s ^ 2 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)
  exact fun y => (Real.contDiffAt_sqrt (h0 y).ne').contMDiffAt.comp y
    ((hf y).add contMDiffAt_const)

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {v : Λ → Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_dotProduct_self (hv : IsSmoothFunctionFamily v) :
    IsSmoothFunctionFamily fun p y => v p y ⬝ᵥ v p y :=
  ContMDiff.sum fun i _ => (contMDiff_pi_space.1 hv i).mul (contMDiff_pi_space.1 hv i)

variable [CompactSpace Y] (hE : IsFrameFamily e) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v)
include hE hΩ hv

/-- The Laplacian of the square of the length of a field is bounded, with one constant for a smooth
family. -/
theorem exists_abs_pathLaplacian_dotProduct_self_le : ∃ C, 0 ≤ C ∧ ∀ p ∈ Ω, ∀ t y,
    |pathLaplacian (e p) (fun _ y => v p y ⬝ᵥ v p y) t y| ≤ C := by
  have hf (i : Fin 3) := hE.frameDeriv
    (hE.frameDeriv (isSmoothFunctionFamily_dotProduct_self hv) i) i
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_isCompact hΩ hf
  refine ⟨∑ _ : Fin 3, C, Finset.sum_nonneg fun _ _ => hC, fun p hp t y => ?_⟩
  rw [pathLaplacian_const]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i p hp y)

/-- **The derivatives of the length of a field**, with constants which do not depend on `s`. -/
theorem exists_pathLaplacian_sqrt_le (he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (e p) univ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ Ω, ∀ s > 0, ∀ W : Y → ℝ,
      (W = fun y => √(v p y ⬝ᵥ v p y + s ^ 2)) → ∀ t y,
        (∀ i, |pathDeriv (e p) i (fun _ => W) t y| ≤ C) ∧
        |pathLaplacian (e p) (fun _ => W) t y| * W y ≤ C ∧
        pathLaplacian (e p) (fun _ y => (W y ^ 2)⁻¹) t y * W y ^ 4 ≤ C := by
  have hQ' : IsSmoothFunctionFamily fun p y => imQ (v p y) := imQCLM.contMDiff.comp hv
  obtain ⟨K, hK, h1'⟩ := exists_norm_le_of_isCompact hΩ (hE.frameDeriv hQ')
  obtain ⟨L, hL, h2'⟩ := exists_abs_pathLaplacian_dotProduct_self_le hE hΩ hv
  refine ⟨K + L + 32 * K ^ 2, by positivity, fun p hp s hs W hW t y => ?_⟩
  set Q : ℝ → Y → ℍ[ℝ] := fun _ y => imQ (v p y)
  have hQ : IsSmoothFunctionFamily Q := isSmoothFunctionFamily_const (hQ'.contMDiff p)
  set f : ℝ → Y → ℝ := fun _ y => v p y ⬝ᵥ v p y
  have hf : IsSmoothFunctionFamily f :=
    isSmoothFunctionFamily_const ((isSmoothFunctionFamily_dotProduct_self hv).contMDiff p)
  have hfQ : f = fun t y => ⟪Q t y, Q t y⟫ := by
    funext t y
    rw [real_inner_self_eq_norm_sq, norm_imQ_sq]
  have h1 (i) (t) (y) : ‖pathDeriv (e p) i Q t y‖ ≤ K := by
    cases i with
    | none => exact (norm_eq_zero.2 (deriv_const t _)).trans_le hK
    | some i => exact h1' i p hp y
  have h2 := h2' p hp
  have hWs : IsSmoothFunctionFamily fun _ : ℝ => W := by
    rw [hW]
    exact isSmoothFunctionFamily_const (contMDiff_sqrt (hv.contMDiff p) hs)
  have h3 (i) (t) (y) : |pathDeriv (e p) i f t y| ≤ 2 * K * √(f t y) := by
    have h4 : pathDeriv (e p) i f t y =
        ⟪pathDeriv (e p) i Q t y, Q t y⟫ + ⟪Q t y, pathDeriv (e p) i Q t y⟫ := by
      rw [hfQ]
      exact congrFun (congrFun (pathDeriv_bilin (innerSL ℝ) hQ hQ i) t) y
    have h5 : ‖Q t y‖ = √(f t y) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_imQ_sq]
    rw [h4, real_inner_comm (pathDeriv (e p) i Q t y), ← two_mul, abs_mul, abs_two]
    have h6 := abs_real_inner_le_norm (pathDeriv (e p) i Q t y) (Q t y)
    have h7 := mul_le_mul_of_nonneg_right (h1 i t y) (norm_nonneg (Q t y))
    rw [h5] at h6 h7
    linarith
  have h0 (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h00 (y : Y) : 0 < v p y ⬝ᵥ v p y + s ^ 2 := add_pos_of_nonneg_of_pos (h0 y) (by positivity)
  have hW0 (y : Y) : 0 < W y := by
    rw [hW]
    exact Real.sqrt_pos.2 (h00 y)
  have hW2 (y : Y) : W y * W y = v p y ⬝ᵥ v p y + s ^ 2 := by
    rw [hW]
    exact Real.mul_self_sqrt (h00 y).le
  -- the square of the function
  set F : ℝ → Y → ℝ := fun _ y => W y * W y
  have hF : IsSmoothFunctionFamily F := ContMDiff.mul hWs hWs
  have hFf : F = fun t y => f t y + (fun _ _ => s ^ 2 : ℝ → Y → ℝ) t y :=
    funext fun _ => funext fun y => hW2 y
  have hs' : IsSmoothFunctionFamily (fun _ _ => s ^ 2 : ℝ → Y → ℝ) := contMDiff_const
  have h4 (i) (t) (y) : pathDeriv (e p) i F t y = pathDeriv (e p) i f t y := by
    rw [hFf, pathDeriv_add hf hs', pathDeriv_const]
    exact add_zero _
  have h5 (t) (y) : pathLaplacian (e p) F t y = pathLaplacian (e p) f t y := by
    simp only [pathLaplacian]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show pathDeriv (e p) i F = pathDeriv (e p) i f from funext fun t => funext (h4 i t)]
  have h6 (i) (t) (y) : pathDeriv (e p) i F t y = 2 * W y * pathDeriv (e p) i (fun _ => W) t y := by
    refine (congrFun (congrFun (pathDeriv_smul hWs hWs i) t) y).trans ?_
    simp only [smul_eq_mul]
    ring
  have h7 (i) (t) (y) : |pathDeriv (e p) i (fun _ => W) t y| ≤ K := by
    have h8 := h3 i t y
    rw [← h4, h6, abs_mul, abs_mul, abs_two, abs_of_pos (hW0 y)] at h8
    have h9 : √(f t y) ≤ W y := Real.sqrt_le_iff.2 ⟨(hW0 y).le, by nlinarith [hW2 y]⟩
    have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg zero_le_two hK)
    nlinarith [hW0 y]
  refine ⟨fun i => (h7 i t y).trans (by nlinarith [sq_nonneg K]), ?_, ?_⟩
  · have h8 := pathLaplacian_mul (he p) hWs hWs t y
    change pathLaplacian (e p) F t y = _ at h8
    have h9 : |∑ i, pathDeriv (e p) i (fun _ => W) t y * pathDeriv (e p) i (fun _ => W) t y| ≤
        4 * K ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
        (b := ∑ _ : Option (Fin 3), K ^ 2) (by simp))
      rw [abs_mul, sq]
      exact mul_le_mul (h7 i t y) (h7 i t y) (abs_nonneg _) hK
    have h10 := h2 t y
    rw [← h5, h8] at h10
    rw [← abs_of_pos (hW0 y), ← abs_mul, abs_le]
    rw [abs_le] at h9 h10
    constructor <;> nlinarith [sq_nonneg K]
  · set P : ℝ → Y → ℝ := fun _ y => (W y ^ 2)⁻¹
    have hFP (y : Y) : F t y * P t y = 1 := by
      simp only [F, P, ← sq]
      exact mul_inv_cancel₀ (pow_pos (hW0 y) 2).ne'
    have hP : IsSmoothFunctionFamily P := ContMDiff.inv₀ (f := fun p : ℝ × Y => W p.2 ^ 2)
      (ContMDiff.pow hWs 2) fun p => (pow_pos (hW0 p.2) 2).ne'
    have h8 : (fun t y => F t y * P t y) = fun _ _ => 1 := funext fun t => funext hFP
    have h9 := pathLaplacian_mul (he p) hF hP t y
    have h10 (i) : F t y * pathDeriv (e p) i P t y + pathDeriv (e p) i F t y * P t y = 0 := by
      have h11 := congrFun (congrFun (pathDeriv_smul (e := e p) hF hP i) t) y
      simp only [smul_eq_mul, h8, pathDeriv_const] at h11
      exact h11.symm
    rw [h8, pathLaplacian_time fun _ => 1, deriv_const', deriv_const] at h9
    have hP0 : 0 < P t y := inv_pos.2 (pow_pos (hW0 y) 2)
    have h11 (i) : -(pathDeriv (e p) i F t y * pathDeriv (e p) i P t y) ≤ 4 * K ^ 2 * P t y := by
      have h12 : pathDeriv (e p) i P t y = -(pathDeriv (e p) i F t y * P t y ^ 2) := by
        have h13 := congrArg (P t y * ·) (h10 i)
        simp only [mul_zero] at h13
        linear_combination h13 - pathDeriv (e p) i P t y * hFP y
      have h13 := h3 i t y
      have h14 : f t y ≤ F t y := by
        rw [hFf]
        exact le_add_of_nonneg_right (sq_nonneg s)
      have h15 : pathDeriv (e p) i F t y ^ 2 ≤ 4 * K ^ 2 * F t y := by
        rw [h4, ← sq_abs]
        have h16 := pow_le_pow_left₀ (abs_nonneg _) h13 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (h0 y)] at h16
        nlinarith [sq_nonneg K]
      rw [h12]
      have h16 := mul_le_mul_of_nonneg_right h15 (sq_nonneg (P t y))
      have h17 : 4 * K ^ 2 * F t y * P t y ^ 2 = 4 * K ^ 2 * P t y := by
        linear_combination 4 * K ^ 2 * P t y * hFP y
      linarith
    have h12 : -∑ i, pathDeriv (e p) i F t y * pathDeriv (e p) i P t y ≤ 16 * K ^ 2 * P t y := by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun i _ => h11 i).trans_eq ?_
      simp
      ring
    have h13 : F t y * pathLaplacian (e p) P t y ≤ (L + 32 * K ^ 2) * P t y := by
      have h14 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (h2 t y)) hP0.le
      rw [← h5] at h14
      linarith
    have h14 := mul_le_mul_of_nonneg_left h13 (mul_self_nonneg (W y))
    have h15 : W y * W y * (F t y * pathLaplacian (e p) P t y) =
        pathLaplacian (e p) P t y * W y ^ 4 := by
      simp only [F]
      ring
    have h16 : W y * W y * ((L + 32 * K ^ 2) * P t y) = L + 32 * K ^ 2 := by
      linear_combination (L + 32 * K ^ 2) * hFP y
    linarith

end Family

end SeibergWitten.LargeField

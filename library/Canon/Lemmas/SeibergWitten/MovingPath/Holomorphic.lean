/-
Solutions for a large field that changes in time are nearly holomorphic.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.MovingPath.Parts

/-!
# Nearly holomorphic solutions

Let `α` be the part of the spinor of a solution along the vacuum. By the Dirac equation its
derivatives are nearly complex linear for the complex structure given by the field, up to the
derivatives of the other part. So they are controlled by the derivative of `|α|²`.

## Main results

* `SeibergWitten.MovingPath.exists_norm_sum_inner_smul_covariantPath_le`: the derivatives of `α` are
  nearly complex linear.
* `SeibergWitten.MovingPath.exists_two_mul_gradientNorm_sq_le`: they are controlled by the derivative
  of `|α|²`.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}

/-- The derivatives of the direction of a field, as a Clifford element. -/
theorem exists_norm_unitPath_imQ_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : ℝ) :
    ∃ Q, 0 ≤ Q ∧ ∀ l v t y, IsFieldAt e D l v t y → ∀ i,
      ‖unitPath he i (fun t y => imQ (v t y)) t y‖ ≤ Q := by
  obtain ⟨C, hC, h⟩ := exists_derivSize_unitPath_le he 0
  refine ⟨C * (‖imQCLM‖ * |D|), by positivity, fun l v t y hv i => ?_⟩
  refine (h _ (isSmoothFunctionFamily_imQ hv.smooth_direction) i t y).trans ?_
  gcongr
  refine (derivSize_clm_le he imQCLM 1 hv.smooth_direction t y).trans ?_
  gcongr
  exact (derivSize_mono (by simp) v t y).trans (hv.derivSize_direction_le.trans (le_abs_self D))

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir in
/-- The Dirac equation for `α`, up to the derivative of `β`. -/
theorem norm_dirac_alphaField_le (hv : IsSmoothFunctionFamily v) (hz : IsPathAt he u l v r z t y) :
    ‖-covariantPath he u (fun t => (z t).1) none (alphaField he u v z) t y +
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u (fun t => (z t).1) (some k) (alphaField he u v z) t y‖ ≤
      4 * gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y := by
  set a := fun t => (z t).1
  set α := alphaField he u v z
  set β := betaField he u v z
  set B := gradientNorm he u a β t y
  have hα : IsSmoothFunctionFamily α := isSmoothFunctionFamily_alphaField hdir hv hz.smooth
  have hβ : IsSmoothFunctionFamily β := isSmoothFunctionFamily_betaField hdir hv hz.smooth
  have h4 (i : Option (Fin 3)) : covariantPath he u a i (fun t => (z t).2) t y =
      covariantPath he u a i α t y + covariantPath he u a i β t y := by
    have h5 : (fun t => (z t).2) = fun t y => α t y + β t y :=
      funext fun t => funext fun y => (alphaField_add_betaField t y).symm
    rw [h5, covariantPath_add i hα hβ]
  have h5 := hz.covariantPath_none
  simp only [h4, mul_add, Finset.sum_add_distrib, a] at h5
  have h6 : -covariantPath he u a none α t y +
      ∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) α t y =
      covariantPath he u a none β t y -
        ∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) β t y := by
    rw [← sub_eq_zero] at h5 ⊢
    rw [← neg_eq_zero, ← h5]
    simp only [a]
    abel
  have h7 : ‖∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) β t y‖ ≤ 3 * B := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B fun k _ => ?_).trans_eq (by simp))
    rw [norm_mul, norm_imQ (by simp), one_mul]
    exact norm_covariantPath_le (some k) t y
  rw [h6]
  linarith [norm_sub_le (covariantPath he u a none β t y)
    (∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) β t y),
    norm_covariantPath_le (he := he) (u := u) (a := a) (f := β) none t y]

variable [CompactSpace Y]

include hdir hn in
/-- **The derivative of `|α|²` controls the derivative of `α`**, up to the derivative of `β`. -/
theorem exists_two_mul_gradientNorm_sq_le (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v r z t y,
    IsFieldAt e D l v t y → IsPathAt he u l v r z t y →
      2 * ‖alphaField he u v z t y‖ ^ 2 *
          gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y ^ 2 ≤
        ∑ i, pathDeriv e i (fun t y => ‖alphaField he u v z t y‖ ^ 2) t y ^ 2 +
          C * ‖alphaField he u v z t y‖ ^ 2 *
            (gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y *
              (gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y +
                ‖alphaField he u v z t y‖) +
              (gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y +
                ‖alphaField he u v z t y‖) ^ 2) := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_unitPath_imQ_le he D
  refine ⟨4 * (4 + 2 * Q) + 2 * (4 + 2 * Q) ^ 2 + 2 * Q ^ 2, by positivity,
    fun l v r z t y hv hz => ?_⟩
  have hy := hv.eventually_dotProduct_self
  set a := fun t => (z t).1
  set α := alphaField he u v z
  set β := betaField he u v z
  set A := gradientNorm he u a α t y
  set B := gradientNorm he u a β t y
  have hα : IsSmoothFunctionFamily α :=
    isSmoothFunctionFamily_alphaField hdir hv.smooth_direction hz.smooth
  have h1 : imQ (v t y) * α t y = α t y * imQ (direction he u y) :=
    imQ_mul_alphaPart hy.self_of_nhds (hn y)
  have h4 := norm_sq_mul_sum_norm_sq_le hy.self_of_nhds h1
    (fun i => imQ_mul_covariantPath_alphaField hdir hv.smooth_direction hz.smooth hn hy i)
    (norm_dirac_alphaField_le hdir hv.smooth_direction hz)
  have h5 (i : Option (Fin 3)) : pathDeriv e i (fun t y => ‖α t y‖ ^ 2) t y =
      2 * ⟪covariantPath he u a i α t y, α t y⟫ := by
    simp only [← real_inner_self_eq_norm_sq]
    rw [pathDeriv_inner (a := a) hdir hn i hα hα]
    exact (congrArg₂ (· + ·) rfl (real_inner_comm _ _)).trans (two_mul _).symm
  set m := ‖α t y‖
  set S := √(∑ i, ⟪covariantPath he u a i α t y, α t y⟫ ^ 2)
  have hA : 0 ≤ A := gradientNorm_nonneg _ _
  have hB : 0 ≤ B := gradientNorm_nonneg _ _
  have hm : 0 ≤ m := norm_nonneg _
  have hS : S ≤ m * A := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, gradientNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, ← sq_abs, mul_comm m]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h6 : ∑ i, ‖unitPath he i (fun t y => imQ (v t y)) t y‖ ≤ 4 * Q :=
    (Finset.sum_le_card_nsmul _ _ Q fun i _ => hQ l v t y hv i).trans_eq (by simp)
  have h7 : ∑ i, ‖unitPath he i (fun t y => imQ (v t y)) t y‖ ^ 2 ≤ 4 * Q ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (Q ^ 2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hQ l v t y hv i) 2).trans_eq (by simp)
  simp only [h5, mul_pow]
  rw [← Finset.mul_sum]
  rw [← gradientNorm_sq] at h4
  set q := ∑ i, ‖unitPath he i (fun t y => imQ (v t y)) t y‖
  set σ := m * (4 * B) + m ^ 2 * q / 2
  have hσ : σ ≤ m * ((4 + 2 * Q) * (B + m)) := by
    have h8 : m ^ 2 * q ≤ m ^ 2 * (4 * Q) := by gcongr
    have h9 : 0 ≤ m * B * Q := by positivity
    have h10 : 0 ≤ m ^ 2 := by positivity
    simp only [σ]
    linarith
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hσ0 : 0 ≤ σ := by positivity
  have h8 : S * σ ≤ m * A * (m * ((4 + 2 * Q) * (B + m))) := by gcongr
  have h9 : σ ^ 2 ≤ (m * ((4 + 2 * Q) * (B + m))) ^ 2 := by gcongr
  have h10 : m ^ 4 * (∑ i, ‖unitPath he i (fun t y => imQ (v t y)) t y‖ ^ 2) ≤
      m ^ 2 * (B + m) ^ 2 * (4 * Q ^ 2) := by
    have : m ^ 4 ≤ m ^ 2 * (B + m) ^ 2 := by
      rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring]
      gcongr
      linarith
    gcongr
  have h11 : 0 ≤ m ^ 2 * (A * (B + m)) * ((4 + 2 * Q) ^ 2 + Q ^ 2) := by positivity
  have h12 : 0 ≤ m ^ 2 * (B + m) ^ 2 * (4 + 2 * Q) := by positivity
  linarith

include hdir hn in
/-- **The derivatives of `α` are nearly complex linear** for left multiplication by the direction of
the field, up to the derivative of `β`. -/
theorem exists_norm_sum_inner_smul_covariantPath_le (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v r z t y,
    IsFieldAt e D l v t y → IsPathAt he u l v r z t y → ∀ ξ : ℍ[ℝ],
      ‖∑ i, ⟪imQ (v t y) * ξ, pathUnit i⟫ •
          covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y +
        (∑ i, ⟪ξ, pathUnit i⟫ •
          covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y) *
            imQ (direction he u y)‖ ≤
      C * ‖ξ‖ * (gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y +
        ‖alphaField he u v z t y‖) := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_unitPath_imQ_le he D
  refine ⟨4 + 2 * Q, by positivity, fun l v r z t y hv hz ξ => ?_⟩
  have hy := hv.eventually_dotProduct_self
  have h1 := norm_sum_inner_smul_add_le hy.self_of_nhds (hn y)
    (fun i => imQ_mul_covariantPath_alphaField hdir hv.smooth_direction hz.smooth hn hy i)
    (norm_dirac_alphaField_le hdir hv.smooth_direction hz) ξ
  have h2 : ∑ i, ‖unitPath he i (fun t y => imQ (v t y)) t y‖ ≤ 4 * Q :=
    (Finset.sum_le_card_nsmul _ _ Q fun i _ => hQ l v t y hv i).trans_eq (by simp)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (norm_nonneg (alphaField he u v z t y))) (norm_nonneg ξ)
  have h4 : 0 ≤ ‖ξ‖ * (Q * gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y) :=
    mul_nonneg (norm_nonneg ξ) (mul_nonneg hQ0 (gradientNorm_nonneg _ _))
  have h5 := mul_nonneg (norm_nonneg ξ) (norm_nonneg (alphaField he u v z t y))
  linarith

end SeibergWitten.MovingPath

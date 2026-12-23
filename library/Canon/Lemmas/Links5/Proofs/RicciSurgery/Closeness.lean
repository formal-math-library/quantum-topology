/-
Metrics that are close with their covariant derivatives are close with their derivatives.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Bounds
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBootstrap
import Canon.Lemmas.Riemannian.Surgery.Compactness.UniformBootstrap
import Canon.Published5.RicciSurgery.Close

/-!
# Closeness with covariant derivatives and closeness in coordinates

On a compact set the derivatives of a tensor in coordinates are bounded by its covariant derivatives
with respect to a fixed metric. So a metric that is close to a fixed one in the sense of
`Published5.RicciSurgery.IsCloseOn` is close to it with its derivatives in coordinates.

## Main results

* `Links5.exists_norm_iteratedFDeriv_covIter_le`: bounds by covariant derivatives.
* `Links5.exists_norm_iteratedFDeriv_sub_le`: closeness in coordinates.
-/

open Set Riemannian Riemannian.Coord
open scoped ContDiff

set_option maxSynthPendingDepth 2

noncomputable section

namespace Links5

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U K : Set (Space n)}

/-- The derivatives of a smooth map up to a given order are bounded on a compact set. -/
theorem exists_norm_iteratedFDeriv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U K : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ N, ∀ y ∈ K, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := SmoothLimit.exists_bound_le (j := N)
    (f := fun i (y : K) => ‖iteratedFDeriv ℝ i f y‖) fun i _ => by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hf.continuousOn_iteratedFDerivWithin
        (m := i) (WithTop.coe_le_coe.2 le_top) hU.uniqueDiffOn).mono hKU)
      exact ⟨C, fun y => (congrArg norm (iteratedFDerivWithin_of_isOpen (f := f) i hU
        (hKU y.2))).symm.trans_le (hC y y.2)⟩
  exact ⟨C, hC0, fun i hi y hy => hC i hi ⟨y, hy⟩⟩

/-- A metric on an open set is one on each of its open parts. -/
theorem isMetricOn_of_subset {V : Set (Space n)} (hg : IsMetricOn g U) (hV : IsOpen V)
    (hVU : V ⊆ U) : IsMetricOn g V :=
  ⟨hV, hg.contDiffOn.mono hVU, hg.symm, fun z hz => hg.pos z (hVU hz)⟩

/-- **On a compact set the derivatives of a tensor are bounded by its covariant derivatives.** -/
theorem exists_norm_iteratedFDeriv_covIter_le (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m N : ℕ) : ∀ k, ∃ C, 0 ≤ C ∧ ∀ (V : Set (Space n)) (S : Comp n m), IsOpen V →
      V ⊆ U → (∀ a, ContDiffOn ℝ ∞ (S a) V) → ∀ y ∈ V ∩ K, ∀ b, 0 ≤ b →
      (∀ i ≤ k + N, ∀ a, |covIter g i S a y| ≤ b) →
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun z a => covIter g k S a z) y‖ ≤ C * b := by
  induction N with
  | zero =>
    refine fun k => ⟨1, zero_le_one, fun V S _ _ _ y _ b hb h i hi => ?_⟩
    rw [Nat.le_zero.1 hi, norm_iteratedFDeriv_zero, one_mul, pi_norm_le_iff_of_nonneg hb]
    exact h k le_rfl
  | succ N ih =>
    intro k
    obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_le hg.isOpen (contDiffOn_gammaVal hg) hK hKU N
    obtain ⟨C₀, hC₀, h₀⟩ := ih k
    obtain ⟨C₁, hC₁, h₁⟩ := ih (k + 1)
    refine ⟨max C₀ (‖shiftMap n (m + k)‖ * C₁ + ‖christoffelMap n (m + k)‖ * 2 ^ N * (A * C₀)),
      hC₀.trans (le_max_left _ _), fun V S hV hVU hS y hy b hb h i hi => ?_⟩
    have hgV := isMetricOn_of_subset hg hV hVU
    have h₀' := h₀ V S hV hVU hS y hy b hb fun i hi => h i (by omega)
    rcases hi.lt_or_eq with hi | rfl
    · exact (h₀' i (Nat.lt_succ_iff.1 hi)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
    have hs : ∀ l, ContDiffOn ℝ ∞ (fun z a => covIter g l S a z) V := fun l =>
      contDiffOn_pi.2 fun a => contDiffOn_covIter hgV hS l a
    have hΓ := contDiffOn_gammaVal hgV
    have h1 : ContDiffAt ℝ N (fun z => shiftMap n (m + k) fun a => covIter g (k + 1) S a z) y :=
      (((shiftMap n (m + k)).contDiff.comp_contDiffOn (hs (k + 1))).contDiffAt
        (hV.mem_nhds hy.1)).of_le (WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiffAt ℝ N
        (fun z => christoffelMap n (m + k) (gammaVal g z) fun a => covIter g k S a z) y :=
      (((christoffelMap n (m + k)).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hΓ
        (hs k)).contDiffAt (hV.mem_nhds hy.1)).of_le (WithTop.coe_le_coe.2 le_top)
    rw [SmoothLimit.norm_iteratedFDeriv_succ_eq hV
        (fun z hz => fderiv_components hgV (contDiffOn_covIter hgV hS k) hz) hy.1]
    refine (congrArg norm (fun_iteratedFDeriv_add_apply h1 h2)).trans_le ?_
    refine ((norm_add_le _ _).trans (add_le_add ?_ ?_)).trans
      ((add_mul _ _ b).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hb))
    · rw [mul_assoc]
      exact ((shiftMap n (m + k)).norm_iteratedFDeriv_comp_left
        ((hs (k + 1)).contDiffAt (hV.mem_nhds hy.1)) (WithTop.coe_le_coe.2 le_top)).trans
          (mul_le_mul_of_nonneg_left (h₁ V S hV hVU hS y hy b hb
            (fun i hi => h i (by omega)) N le_rfl) (norm_nonneg _))
    · refine (SmoothLimit.norm_iteratedFDeriv_bilin_le hV _ hΓ (hs k) hy.1
        (fun i hi => hA i hi y hy.2) h₀').trans_eq ?_
      ring

/-- The bilinear form with given coefficients. -/
def ofCoefficients (n : ℕ) : ((Fin 2 → Fin n) → ℝ) →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  (dirCLM (Space n →L[ℝ] ℝ)).comp <| ContinuousLinearMap.pi fun i =>
    (dirCLM ℝ).comp <| ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ![i, j]

/-- A bilinear form has its coefficients. -/
theorem ofCoefficients_apply (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    ofCoefficients n (fun a => B (vec (a 0)) (vec (a 1))) = B := by
  conv_rhs => rw [eq_dirCLM B]
  exact congrArg (dirCLM _) (funext fun i => (eq_dirCLM (B (vec i))).symm)

/-- **Metrics that are close with their covariant derivatives are close in coordinates**, on a
compact set. -/
theorem exists_norm_iteratedFDeriv_sub_le (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (N : ℕ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ (ε : ℝ) (h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
      (V : Set (Space n)), ε ≤ δ → IsOpen V → V ⊆ U → ContDiffOn ℝ ∞ h V →
      Published5.RicciSurgery.IsCloseOn ε g h V →
      ∀ y ∈ V ∩ K, ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun z => h z - g z) y‖ ≤ η := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_covIter_le hg hK hKU 2 N 0
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_norm_iteratedFDeriv_le hg.isOpen hg.contDiffOn hK hKU 0
  set D := √((Λ + 1) ^ (2 + N))
  set B := ‖ofCoefficients n‖ * (C * D)
  have hB : 0 ≤ B := by positivity
  refine ⟨min (η / (B + 1)) ((N : ℝ) + 1)⁻¹, by positivity,
    fun ε h V hδ hV hVU hh hc y hy j hj => ?_⟩
  obtain ⟨hε, c, hcε, hc⟩ := hc
  have hgV := isMetricOn_of_subset hg hV hVU
  let S : Comp n 2 := fun a z => gram h z (a 0) (a 1) - gram g z (a 0) (a 1)
  have hS : ∀ a, ContDiffOn ℝ ∞ (S a) V := fun a =>
    ((hh.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub (contDiffOn_gram hgV _ _)
  have hN : N ≤ ⌊ε⁻¹⌋₊ := Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans
    ((le_inv_comm₀ hε (by positivity)).1 (hδ.trans (min_le_right _ _))))
  have hcov : ∀ i ≤ 0 + N, ∀ a, |covIter g i S a y| ≤ ε * D := fun i hi a => by
    have h1 : compSq g (covIter g i S) y ≤ ε ^ 2 :=
      (Finset.single_le_sum (f := fun k => compSq g (covIter g k S) y)
        (fun k _ => compSq_nonneg hgV hy.1 _) (Finset.mem_range.2 (by omega))).trans
          ((hc y hy.1).trans hcε.le)
    have h2 : ∀ v, g y v v ≤ (Λ + 1) * ‖v‖ ^ 2 := fun v => by
      have h3 := hΛ 0 le_rfl y hy.2
      rw [norm_iteratedFDeriv_zero] at h3
      refine ((Real.le_norm_self _).trans ((g y).le_opNorm₂ v v)).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine (abs_apply_le hgV hy.1 h2 h1 a).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (pow_le_pow_right₀ (by linarith) (by omega))) hε.le
  have key := hC V S hV hVU hS y hy _ (by positivity) hcov j hj
  have he : (fun z => h z - g z) = ofCoefficients n ∘ fun z a => S a z := funext fun z =>
    (ofCoefficients_apply (h z - g z)).symm
  rw [he]
  refine ((ofCoefficients n).norm_iteratedFDeriv_comp_left
    ((contDiffOn_pi.2 hS).contDiffAt (hV.mem_nhds hy.1)) (WithTop.coe_le_coe.2 le_top)).trans
      ((mul_le_mul_of_nonneg_left key (norm_nonneg _)).trans ?_)
  calc ‖ofCoefficients n‖ * (C * (ε * D)) = B * ε := by simp only [B]; ring
    _ ≤ (B + 1) * (η / (B + 1)) := mul_le_mul (by linarith) (hδ.trans (min_le_left _ _)) hε.le
      (by linarith)
    _ = η := mul_div_cancel₀ _ (by linarith)

end Links5

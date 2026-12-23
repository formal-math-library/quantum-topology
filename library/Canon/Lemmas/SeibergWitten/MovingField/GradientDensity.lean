/-
The Laplacian of the densities of solutions on flat space for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.VacuumBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# The densities of the derivatives of a solution

For a solution for a large field `κ (c, w)` that varies, the Laplacian of the square of the length
of its derivatives is bounded below by the second derivatives, up to terms of the size `κ`. The same
holds for the part of the spinor across the vacuum.

## Main results

* `SeibergWitten.MovingField.exists_le_flatLaplacian_density`: the derivatives of the spinor.
* `SeibergWitten.MovingField.exists_le_flatLaplacian_gradientSq_secondPart`: the derivatives of the
  second part.
-/

open Complex EmbeddedContact Filter SeibergWitten.ZeroLine Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

section Sections

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

theorem norm_covariantDeriv_le (i : Fin 4) :
    ‖covariantDeriv A η p (axis i)‖ ≤ √(gradientSq A η p) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖covariantDeriv A η p (axis i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem sum_norm_covariantDeriv_sq_le (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    (∑ i, ‖covariantDeriv A η p (axis i)‖) ^ 2 ≤ 4 * gradientSq A η p := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => ‖covariantDeriv A η p (axis i)‖)
  simpa [gradientSq] using this

theorem contDiffAt_gradientSq (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p) :
    ContDiffAt ℝ ∞ (gradientSq A η) p :=
  ContDiffAt.sum fun i _ => (contDiffAt_covariantDeriv hA hη (axis i)).norm_sq ℝ

/-- The derivative of the density. -/
theorem sum_fderiv_gradientSq_sq_le (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p) :
    ∑ i, fderiv ℝ (gradientSq A η) p (axis i) ^ 2 ≤ 4 * gradientSq A η p *
      ∑ j, gradientSq A (fun q => covariantDeriv A η q (axis j)) p := by
  have hd (j : Fin 4) := (contDiffAt_covariantDeriv hA hη (axis j)).differentiableAt (by simp)
  have h1 (i : Fin 4) : fderiv ℝ (gradientSq A η) p (axis i) ^ 2 ≤ 4 * gradientSq A η p *
      ∑ j, ‖covariantDeriv A (fun q => covariantDeriv A η q (axis j)) p (axis i)‖ ^ 2 := by
    have h2 : fderiv ℝ (gradientSq A η) p (axis i) =
        ∑ j, 2 * (conj (covariantDeriv A η p (axis j)) *
          covariantDeriv A (fun q => covariantDeriv A η q (axis j)) p (axis i)).re := by
      have h3 : gradientSq A η = fun q => ∑ j, ‖covariantDeriv A η q (axis j)‖ ^ 2 := rfl
      rw [h3, fderiv_fun_sum fun j _ => (hd j).norm_sq ℝ, sum_apply]
      exact Finset.sum_congr rfl fun j _ => fderiv_norm_sq (hd j) _
    have h3 : |∑ j, 2 * (conj (covariantDeriv A η p (axis j)) *
        covariantDeriv A (fun q => covariantDeriv A η q (axis j)) p (axis i)).re| ≤
        2 * ∑ j, ‖covariantDeriv A η p (axis j)‖ *
          ‖covariantDeriv A (fun q => covariantDeriv A η q (axis j)) p (axis i)‖ := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_two]
      gcongr
      refine (abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, RCLike.norm_conj]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => ‖covariantDeriv A η p (axis j)‖)
      fun j => ‖covariantDeriv A (fun q => covariantDeriv A η q (axis j)) p (axis i)‖
    rw [h2, ← sq_abs]
    calc _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ _ := by
        rw [mul_pow, gradientSq]
        linarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  rfl

/-- **The Laplacian of the density** `|D η|²` is bounded below. -/
theorem le_flatLaplacian_gradientSq {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hη : ContDiffOn ℝ ∞ η U) (hp : p ∈ U) {B N : ℝ}
    (hF : ∀ i j, |curvature A i j p| ≤ B)
    (hN : ∀ j, ‖covariantDeriv A (connectionLaplacian A η) p (axis j) +
      I * (∑ i, fderiv ℝ (curvature A i j) p (axis i) : ℝ) * η p‖ ≤ N) :
    2 * ∑ j, gradientSq A (fun q => covariantDeriv A η q (axis j)) p -
      16 * B * gradientSq A η p - 4 * N * √(gradientSq A η p) ≤
        flatLaplacian (gradientSq A η) p := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF 0 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have hg : 0 ≤ gradientSq A η p := gradientSq_nonneg η
  set S := ∑ i, ‖covariantDeriv A η p (axis i)‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hS2 : S ^ 2 ≤ 4 * gradientSq A η p := sum_norm_covariantDeriv_sq_le A η p
  have hS1 : S ≤ 2 * √(gradientSq A η p) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hg]
    linarith
  have h1 (j : Fin 4) : -(‖covariantDeriv A η p (axis j)‖ * (N + 2 * (B * S))) ≤
      (conj (covariantDeriv A η p (axis j)) *
        (covariantDeriv A (connectionLaplacian A η) p (axis j) +
          I * (∑ i, fderiv ℝ (curvature A i j) p (axis i) : ℝ) * η p +
          2 * I * ∑ i, curvature A i j p * covariantDeriv A η p (axis i))).re := by
    refine neg_le_of_abs_le ((abs_re_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add (hN j) ?_)
    rw [norm_mul, norm_mul, norm_I, mul_one, RCLike.norm_ofNat, Finset.mul_sum]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_real]
    gcongr
    exact hF i j
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h2
  rw [flatLaplacian_gradientSq hU hA hη hp]
  have h3 := mul_le_mul_of_nonneg_left hS1 hN0
  have h4 := mul_le_mul_of_nonneg_left hS2 hB
  change -(S * (N + 2 * (B * S))) ≤ _ at h2
  linarith

end Sections

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E} {p : ℂ × ℂ} {D : ℝ}
  (hf : ContDiffAt ℝ ∞ f p) (hD : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n f p‖ ≤ D)

include hD in
theorem norm_le_of_norm_iteratedFDeriv_le : ‖f p‖ ≤ D := by
  simpa using hD 0 (by simp)

include hD in
theorem norm_fderiv_axis_le (i : Fin 4) : ‖fderiv ℝ f p (axis i)‖ ≤ D := by
  have h1 := hD 1 (by simp)
  rw [norm_iteratedFDeriv_one] at h1
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rwa [norm_axis, mul_one]

include hf hD in
theorem norm_fderiv_fderiv_axis_le (i j : Fin 4) :
    ‖fderiv ℝ (fun q => fderiv ℝ f q (axis i)) p (axis j)‖ ≤ D := by
  have h1 := hD 2 (by simp)
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h1
  rw [fderiv_fderiv_apply (hf.of_le (by norm_cast))]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_axis, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rwa [norm_axis, mul_one]

include hf hD in
theorem norm_fderiv_flatLaplacian_le (j : Fin 4) :
    ‖fderiv ℝ (flatLaplacian f) p (axis j)‖ ≤ 4 * D := by
  have h1 := hD 3 (by simp)
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h1
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ f) p := hf.fderiv_right le_rfl
  have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) p := h2.fderiv_right le_rfl
  have h4 (i : Fin 4) := ((h3.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (axis i) p)).clm_apply (hasFDerivAt_const (axis i) p)
  have h5 := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h4 i).fderiv
  have h6 : flatLaplacian f = fun q => ∑ i, fderiv ℝ (fderiv ℝ f) q (axis i) (axis i) := rfl
  rw [h6, h5, sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (b := ∑ _i : Fin 4, D) (by simp))
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_axis, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_axis, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rwa [norm_axis, mul_one]

end Derivatives

section Point

variable {κ B : ℝ} {s t α β η : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}
  {p : ℂ × ℂ}

/-- The derivative of the square of the length of a section is bounded. -/
theorem abs_fderiv_norm_sq_le (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (hη : DifferentiableAt ℝ η p)
    (x : ℂ × ℂ) :
    |fderiv ℝ (fun q => ‖η q‖ ^ 2) p x| ≤ 2 * (‖η p‖ * ‖covariantDeriv A η p x‖) := by
  rw [fderiv_norm_sq (A := A) hη, abs_mul, abs_two]
  gcongr
  refine (abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, RCLike.norm_conj]

variable (hα : ContDiffAt ℝ ∞ α p) (hβ : ContDiffAt ℝ ∞ β p)
  (hs : ContDiffAt ℝ ∞ s p) (ht : ContDiffAt ℝ ∞ t p)
  (hsB : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n s p‖ ≤ B) (htB : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n t p‖ ≤ B)
  (hαB : ‖α p‖ ≤ B) (hβB : ‖β p‖ ≤ B)

include hα hβ hs ht hsB htB hαB hβB in
/-- The derivative of the product of a section and the squares of the lengths of the spinor and the
vacuum. -/
theorem norm_covariantDeriv_lengths_mul_le (hκ : 0 ≤ κ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hη : DifferentiableAt ℝ η p) (j : Fin 4) :
    ‖covariantDeriv A (fun q => (κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2 +
      (a * ‖s q‖ ^ 2 + b * ‖t q‖ ^ 2)) : ℝ) * η q) p (axis j)‖ ≤
        κ * (4 * B * (√(gradientSq A α p + gradientSq A β p) + B) * ‖η p‖ +
          4 * B ^ 2 * ‖covariantDeriv A η p (axis j)‖) := by
  set G := gradientSq A α p + gradientSq A β p
  have hB : 0 ≤ B := (norm_nonneg _).trans hαB
  have h1 {γ : ℂ × ℂ → ℂ} (h : ContDiffAt ℝ ∞ γ p) : HasFDerivAt (fun q => ‖γ q‖ ^ 2)
      (fderiv ℝ (fun q => ‖γ q‖ ^ 2) p) p := ((h.differentiableAt (by simp)).norm_sq ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2 + (a * ‖s q‖ ^ 2 + b * ‖t q‖ ^ 2)) _ p :=
    ((h1 hα).add (h1 hβ)).add (((h1 hs).const_mul a).add ((h1 ht).const_mul b))
  have h3 : HasFDerivAt (fun q =>
      ((κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2 + (a * ‖s q‖ ^ 2 + b * ‖t q‖ ^ 2)) : ℝ) : ℂ)) _ p :=
    ofRealCLM.hasFDerivAt.comp p (h2.const_mul κ)
  have h4 {γ : ℂ × ℂ → ℂ} (h : ContDiffAt ℝ ∞ γ p) (hγ : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n γ p‖ ≤ B) :
      ‖γ p‖ ^ 2 ≤ B ^ 2 ∧ |fderiv ℝ (fun q => ‖γ q‖ ^ 2) p (axis j)| ≤ 2 * (B * B) := by
    have h5 := norm_le_of_norm_iteratedFDeriv_le hγ
    refine ⟨pow_le_pow_left₀ (norm_nonneg _) h5 2,
      (abs_fderiv_norm_sq_le 0 (h.differentiableAt (by simp)) _).trans ?_⟩
    have h6 : covariantDeriv 0 γ p (axis j) = fderiv ℝ γ p (axis j) := by simp [covariantDeriv]
    rw [h6]
    gcongr
    exact norm_fderiv_axis_le hγ j
  have h5 {γ : ℂ × ℂ → ℂ} (h : ContDiffAt ℝ ∞ γ p) (hγ : ‖γ p‖ ≤ B)
      (hG : gradientSq A γ p ≤ G) : ‖γ p‖ ^ 2 ≤ B ^ 2 ∧
      |fderiv ℝ (fun q => ‖γ q‖ ^ 2) p (axis j)| ≤ 2 * (B * √G) := by
    refine ⟨pow_le_pow_left₀ (norm_nonneg _) hγ 2,
      (abs_fderiv_norm_sq_le A (h.differentiableAt (by simp)) _).trans ?_⟩
    gcongr
    exact (norm_covariantDeriv_le j).trans (Real.sqrt_le_sqrt hG)
  obtain ⟨k1, l1⟩ := h5 hα hαB (le_add_of_nonneg_right (gradientSq_nonneg β))
  obtain ⟨k2, l2⟩ := h5 hβ hβB (le_add_of_nonneg_left (gradientSq_nonneg α))
  obtain ⟨k3, l3⟩ := h4 hs hsB
  obtain ⟨k4, l4⟩ := h4 ht htB
  have h6 {c x y : ℝ} (hc : |c| ≤ 1) (hx : |x| ≤ y) : |c * x| ≤ y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) hc).trans hx
  rw [covariantDeriv_mul h3.differentiableAt hη, h3.fderiv, add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_add κ (_ * ‖η p‖), ← mul_assoc κ _ ‖η p‖,
    ← mul_assoc κ _ ‖covariantDeriv A η p (axis j)‖]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · change ‖((κ * (fderiv ℝ (fun q => ‖α q‖ ^ 2) p (axis j) +
      fderiv ℝ (fun q => ‖β q‖ ^ 2) p (axis j) + (a * fderiv ℝ (fun q => ‖s q‖ ^ 2) p (axis j) +
        b * fderiv ℝ (fun q => ‖t q‖ ^ 2) p (axis j))) : ℝ) : ℂ)‖ ≤ _
    rw [norm_real, norm_mul, Real.norm_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have h7 := h6 ha l3
    have h8 := h6 hb l4
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      linarith [(abs_le.1 l1).1, (abs_le.1 l1).2, (abs_le.1 l2).1, (abs_le.1 l2).2,
        (abs_le.1 h7).1, (abs_le.1 h7).2, (abs_le.1 h8).1, (abs_le.1 h8).2]
  · rw [norm_real, norm_mul, Real.norm_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have h7 := h6 ha ((abs_of_nonneg (sq_nonneg ‖s p‖)).trans_le k3)
    have h8 := h6 hb ((abs_of_nonneg (sq_nonneg ‖t p‖)).trans_le k4)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      linarith [(abs_le.1 h7).1, (abs_le.1 h7).2, (abs_le.1 h8).1, (abs_le.1 h8).2,
        sq_nonneg ‖α p‖, sq_nonneg ‖β p‖, sq_nonneg B]

include hα hβ hαB hβB in
/-- The derivative of the Laplacian of a part of a solution, for a field with the components `e` and
`z`. -/
theorem norm_covariantDeriv_connectionLaplacian_add_le {θ z : ℂ × ℂ → ℂ} {e : ℂ × ℂ → ℝ} {J : ℝ}
    {j : Fin 4} (hκ : 0 ≤ κ) (he : DifferentiableAt ℝ e p) (hz : DifferentiableAt ℝ z p)
    (heB : ∀ n ≤ 1, ‖iteratedFDeriv ℝ n e p‖ ≤ B) (hzB : ∀ n ≤ 1, ‖iteratedFDeriv ℝ n z p‖ ≤ B)
    (hη : DifferentiableAt ℝ η p) (hθ : DifferentiableAt ℝ θ p) (hηB : ‖η p‖ ≤ B) (hθB : ‖θ p‖ ≤ B)
    (hηG : ‖covariantDeriv A η p (axis j)‖ ≤ √(gradientSq A α p + gradientSq A β p))
    (hθG : ‖covariantDeriv A θ p (axis j)‖ ≤ √(gradientSq A α p + gradientSq A β p))
    (hJ : |J| ≤ κ * (5 * B + 4 * (B * √(gradientSq A α p + gradientSq A β p))))
    (h : connectionLaplacian A η =ᶠ[𝓝 p] fun q =>
      (κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2 + e q) : ℝ) * η q + -(2 * κ) * z q * θ q) :
    ‖covariantDeriv A (connectionLaplacian A η) p (axis j) + I * J * η p‖ ≤
      (10 * B ^ 2 + 3 * B) * κ * (√(gradientSq A α p + gradientSq A β p) + 1) := by
  set G := √(gradientSq A α p + gradientSq A β p)
  have hB : 0 ≤ B := (norm_nonneg _).trans hαB
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have h1 {γ : ℂ × ℂ → ℂ} (h : ContDiffAt ℝ ∞ γ p) (hγ : ‖γ p‖ ≤ B)
      (hG : ‖covariantDeriv A γ p (axis j)‖ ≤ G) :
      |fderiv ℝ (fun q => ‖γ q‖ ^ 2) p (axis j)| ≤ 2 * (B * G) := by
    refine (abs_fderiv_norm_sq_le A (h.differentiableAt (by simp)) _).trans ?_
    gcongr
  have h2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E}
      (hf : ∀ n ≤ 1, ‖iteratedFDeriv ℝ n f p‖ ≤ B) : ‖f p‖ ≤ B ∧ ‖fderiv ℝ f p (axis j)‖ ≤ B := by
    refine ⟨norm_iteratedFDeriv_zero.symm.trans_le (hf 0 zero_le_one),
      ((fderiv ℝ f p).le_opNorm _).trans ?_⟩
    rw [norm_axis, mul_one, ← norm_iteratedFDeriv_one]
    exact hf 1 le_rfl
  have hn {γ : ℂ × ℂ → ℂ} (h : ContDiffAt ℝ ∞ γ p) : HasFDerivAt (fun q => ‖γ q‖ ^ 2)
      (fderiv ℝ (fun q => ‖γ q‖ ^ 2) p) p := ((h.differentiableAt (by simp)).norm_sq ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun q => ((κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2 + e q) : ℝ) : ℂ)) _ p :=
    ofRealCLM.hasFDerivAt.comp p ((((hn hα).add (hn hβ)).add he.hasFDerivAt).const_mul κ)
  have h4 : HasFDerivAt (fun q => -(2 * κ : ℂ) * z q) _ p := hz.hasFDerivAt.const_mul _
  have k1 := h1 hα hαB ((norm_covariantDeriv_le j).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (gradientSq_nonneg β))))
  have k2 := h1 hβ hβB ((norm_covariantDeriv_le j).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (gradientSq_nonneg α))))
  have k3 : ‖((κ * (fderiv ℝ (fun q => ‖α q‖ ^ 2) p (axis j) +
      fderiv ℝ (fun q => ‖β q‖ ^ 2) p (axis j) + fderiv ℝ e p (axis j)) : ℝ) : ℂ)‖ ≤
        κ * (4 * (B * G) + B) := by
    rw [norm_real, norm_mul, Real.norm_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) hκ
    have := (h2 heB).2
    simp only [Real.norm_eq_abs] at *
    linarith
  have k4 : ‖((κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 + e p) : ℝ) : ℂ)‖ ≤ κ * (2 * B ^ 2 + B) := by
    rw [norm_real, norm_mul, Real.norm_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) hκ
    have := pow_le_pow_left₀ (norm_nonneg _) hαB 2
    have := pow_le_pow_left₀ (norm_nonneg _) hβB 2
    simp only [norm_pow, norm_norm]
    linarith [(h2 heB).1]
  have k5 : ‖(-(2 * κ) : ℂ)‖ = 2 * κ := by
    rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hκ, RCLike.norm_ofNat]
  rw [covariantDeriv_congr h, covariantDeriv_add (h3.differentiableAt.fun_mul hη)
    (h4.differentiableAt.fun_mul hθ), covariantDeriv_mul h3.differentiableAt hη,
    covariantDeriv_mul h4.differentiableAt hθ, h3.fderiv, h4.fderiv]
  refine norm_add₃_le.trans ((add_le_add (add_le_add ((norm_add_le _ _).trans (add_le_add
    (b := κ * (2 * B ^ 2 + B) * G) (d := κ * (4 * (B * G) + B) * B) ?_ ?_))
      ((norm_add_le _ _).trans (add_le_add (b := 2 * κ * B * G) (d := 2 * κ * B * B) ?_ ?_)))
        (b := _) (d := κ * (5 * B + 4 * (B * G)) * B) ?_).trans ?_)
  · rw [norm_mul]
    gcongr
  · rw [norm_mul]
    gcongr
    exact k3
  · rw [norm_mul, norm_mul, k5]
    gcongr
    exact (h2 hzB).1
  · rw [norm_mul, smul_apply, smul_eq_mul, norm_mul, k5]
    gcongr
    exact (h2 hzB).2
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
    gcongr
    exact hJ
  · have : 0 ≤ κ * (2 * B ^ 2 + 3 * B) := by positivity
    linarith

end Point

section Solutions

/-- The values of a solution at a point are at most `B`, and its curvature is at most `B κ`. -/
structure IsSizedAt (B κ : ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : Prop where
  norm_fst_le : ‖α p‖ ≤ B
  norm_snd_le : ‖β p‖ ≤ B
  abs_curvature_le (i j : Fin 4) : |curvature A i j p| ≤ B * κ

/-- The divergence of the curvature of a solution. -/
theorem abs_sum_fderiv_curvature_le {B D κ : ℝ} {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ}
    {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} (hκ : 0 ≤ κ) (hU : IsOpen U)
    (hc : ContDiffOn ℝ ∞ c U) (hw : ContDiffOn ℝ ∞ w U) (hx : IsSolutionOn κ c w U A α β)
    (hp : p ∈ U) (hcD : ‖fderiv ℝ c p‖ ≤ D) (hwD : ‖fderiv ℝ w p‖ ≤ D) (hα : ‖α p‖ ≤ B)
    (hβ : ‖β p‖ ≤ B) (j : Fin 4) : |∑ i, fderiv ℝ (curvature A i j) p (axis i)| ≤
      κ * (5 * D + 4 * (B * √(gradientSq A α p + gradientSq A β p))) := by
  have h1 := (abs_sum_fderiv_curvature_sub_le hκ hU hc hw hx hp j).trans
    (mul_le_mul_of_nonneg_left (add_le_add hcD (mul_le_mul_of_nonneg_left hwD zero_le_four)) hκ)
  set G := √(gradientSq A α p + gradientSq A β p)
  have h2 : |(conj (α p) * covariantDeriv A α p (axis j) +
      conj (β p) * covariantDeriv A β p (axis j)).im| ≤ B * G + B * G := by
    refine (abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have hB : 0 ≤ B := (norm_nonneg _).trans hα
    gcongr
    · exact (norm_covariantDeriv_le j).trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (gradientSq_nonneg β)))
    · exact (norm_covariantDeriv_le j).trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (gradientSq_nonneg α)))
  have h3 := abs_sub_abs_le_abs_sub (∑ i, fderiv ℝ (curvature A i j) p (axis i)) (2 * κ *
    (conj (α p) * covariantDeriv A α p (axis j) + conj (β p) * covariantDeriv A β p (axis j)).im)
  rw [abs_mul (2 * κ), abs_of_nonneg (by positivity : 0 ≤ 2 * κ)] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * κ)
  linarith

/-- The divergence of the curvature of a solution for the field of a vacuum. -/
theorem exists_abs_sum_fderiv_curvature_le (B : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ {κ : ℝ} {U : Set (ℂ × ℂ)}
    {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 0 < κ → IsVacuumOn B U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      p ∈ U → ‖α p‖ ≤ B → ‖β p‖ ≤ B → ∀ j, |∑ i, fderiv ℝ (curvature A i j) p (axis i)| ≤
        κ * (K + 4 * (B * √(gradientSq A α p + gradientSq A β p))) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_field_le B
  refine ⟨5 * (|C| + 1), by positivity, fun {κ U s t α β A p} hκ hs hx hp hα hβ j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC hs
  have h4 := h3 p hp 1 (by norm_num)
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h4
  exact abs_sum_fderiv_curvature_le hκ.le hs.isOpen h1 h2 hx hp
    (h4.1.trans (by linarith [le_abs_self C])) (h4.2.trans (by linarith [le_abs_self C])) hα hβ j

/-- **The Laplacian of the energy density** of a solution, where the field may vanish. -/
theorem le_flatLaplacian_density {B κ : ℝ} {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ}
    {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} (hκ : 0 ≤ κ) (hU : IsOpen U)
    (hc : ContDiffOn ℝ ∞ c U) (hw : ContDiffOn ℝ ∞ w U) (hx : IsSolutionOn κ c w U A α β)
    (hp : p ∈ U) (hB : ∀ n ≤ 1, ‖iteratedFDeriv ℝ n c p‖ ≤ B ∧ ‖iteratedFDeriv ℝ n w p‖ ≤ B)
    (hsz : IsSizedAt B κ A α β p) :
    2 * (∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p) -
        (160 * B ^ 2 + 64 * B) * κ * (gradientSq A α p + gradientSq A β p + 1) ≤
          flatLaplacian (fun q => gradientSq A α q + gradientSq A β q) p := by
  have hU' := hU.mem_nhds hp
  have hA := hx.contDiffOn_form.contDiffAt hU'
  have hα := hx.contDiffOn_first.contDiffAt hU'
  have hβ := hx.contDiffOn_second.contDiffAt hU'
  have hc' := (hc.contDiffAt hU').differentiableAt (by simp)
  have hw' := (hw.contDiffAt hU').differentiableAt (by simp)
  have hB1 := hB 1 le_rfl
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at hB1
  have hG1 (j : Fin 4) : ‖covariantDeriv A α p (axis j)‖ ≤ √(gradientSq A α p + gradientSq A β p) :=
    (norm_covariantDeriv_le j).trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (gradientSq_nonneg β)))
  have hG2 (j : Fin 4) : ‖covariantDeriv A β p (axis j)‖ ≤ √(gradientSq A α p + gradientSq A β p) :=
    (norm_covariantDeriv_le j).trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (gradientSq_nonneg α)))
  have hJ := abs_sum_fderiv_curvature_le hκ hU hc hw hx hp hB1.1 hB1.2 hsz.norm_fst_le
    hsz.norm_snd_le
  have hcB (n : ℕ) (hn : n ≤ 1) : ‖iteratedFDeriv ℝ n (fun q => -c q) p‖ ≤ B := by
    have h : iteratedFDeriv ℝ n (fun q => -c q) p = -iteratedFDeriv ℝ n c p :=
      iteratedFDeriv_neg_apply
    rw [h, norm_neg]
    exact (hB n hn).1
  have h1 (j : Fin 4) := norm_covariantDeriv_connectionLaplacian_add_le (A := A)
    (e := fun q => -c q) (z := fun q => conj (w q)) hα hβ hsz.norm_fst_le hsz.norm_snd_le hκ
    hc'.neg (conjCLE.differentiableAt.comp p hw') (fun n hn => hcB n hn)
    (fun n hn => (conjLIE.norm_iteratedFDeriv_comp_left w p n).trans_le (hB n hn).2)
    (hα.differentiableAt (by simp)) (hβ.differentiableAt (by simp)) hsz.norm_fst_le
    hsz.norm_snd_le (hG1 j) (hG2 j) (hJ j) (by
      filter_upwards [hU'] with q hq
      rw [connectionLaplacian_fst hx hU hq]
      push_cast
      ring)
  have h2 (j : Fin 4) := norm_covariantDeriv_connectionLaplacian_add_le (A := A) hα hβ
    hsz.norm_fst_le hsz.norm_snd_le hκ hc' hw' (fun n hn => (hB n hn).1) (fun n hn => (hB n hn).2)
    (hβ.differentiableAt (by simp)) (hα.differentiableAt (by simp)) hsz.norm_snd_le
    hsz.norm_fst_le (hG2 j) (hG1 j) (hJ j) (by
      filter_upwards [hU'] with q hq
      rw [connectionLaplacian_snd hx hU hq]
      push_cast
      ring)
  have h3 := le_flatLaplacian_gradientSq hU hx.contDiffOn_form hx.contDiffOn_first hp
    hsz.abs_curvature_le h1
  have h4 := le_flatLaplacian_gradientSq hU hx.contDiffOn_form hx.contDiffOn_second hp
    hsz.abs_curvature_le h2
  have h5 : 0 ≤ gradientSq A α p := gradientSq_nonneg α
  have h6 : 0 ≤ gradientSq A β p := gradientSq_nonneg β
  rw [flatLaplacian_add ((contDiffAt_gradientSq hA hα).of_le (by norm_cast))
    ((contDiffAt_gradientSq hA hβ).of_le (by norm_cast))]
  set G := gradientSq A α p + gradientSq A β p
  have hB' : 0 ≤ B := (norm_nonneg _).trans hsz.norm_fst_le
  have h7 : √G * √G = G := Real.mul_self_sqrt (by positivity)
  have h8 : √(gradientSq A α p) ≤ √G := Real.sqrt_le_sqrt (by linarith)
  have h9 : √(gradientSq A β p) ≤ √G := Real.sqrt_le_sqrt (by linarith)
  have h10 : (√G + 1) * (√(gradientSq A α p) + √(gradientSq A β p)) ≤ 4 * (G + 1) := by
    calc _ ≤ (√G + 1) * (√G + √G) := by gcongr
      _ ≤ _ := by linarith [sq_nonneg (√G - 1)]
  have h11 := mul_le_mul_of_nonneg_left h10
    (by positivity : 0 ≤ 4 * ((10 * B ^ 2 + 3 * B) * κ))
  have h12 : 0 ≤ 16 * B * κ := by positivity
  linarith

/-- **The Laplacian of the energy density** of a solution for the field of a vacuum. -/
theorem exists_le_flatLaplacian_density {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      0 < κ → IsVacuumOn B U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      p ∈ U → IsSizedAt B κ A α β p →
      2 * (∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
        ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p) -
          C * κ * (gradientSq A α p + gradientSq A β p + 1) ≤
            flatLaplacian (fun q => gradientSq A α q + gradientSq A β q) p := by
  obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_field_le B
  have hBD : 0 ≤ max B D := hB.trans (le_max_left B D)
  refine ⟨160 * max B D ^ 2 + 64 * max B D, by positivity,
    fun {κ U s t α β A p} hκ hs hx hp hsz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hD hs
  exact le_flatLaplacian_density (B := max B D) hκ.le hs.isOpen h1 h2 hx hp
    (fun n hn => (h3 p hp n (by lia)).imp (·.trans (le_max_right B D)) (·.trans (le_max_right B D)))
    ⟨hsz.norm_fst_le.trans (le_max_left B D), hsz.norm_snd_le.trans (le_max_left B D), fun i j =>
      (hsz.abs_curvature_le i j).trans (mul_le_mul_of_nonneg_right (le_max_left B D) hκ.le)⟩

/-- The derivatives of a sum of two densities. -/
theorem sum_add_sq_le {x y : Fin 4 → ℝ} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx : ∑ i, x i ^ 2 ≤ 4 * a * b) (hy : ∑ i, y i ^ 2 ≤ 4 * c * d) :
    ∑ i, (x i + y i) ^ 2 ≤ 4 * (a + c) * (b + d) := by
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

theorem IsVacuumOn.mono {D K : ℝ} {U : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ} (h : IsVacuumOn D U s t)
    (hK : D ≤ K) : IsVacuumOn K U s t where
  isOpen := h.isOpen
  contDiffOn_fst := h.contDiffOn_fst
  contDiffOn_snd := h.contDiffOn_snd
  one_le p hp := (h.one_le p hp).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  norm_iteratedFDeriv_le p hp n hn :=
    (h.norm_iteratedFDeriv_le p hp n hn).imp (·.trans hK) (·.trans hK)

/-- The derivative of a product of a function and a section. -/
theorem norm_covariantDeriv_mul_le {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {f η : ℂ × ℂ → ℂ} {p x : ℂ × ℂ}
    {a b c d : ℝ} (hf : DifferentiableAt ℝ f p) (hη : DifferentiableAt ℝ η p) (ha : ‖f p‖ ≤ a)
    (hb : ‖fderiv ℝ f p x‖ ≤ b) (hc : ‖η p‖ ≤ c) (hd : ‖covariantDeriv A η p x‖ ≤ d) :
    ‖covariantDeriv A (fun q => f q * η q) p x‖ ≤ b * c + a * d := by
  rw [covariantDeriv_mul hf hη, add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have ha' := (norm_nonneg _).trans ha
  have hb' := (norm_nonneg _).trans hb
  gcongr

theorem contDiffAt_flatLaplacian {s : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hs : ContDiffAt ℝ ∞ s p) :
    ContDiffAt ℝ ∞ (flatLaplacian s) p :=
  ContDiffAt.sum fun _ _ => ((((hs.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞)
    le_rfl).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

/-- The terms of first order in the Laplacian of a product are smooth. -/
theorem contDiffAt_remainder {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {s η : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p) (hs : ContDiffAt ℝ ∞ s p) :
    ContDiffAt ℝ ∞ (fun q => 2 * ∑ i, fderiv ℝ s q (axis i) * covariantDeriv A η q (axis i) +
      flatLaplacian s q * η q) p :=
  (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ((hs.fderiv_right le_rfl).clm_apply
    contDiffAt_const).mul (contDiffAt_covariantDeriv hA hη (axis i)))).add
      ((contDiffAt_flatLaplacian hs).mul hη)

/-- The derivative of the terms of first order in the Laplacian of a product. -/
theorem norm_covariantDeriv_remainder_le {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {s η : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    {B G H : ℝ} (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p) (hs : ContDiffAt ℝ ∞ s p)
    (hsB : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n s p‖ ≤ B) (hηB : ‖η p‖ ≤ B)
    (hG : ∀ i, ‖covariantDeriv A η p (axis i)‖ ≤ G)
    (hH : ∀ i j, ‖covariantDeriv A (fun q => covariantDeriv A η q (axis i)) p (axis j)‖ ≤ H)
    (j : Fin 4) : ‖covariantDeriv A (fun q => 2 * ∑ i, fderiv ℝ s q (axis i) *
      covariantDeriv A η q (axis i) + flatLaplacian s q * η q) p (axis j)‖ ≤
        4 * B * (3 * G + 2 * H + B) := by
  have h1 (i : Fin 4) : ContDiffAt ℝ ∞ (fun q => fderiv ℝ s q (axis i)) p :=
    (hs.fderiv_right le_rfl).clm_apply contDiffAt_const
  have h2 := contDiffAt_flatLaplacian hs
  have h3 (i : Fin 4) : DifferentiableAt ℝ
      (fun q => fderiv ℝ s q (axis i) * covariantDeriv A η q (axis i)) p :=
    ((h1 i).mul (contDiffAt_covariantDeriv hA hη (axis i))).differentiableAt (by simp)
  have h4 : ‖covariantDeriv A (fun q => ∑ i, fderiv ℝ s q (axis i) *
      covariantDeriv A η q (axis i)) p (axis j)‖ ≤ ∑ _i : Fin 4, (B * G + B * H) := by
    rw [covariantDeriv_sum _ fun i _ => h3 i]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_covariantDeriv_mul_le
      ((h1 i).differentiableAt (by simp))
      ((contDiffAt_covariantDeriv hA hη (axis i)).differentiableAt (by simp))
      (norm_fderiv_axis_le hsB i) (norm_fderiv_fderiv_axis_le hs hsB i j) (hG i) (hH i j))
  have h5 := norm_covariantDeriv_mul_le (A := A) (h2.differentiableAt (by simp))
    (hη.differentiableAt (by simp)) ((norm_flatLaplacian_le s p).trans
        (mul_le_mul_of_nonneg_left (hsB 2 (by simp)) (by simp)))
      (norm_fderiv_flatLaplacian_le hs hsB j) hηB (hG j)
  have h6 : DifferentiableAt ℝ (fun q => ∑ i, fderiv ℝ s q (axis i) *
      covariantDeriv A η q (axis i)) p := DifferentiableAt.fun_sum fun i _ => h3 i
  rw [covariantDeriv_add (h6.const_mul 2) ((h2.mul hη).differentiableAt (by simp)),
    covariantDeriv_mul (differentiableAt_const 2) h6]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4
  refine (norm_add_le _ _).trans ?_
  rw [fderiv_fun_const]
  simp only [Pi.zero_apply, zero_apply, zero_mul, add_zero, norm_mul, RCLike.norm_ofNat]
  linarith

/-- The equation of second order for the second part. -/
theorem connectionLaplacian_secondPart {B κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} (hs : IsVacuumOn B U s t)
    (hx : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β)
    (hp : p ∈ U) : connectionLaplacian A (secondPart s t α β) p =
      (κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 + (1 * ‖s p‖ ^ 2 + 1 * ‖t p‖ ^ 2)) : ℝ) * secondPart s t α β p +
        ((2 * ∑ i, fderiv ℝ s p (axis i) * covariantDeriv A β p (axis i) +
          flatLaplacian s p * β p) +
        (2 * ∑ i, fderiv ℝ (fun q => -t q) p (axis i) * covariantDeriv A α p (axis i) +
          flatLaplacian (fun q => -t q) p * α p)) := by
  have hU := hs.isOpen.mem_nhds hp
  have h1 : secondPart s t α β = fun q => s q * β q + -t q * α q := by
    funext q
    rw [secondPart, neg_mul, sub_eq_add_neg]
  have h2 := connectionLaplacian_mul_add_mul (hx.contDiffOn_form.contDiffAt hU)
    (hx.contDiffOn_second.contDiffAt hU) (hx.contDiffOn_first.contDiffAt hU)
    (hs.contDiffOn_fst.contDiffAt hU) (hs.contDiffOn_snd.contDiffAt hU).neg
  have h3 (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := (mul_conj' z).symm
  rw [h1, h2, connectionLaplacian_fst hx hs.isOpen hp, connectionLaplacian_snd hx hs.isOpen hp,
    Finset.sum_add_distrib]
  push_cast
  simp only [h3, map_mul, conj_conj]
  ring

private theorem le_and_sqrt_mul_le {B κ a G : ℝ} (hB : 1 ≤ B) (hκ : 1 ≤ κ) (ha : κ * a ^ 2 ≤ B)
    (hG : 0 ≤ G) (hGB : G ≤ B * κ) : a ≤ B ∧ √G * a ≤ B := by
  have hB0 : 0 ≤ B := by linarith
  constructor
  · have h1 : a ^ 2 ≤ κ * a ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hκ
    exact abs_le_of_sq_le_sq' ((h1.trans ha).trans (le_self_pow₀ hB two_ne_zero)) hB0 |>.2
  · refine abs_le_of_sq_le_sq' ?_ hB0 |>.2
    rw [mul_pow, Real.sq_sqrt hG]
    have h1 := mul_le_mul_of_nonneg_right hGB (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left ha hB0
    linarith

private theorem remainder_le {B K κ a d x y z : ℝ} (hB : 1 ≤ B) (hK : 0 ≤ K) (hκ : 1 ≤ κ)
    (haB : a ≤ B) (hd : 0 ≤ d) (hdy : d ≤ y) (hx : x ≤ B * κ) (hxa : x * a ≤ B)
    (hz : 0 ≤ z) : κ * (4 * B * (x + B) * a + 4 * B ^ 2 * d) +
      (4 * B * (3 * x + 2 * z + B) + 4 * B * (3 * x + 2 * z + B)) + κ * (K + 4 * (B * x)) * a ≤
        (64 * B ^ 3 + K * B) * (κ + κ * y + z) := by
  have hB0 : 0 ≤ B := by linarith
  have hy : 0 ≤ y := hd.trans hdy
  have hB2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have hB1 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
  have h1 : 4 * B * (x + B) * a + 4 * B ^ 2 * d ≤ 8 * B ^ 3 + 4 * B ^ 3 * y := by
    have k1 := mul_le_mul_of_nonneg_left hxa (by positivity : 0 ≤ 4 * B)
    have k2 := mul_le_mul_of_nonneg_left haB (by positivity : 0 ≤ 4 * B ^ 2)
    have k3 : 4 * B ^ 2 * d ≤ 4 * B ^ 3 * y := by gcongr
    linarith
  have h2 : (K + 4 * (B * x)) * a ≤ K * B + 4 * B ^ 3 := by
    have k1 := mul_le_mul_of_nonneg_left hxa (by positivity : 0 ≤ 4 * B)
    have k2 := mul_le_mul_of_nonneg_left haB hK
    linarith
  have h3 : 4 * B * (3 * x + 2 * z + B) ≤ 16 * B ^ 3 * κ + 8 * B ^ 3 * z := by
    have k1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 12 * B)
    have k2 := mul_le_mul_of_nonneg_right hB1 hz
    have k3 := mul_le_mul_of_nonneg_right hB2 (by linarith : 0 ≤ κ)
    have k4 : B ^ 2 ≤ B ^ 2 * κ := le_mul_of_one_le_right (by positivity) hκ
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ κ)
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ κ)
  have h6 : (64 * B ^ 3 + K * B) * (κ + κ * y + z) = κ * (8 * B ^ 3 + 4 * B ^ 3 * y) +
    (16 * B ^ 3 * κ + 8 * B ^ 3 * z + (16 * B ^ 3 * κ + 8 * B ^ 3 * z)) +
      κ * (K * B + 4 * B ^ 3) + (20 * B ^ 3 * κ + (60 * B ^ 3 + K * B) * (κ * y) +
        (48 * B ^ 3 + K * B) * z) := by ring
  have h7 : 0 ≤ 20 * B ^ 3 * κ + (60 * B ^ 3 + K * B) * (κ * y) + (48 * B ^ 3 + K * B) * z := by
    positivity
  linarith

/-- The derivative of the Laplacian of the second part of a solution. -/
theorem exists_norm_covariantDeriv_secondPart_le {B : ℝ} (hB : 1 ≤ B) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      1 ≤ κ → IsVacuumOn B U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      p ∈ U → IsSizedAt B κ A α β p → κ * ‖secondPart s t α β p‖ ^ 2 ≤ B →
      gradientSq A α p + gradientSq A β p ≤ B * κ → ∀ j,
      ‖covariantDeriv A (connectionLaplacian A (secondPart s t α β)) p (axis j) +
        I * (∑ i, fderiv ℝ (curvature A i j) p (axis i) : ℝ) * secondPart s t α β p‖ ≤
          M * (κ + κ * √(gradientSq A (secondPart s t α β) p) +
            √(∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
              ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p)) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨K, hK, hJ⟩ := exists_abs_sum_fderiv_curvature_le B
  refine ⟨64 * B ^ 3 + K * B, by positivity,
    fun {κ U s t α β A p} hκ hs hx hp hsz hv hGB j => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hU := hs.isOpen.mem_nhds hp
  have hA := hx.contDiffOn_form.contDiffAt hU
  have hα := hx.contDiffOn_first.contDiffAt hU
  have hβ := hx.contDiffOn_second.contDiffAt hU
  have hs' := hs.contDiffOn_fst.contDiffAt hU
  have ht' := hs.contDiffOn_snd.contDiffAt hU
  have hvs : ContDiffAt ℝ ∞ (secondPart s t α β) p := (hs'.mul hβ).sub (ht'.mul hα)
  have hsB : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n s p‖ ≤ B :=
    fun n hn => (hs.norm_iteratedFDeriv_le p hp n hn).1
  have htB : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n t p‖ ≤ B :=
    fun n hn => (hs.norm_iteratedFDeriv_le p hp n hn).2
  have htB' : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (fun q => -t q) p‖ ≤ B := fun n hn => by
    have h : iteratedFDeriv ℝ n (fun q => -t q) p = -iteratedFDeriv ℝ n t p :=
      iteratedFDeriv_neg_apply
    rw [h, norm_neg]
    exact htB n hn
  set v := secondPart s t α β
  set G := gradientSq A α p + gradientSq A β p
  set H := ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
    ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p
  have hG0 : 0 ≤ G := add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)
  have hH1 (η : ℂ × ℂ → ℂ) : 0 ≤ ∑ j, gradientSq A (fun q => covariantDeriv A η q (axis j)) p :=
    Finset.sum_nonneg fun j _ => gradientSq_nonneg _
  have hHi {η : ℂ × ℂ → ℂ} (h : ∑ j, gradientSq A (fun q => covariantDeriv A η q (axis j)) p ≤ H)
      (i j : Fin 4) : ‖covariantDeriv A (fun q => covariantDeriv A η q (axis i)) p (axis j)‖ ≤ √H :=
    (norm_covariantDeriv_le j).trans (Real.sqrt_le_sqrt ((Finset.single_le_sum
      (f := fun i => gradientSq A (fun q => covariantDeriv A η q (axis i)) p)
        (fun _ _ => gradientSq_nonneg _) (Finset.mem_univ i)).trans h))
  have hG1 (j : Fin 4) : ‖covariantDeriv A α p (axis j)‖ ≤ √G :=
    (norm_covariantDeriv_le j).trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (gradientSq_nonneg β)))
  have hG2 (j : Fin 4) : ‖covariantDeriv A β p (axis j)‖ ≤ √G :=
    (norm_covariantDeriv_le j).trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (gradientSq_nonneg α)))
  obtain ⟨hvB, hGv⟩ := le_and_sqrt_mul_le hB hκ hv hG0 hGB
  have hGκ : √G ≤ B * κ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hGB.trans (le_self_pow₀ ?_ two_ne_zero)⟩
    exact one_le_mul_of_one_le_of_one_le hB hκ
  have h1 := eventually_of_mem hU fun q hq => connectionLaplacian_secondPart hs hx hq
  have h2 := norm_covariantDeriv_lengths_mul_le (A := A) (κ := κ) (a := 1) (b := 1) hα hβ hs' ht'
    hsB htB hsz.norm_fst_le hsz.norm_snd_le hκ0.le (by simp) (by simp)
    (hvs.differentiableAt (by simp)) j
  have h3 := norm_covariantDeriv_remainder_le hA hβ hs' hsB hsz.norm_snd_le hG2
    (hHi (le_add_of_nonneg_left (hH1 α))) j
  have h4 := norm_covariantDeriv_remainder_le hA hα ht'.neg htB' hsz.norm_fst_le hG1
    (hHi (le_add_of_nonneg_right (hH1 β))) j
  have h5 : ‖I * (∑ i, fderiv ℝ (curvature A i j) p (axis i) : ℝ) * v p‖ ≤
      κ * (K + 4 * (B * √G)) * ‖v p‖ := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (hJ hκ0 hs hx hp hsz.norm_fst_le hsz.norm_snd_le j)
      (norm_nonneg _)
  have hn {γ : ℂ × ℂ → ℂ} (h : ContDiffAt ℝ ∞ γ p) : ContDiffAt ℝ ∞ (fun q => ‖γ q‖ ^ 2) p :=
    h.norm_sq ℝ
  have h6 : ContDiffAt ℝ ∞ (fun q => ((κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2 +
      (1 * ‖s q‖ ^ 2 + 1 * ‖t q‖ ^ 2)) : ℝ) : ℂ) * v q) p :=
    (ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul (((hn hα).add (hn hβ)).add
      ((contDiffAt_const.mul (hn hs')).add (contDiffAt_const.mul (hn ht')))))).mul hvs
  have h7 := contDiffAt_remainder hA hβ hs'
  have h8 := contDiffAt_remainder hA hα ht'.neg
  rw [covariantDeriv_congr h1, covariantDeriv_add (h6.differentiableAt (by simp))
    ((h7.add h8).differentiableAt (by simp)), covariantDeriv_add (h7.differentiableAt (by simp))
      (h8.differentiableAt (by simp))]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h2
    ((norm_add_le _ _).trans (add_le_add h3 h4)))) h5).trans (remainder_le hB hK.le hκ
      hvB (norm_nonneg _) (norm_covariantDeriv_le j) hGκ hGv (Real.sqrt_nonneg _)))

/-- **The Laplacian of the density of the second part** of a solution. -/
theorem exists_le_flatLaplacian_gradientSq_secondPart {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      1 ≤ κ → IsVacuumOn B U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      p ∈ U → IsSizedAt B κ A α β p → κ * ‖secondPart s t α β p‖ ^ 2 ≤ B →
      gradientSq A α p + gradientSq A β p ≤ B * κ →
      2 * ∑ j, gradientSq A (fun q => covariantDeriv A (secondPart s t α β) q (axis j)) p -
        (∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
          ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p) / κ -
          C * κ * (gradientSq A (secondPart s t α β) p + 1) ≤
            flatLaplacian (gradientSq A (secondPart s t α β)) p := by
  obtain ⟨M, hM, hN⟩ := exists_norm_covariantDeriv_secondPart_le hB
  refine ⟨16 * B + 8 * M + 4 * M ^ 2, by positivity,
    fun {κ U s t α β A p} hκ hs hx hp hsz hv hGB => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hU := hs.isOpen.mem_nhds hp
  have hvs : ContDiffAt ℝ ∞ (secondPart s t α β) p :=
    ((hs.contDiffOn_fst.contDiffAt hU).mul (hx.contDiffOn_second.contDiffAt hU)).sub
      ((hs.contDiffOn_snd.contDiffAt hU).mul (hx.contDiffOn_first.contDiffAt hU))
  have h1 := le_flatLaplacian_gradientSq hs.isOpen hx.contDiffOn_form (hs.contDiffOn_secondPart hx)
    hp hsz.abs_curvature_le (hN hκ hs hx hp hsz hv hGB)
  have hg0 : 0 ≤ gradientSq A (secondPart s t α β) p := gradientSq_nonneg _
  have hH0 : 0 ≤ ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p :=
    add_nonneg (Finset.sum_nonneg fun j _ => gradientSq_nonneg _)
      (Finset.sum_nonneg fun j _ => gradientSq_nonneg _)
  set g := gradientSq A (secondPart s t α β) p
  set H := ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
    ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p
  have h2 : 4 * M * (√H * √g) ≤ H / κ + 4 * M ^ 2 * κ * g := by
    rw [div_add' _ _ _ hκ0.ne', le_div_iff₀ hκ0]
    have h3 := sq_nonneg (√H - 2 * M * κ * √g)
    have h4 : (√H - 2 * M * κ * √g) ^ 2 =
      √H ^ 2 - 4 * M * (√H * √g) * κ + 4 * M ^ 2 * κ * κ * √g ^ 2 := by ring
    rw [Real.sq_sqrt hH0, Real.sq_sqrt hg0] at h4
    linarith
  have h3 : √g * √g = g := Real.mul_self_sqrt hg0
  have h4 : 2 * √g ≤ g + 1 := by linarith [sq_nonneg (√g - 1)]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ M * κ)
  have h6 : 0 ≤ M * κ := by positivity
  have h7 : 0 ≤ M ^ 2 * κ := by positivity
  have h8 : 0 ≤ B * κ := by positivity
  have h9 : 4 * (M * (κ + κ * √g + √H)) * √g =
    4 * (M * κ) * √g + 4 * (M * κ) * (√g * √g) + 4 * M * (√H * √g) := by ring
  rw [h9, h3] at h1
  have h10 : 0 ≤ M * κ * g := by positivity
  linarith

/-- The derivative of the energy density. -/
theorem sum_fderiv_density_sq_le {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hA : ContDiffAt ℝ ∞ A p) (hα : ContDiffAt ℝ ∞ α p) (hβ : ContDiffAt ℝ ∞ β p) :
    ∑ i, fderiv ℝ (fun q => gradientSq A α q + gradientSq A β q) p (axis i) ^ 2 ≤
      4 * (gradientSq A α p + gradientSq A β p) *
        (∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) p +
          ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) p) := by
  rw [fderiv_fun_add ((contDiffAt_gradientSq hA hα).differentiableAt (by simp))
    ((contDiffAt_gradientSq hA hβ).differentiableAt (by simp))]
  exact sum_add_sq_le (gradientSq_nonneg α)
    (Finset.sum_nonneg fun j _ => gradientSq_nonneg _) (gradientSq_nonneg β)
    (Finset.sum_nonneg fun j _ => gradientSq_nonneg _) (sum_fderiv_gradientSq_sq_le hA hα)
    (sum_fderiv_gradientSq_sq_le hA hβ)

/-- The Laplacian of the square of the length of the second part. -/
theorem exists_le_flatLaplacian_norm_secondPart_sq {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      1 ≤ κ → IsVacuumOn B U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      p ∈ U → IsSizedAt B κ A α β p → κ * ‖secondPart s t α β p‖ ^ 2 ≤ B →
      gradientSq A α p + gradientSq A β p ≤ B * κ →
      2 * gradientSq A (secondPart s t α β) p - C ≤
        flatLaplacian (fun q => ‖secondPart s t α β q‖ ^ 2) p := by
  obtain ⟨K, hK, h1⟩ := exists_norm_connectionLaplacian_sub_le B
  have hB0 : 0 ≤ B := by linarith
  refine ⟨2 * (K * (B + 2 * B ^ 2)), by positivity,
    fun {κ U s t α β A p} hκ hs hx hp hsz hv hGB => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hU := hs.isOpen.mem_nhds hp
  have hvs : ContDiffAt ℝ ∞ (secondPart s t α β) p :=
    ((hs.contDiffOn_fst.contDiffAt hU).mul (hx.contDiffOn_second.contDiffAt hU)).sub
      ((hs.contDiffOn_snd.contDiffAt hU).mul (hx.contDiffOn_first.contDiffAt hU))
  have h2 := (h1 hs hx p hp).1
  rw [flatLaplacian_norm_sq (hx.contDiffOn_form.contDiffAt hU) hvs]
  obtain ⟨hvB, hGv⟩ := le_and_sqrt_mul_le hB hκ hv
    (add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)) hGB
  set v := secondPart s t α β
  set G := gradientSq A α p + gradientSq A β p
  set a := κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 + ‖s p‖ ^ 2 + ‖t p‖ ^ 2)
  have h3 : √(‖α p‖ ^ 2 + ‖β p‖ ^ 2) ≤ 2 * B := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [pow_le_pow_left₀ (norm_nonneg _) hsz.norm_fst_le 2,
      pow_le_pow_left₀ (norm_nonneg _) hsz.norm_snd_le 2, sq_nonneg B]
  have h4 : ‖v p‖ * √(‖α p‖ ^ 2 + ‖β p‖ ^ 2) ≤ B * (2 * B) := by gcongr
  have h5 : (conj (v p) * connectionLaplacian A v p).re = a * ‖v p‖ ^ 2 +
      (conj (v p) * (connectionLaplacian A v p - a * v p)).re := by
    have h6 : conj (v p) * (a * v p) = ((a * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, conj_mul']
      push_cast
      rfl
    rw [mul_sub, sub_re, h6, ofReal_re]
    ring
  rw [← ofReal_mul] at h2
  have h6 : |(conj (v p) * (connectionLaplacian A v p - a * v p)).re| ≤
      K * (‖v p‖ * √G + ‖v p‖ * √(‖α p‖ ^ 2 + ‖β p‖ ^ 2)) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring)
  have h7 := mul_le_mul_of_nonneg_left (add_le_add hGv h4) hK.le
  have h8 : 0 ≤ a * ‖v p‖ ^ 2 := by positivity
  rw [mul_comm ‖v p‖ √G] at h6
  linarith [(abs_le.1 h6).1]

end Solutions

end SeibergWitten.MovingField

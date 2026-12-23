/-
Laplacians of the sections of a line bundle, and the equations of second order for solutions.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FlatLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.VacuumFunction
import Canon.Lemmas.SeibergWitten.ZeroLine.MixedPart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bochner's formula

We compute the Laplacians of the squares of the lengths of a section of a line bundle on `ℂ × ℂ` and
of its derivative. For solutions of the Seiberg-Witten equations this gives the Laplacian of the
difference of the squares of the lengths of the vacuum and the spinor.

## Main results

* `SeibergWitten.MovingField.flatLaplacian_norm_sq`: the square of the length of a section.
* `SeibergWitten.MovingField.flatLaplacian_gradientSq`: **Bochner's formula** for the derivative.
* `SeibergWitten.MovingField.connectionLaplacian_fst`,
  `SeibergWitten.MovingField.connectionLaplacian_snd`: the equations of second order.
* `SeibergWitten.MovingField.flatLaplacian_defect`: the Laplacian of the defect.
* `SeibergWitten.MovingField.exists_norm_connectionLaplacian_sub_le`: the equations for the parts of
  the spinor along the vacuum and across it.
-/

open Complex EmbeddedContact Filter SeibergWitten.ZeroLine Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

section Sections

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η θ u v x y : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

theorem contDiffAt_covariantDeriv (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p) (z : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (fun q => covariantDeriv A η q z) p :=
  ((hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    ((contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p
      (hA.clm_apply contDiffAt_const))).mul hη)

theorem covariantDeriv_congr (h : η =ᶠ[𝓝 p] θ) (z : ℂ × ℂ) :
    covariantDeriv A η p z = covariantDeriv A θ p z := by
  simp only [covariantDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem connectionLaplacian_congr (h : η =ᶠ[𝓝 p] θ) :
    connectionLaplacian A η p = connectionLaplacian A θ p :=
  Finset.sum_congr rfl fun _ _ => covariantDeriv_congr
    (h.eventuallyEq_nhds.mono fun _ hq => covariantDeriv_congr hq _) _

theorem covariantDeriv_add (hη : DifferentiableAt ℝ η p) (hθ : DifferentiableAt ℝ θ p)
    (z : ℂ × ℂ) : covariantDeriv A (fun q => η q + θ q) p z =
      covariantDeriv A η p z + covariantDeriv A θ p z := by
  simpa using covariantDeriv_add_const_mul (A := A) hη hθ 1 z

theorem covariantDeriv_sum {ι : Type*} (s : Finset ι) {η : ι → ℂ × ℂ → ℂ}
    (hη : ∀ i ∈ s, DifferentiableAt ℝ (η i) p) (z : ℂ × ℂ) :
    covariantDeriv A (fun q => ∑ i ∈ s, η i q) p z = ∑ i ∈ s, covariantDeriv A (η i) p z := by
  simp only [covariantDeriv, fderiv_fun_sum hη, sum_apply, Finset.sum_add_distrib, Finset.mul_sum]

/-- The derivative of the product of a function and a section. -/
theorem covariantDeriv_mul (hx : DifferentiableAt ℝ x p) (hη : DifferentiableAt ℝ η p)
    (z : ℂ × ℂ) : covariantDeriv A (fun q => x q * η q) p z =
      x p * covariantDeriv A η p z + fderiv ℝ x p z * η p := by
  rw [covariantDeriv, covariantDeriv, fderiv_fun_mul hx hη]
  simp
  ring

/-- The derivative of the product of two sections. -/
theorem fderiv_re_conj_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (z : ℂ × ℂ) : fderiv ℝ (fun q => (conj (u q) * v q).re) p z =
      (conj (covariantDeriv A u p z) * v p + conj (u p) * covariantDeriv A v p z).re := by
  have h1 : HasFDerivAt (fun q => conj (u q)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u p)) p :=
    conjCLE.hasFDerivAt.comp p hu.hasFDerivAt
  have h2 : HasFDerivAt (fun q => (conj (u q) * v q).re) _ p :=
    reCLM.hasFDerivAt.comp p (h1.mul hv.hasFDerivAt)
  rw [h2.fderiv]
  simp [covariantDeriv]
  ring

theorem norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
  rw [conj_mul', ← ofReal_pow, ofReal_re]

/-- The derivative of the square of the length of a section. -/
theorem fderiv_norm_sq (hη : DifferentiableAt ℝ η p) (z : ℂ × ℂ) :
    fderiv ℝ (fun q => ‖η q‖ ^ 2) p z = 2 * (conj (η p) * covariantDeriv A η p z).re := by
  simp only [norm_sq_eq_re, fderiv_re_conj_mul (A := A) hη hη, add_re]
  have h : (conj (covariantDeriv A η p z) * η p).re = (conj (η p) * covariantDeriv A η p z).re := by
    rw [← conj_re]
    simp [mul_comm]
  rw [h, two_mul]

/-- **The Laplacian of the square of the length** of a section. -/
theorem flatLaplacian_norm_sq (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p) :
    flatLaplacian (fun q => ‖η q‖ ^ 2) p =
      2 * gradientSq A η p + 2 * (conj (η p) * connectionLaplacian A η p).re := by
  have h0 : ContDiffAt ℝ 2 (fun q => ‖η q‖ ^ 2) p :=
    ContDiffAt.norm_sq ℝ (hη.of_le (WithTop.coe_le_coe.2 le_top))
  have h1 (z : ℂ × ℂ) : (fun q => fderiv ℝ (fun q => ‖η q‖ ^ 2) q z) =ᶠ[𝓝 p]
      fun q => 2 * (conj (η q) * covariantDeriv A η q z).re := by
    filter_upwards [eventually_differentiableAt (hη.of_le (WithTop.coe_le_coe.2 le_top))] with q hq
      using fderiv_norm_sq hq z
  have hd := fun z => (contDiffAt_covariantDeriv hA hη z).differentiableAt (by simp)
  have hη' := hη.differentiableAt (by simp)
  have h2 (z : ℂ × ℂ) : DifferentiableAt ℝ (fun q => (conj (η q) * covariantDeriv A η q z).re) p :=
    reCLM.differentiableAt.comp p ((conjCLE.differentiableAt.comp p hη').mul (hd z))
  simp only [flatLaplacian, ← fderiv_fderiv_apply h0, (h1 _).fderiv_eq, fderiv_const_mul (h2 _),
    smul_apply, fderiv_re_conj_mul (A := A) hη' (hd _), ← norm_sq_eq_re, add_re,
    smul_eq_mul, gradientSq, connectionLaplacian, Finset.mul_sum, re_sum, mul_add,
    Finset.sum_add_distrib]

/-- The Laplacian of the product of a function and a section. -/
theorem connectionLaplacian_mul (hA : ContDiffAt ℝ ∞ A p) (hx : ContDiffAt ℝ ∞ x p)
    (hη : ContDiffAt ℝ ∞ η p) : connectionLaplacian A (fun q => x q * η q) p =
      x p * connectionLaplacian A η p +
        2 * ∑ i, fderiv ℝ x p (axis i) * covariantDeriv A η p (axis i) +
          flatLaplacian x p * η p := by
  have hx2 : ContDiffAt ℝ 2 x p := hx.of_le (WithTop.coe_le_coe.2 le_top)
  have hd := fun z => (contDiffAt_covariantDeriv hA hη z).differentiableAt (by simp)
  have hx' := fun z => (hasFDerivAt_fderiv_apply hx2 z).differentiableAt
  have hx1 := hx.differentiableAt (by simp)
  have hη1 := hη.differentiableAt (by simp)
  have h1 (z : ℂ × ℂ) : (fun q => covariantDeriv A (fun q => x q * η q) q z) =ᶠ[𝓝 p]
      fun q => x q * covariantDeriv A η q z + fderiv ℝ x q z * η q := by
    filter_upwards [eventually_differentiableAt hx2, eventually_differentiableAt
      (hη.of_le (WithTop.coe_le_coe.2 le_top))] with q hq hq' using covariantDeriv_mul hq hq' z
  have h2 (z : ℂ × ℂ) : covariantDeriv A (fun q => covariantDeriv A (fun q => x q * η q) q z) p z =
      x p * covariantDeriv A (fun q => covariantDeriv A η q z) p z +
        2 * (fderiv ℝ x p z * covariantDeriv A η p z) + fderiv ℝ (fderiv ℝ x) p z z * η p := by
    rw [covariantDeriv_congr (h1 z), covariantDeriv_add (hx1.fun_mul (hd z)) ((hx' z).fun_mul hη1),
      covariantDeriv_mul hx1 (hd z), covariantDeriv_mul (hx' z) hη1, fderiv_fderiv_apply hx2]
    ring
  simp only [connectionLaplacian, flatLaplacian, h2, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]

theorem connectionLaplacian_add (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (hθ : ContDiffAt ℝ ∞ θ p) : connectionLaplacian A (fun q => η q + θ q) p =
      connectionLaplacian A η p + connectionLaplacian A θ p := by
  have h1 (z : ℂ × ℂ) : (fun q => covariantDeriv A (fun q => η q + θ q) q z) =ᶠ[𝓝 p]
      fun q => covariantDeriv A η q z + covariantDeriv A θ q z := by
    filter_upwards [eventually_differentiableAt (hη.of_le (WithTop.coe_le_coe.2 le_top)),
      eventually_differentiableAt (hθ.of_le (WithTop.coe_le_coe.2 le_top))] with q hq hq'
        using covariantDeriv_add hq hq' z
  have hd {η : ℂ × ℂ → ℂ} (hη : ContDiffAt ℝ ∞ η p) (z : ℂ × ℂ) :=
    (contDiffAt_covariantDeriv hA hη z).differentiableAt (by simp)
  simp only [connectionLaplacian, covariantDeriv_congr (h1 _), covariantDeriv_add (hd hη _)
    (hd hθ _), Finset.sum_add_distrib]

/-- The Laplacian of a combination of two sections. -/
theorem connectionLaplacian_mul_add_mul (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (hθ : ContDiffAt ℝ ∞ θ p) (hx : ContDiffAt ℝ ∞ x p) (hy : ContDiffAt ℝ ∞ y p) :
    connectionLaplacian A (fun q => x q * η q + y q * θ q) p =
      x p * connectionLaplacian A η p + y p * connectionLaplacian A θ p +
        2 * ∑ i, (fderiv ℝ x p (axis i) * covariantDeriv A η p (axis i) +
          fderiv ℝ y p (axis i) * covariantDeriv A θ p (axis i)) +
        flatLaplacian x p * η p + flatLaplacian y p * θ p := by
  rw [connectionLaplacian_add hA (hx.mul hη) (hy.mul hθ), connectionLaplacian_mul hA hx hη,
    connectionLaplacian_mul hA hy hθ, Finset.sum_add_distrib]
  ring

theorem norm_axis (i : Fin 4) : ‖axis i‖ = 1 := by
  fin_cases i <;> simp [axis, Prod.norm_def]

/-- The Laplacian of a combination of two sections, up to terms of lower order. -/
theorem norm_connectionLaplacian_sub_le (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (hθ : ContDiffAt ℝ ∞ θ p) (hx : ContDiffAt ℝ ∞ x p) (hy : ContDiffAt ℝ ∞ y p) {C : ℝ}
    (hC : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n x p‖ ≤ C ∧ ‖iteratedFDeriv ℝ n y p‖ ≤ C) :
    ‖connectionLaplacian A (fun q => x q * η q + y q * θ q) p -
      (x p * connectionLaplacian A η p + y p * connectionLaplacian A θ p)‖ ≤
        16 * C * (√(gradientSq A η p + gradientSq A θ p) + √(‖η p‖ ^ 2 + ‖θ p‖ ^ 2)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num)).1
  have h1 {x : ℂ × ℂ → ℂ} (hx : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n x p‖ ≤ C) (i : Fin 4) :
      ‖fderiv ℝ x p (axis i)‖ ≤ C := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_axis, mul_one, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ x),
      norm_iteratedFDeriv_fderiv]
    exact hx 1 (by norm_num)
  have h2 {x : ℂ × ℂ → ℂ} (hx : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n x p‖ ≤ C) :
      ‖flatLaplacian x p‖ ≤ 4 * C := by
    refine (norm_sum_le_of_le _ (n := fun _ => C) fun i _ => ?_).trans_eq (by simp)
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    rw [norm_axis, mul_one, mul_one, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)
      (f := fderiv ℝ (fderiv ℝ x)), norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hx 2 le_rfl
  have hx' := fun n hn => (hC n hn).1
  have hy' := fun n hn => (hC n hn).2
  set G := √(gradientSq A η p + gradientSq A θ p)
  set N := √(‖η p‖ ^ 2 + ‖θ p‖ ^ 2)
  have h0 (η : ℂ × ℂ → ℂ) : 0 ≤ gradientSq A η p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 (η : ℂ × ℂ → ℂ) (i : Fin 4) : ‖covariantDeriv A η p (axis i)‖ ^ 2 ≤ gradientSq A η p :=
    Finset.single_le_sum (f := fun i => ‖covariantDeriv A η p (axis i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 (i : Fin 4) : ‖covariantDeriv A η p (axis i)‖ ≤ G :=
    Real.le_sqrt_of_sq_le ((h3 η i).trans (le_add_of_nonneg_right (h0 θ)))
  have h5 (i : Fin 4) : ‖covariantDeriv A θ p (axis i)‖ ≤ G :=
    Real.le_sqrt_of_sq_le ((h3 θ i).trans (le_add_of_nonneg_left (h0 η)))
  have h6 : ‖η p‖ ≤ N := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h7 : ‖θ p‖ ≤ N := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have h8 : ‖∑ i, (fderiv ℝ x p (axis i) * covariantDeriv A η p (axis i) +
      fderiv ℝ y p (axis i) * covariantDeriv A θ p (axis i))‖ ≤ 8 * (C * G) := by
    refine (norm_sum_le_of_le _ (n := fun _ => C * G + C * G) fun i _ => ?_).trans_eq
      (by simp; ring)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (h1 hx' i) (h4 i) (norm_nonneg _) hC0
    · exact mul_le_mul (h1 hy' i) (h5 i) (norm_nonneg _) hC0
  have h9 : ‖flatLaplacian x p * η p‖ ≤ 4 * C * N := by
    rw [norm_mul]
    exact mul_le_mul (h2 hx') h6 (norm_nonneg _) (by positivity)
  have h10 : ‖flatLaplacian y p * θ p‖ ≤ 4 * C * N := by
    rw [norm_mul]
    exact mul_le_mul (h2 hy') h7 (norm_nonneg _) (by positivity)
  rw [connectionLaplacian_mul_add_mul hA hη hθ hx hy, add_assoc, add_assoc, add_sub_cancel_left,
    ← add_assoc]
  refine (norm_add₃_le ..).trans ?_
  rw [norm_mul, Complex.norm_two]
  have h11 : 0 ≤ C * N := mul_nonneg hC0 (Real.sqrt_nonneg _)
  linarith

variable {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hη : ContDiffOn ℝ ∞ η U)
  (hp : p ∈ U)

include hU hA hη hp

/-- The derivatives along the axes commute with the Laplacian up to the curvature. -/
theorem connectionLaplacian_covariantDeriv (j : Fin 4) :
    connectionLaplacian A (fun q => covariantDeriv A η q (axis j)) p =
      covariantDeriv A (connectionLaplacian A η) p (axis j) +
        I * (∑ i, fderiv ℝ (curvature A i j) p (axis i) : ℝ) * η p +
          2 * I * ∑ i, curvature A i j p * covariantDeriv A η p (axis i) := by
  have hn := hU.mem_nhds hp
  have hAp := hA.contDiffAt hn
  have hηp := hη.contDiffAt hn
  have hd := fun z => (contDiffAt_covariantDeriv hAp hηp z)
  have hF (i : Fin 4) : ContDiffAt ℝ ∞ (curvature A i j) p :=
    (((hAp.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).sub (((hAp.fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const)
  have hF' (i : Fin 4) : DifferentiableAt ℝ (fun q => (I * curvature A i j q : ℂ)) p :=
    (ofRealCLM.differentiableAt.comp p ((hF i).differentiableAt (by simp))).const_mul I
  have h1 (i : Fin 4) :
      covariantDeriv A (fun q => covariantDeriv A (fun q => covariantDeriv A η q (axis j)) q
        (axis i)) p (axis i) =
      covariantDeriv A (fun q => covariantDeriv A (fun q => covariantDeriv A η q (axis i)) q
        (axis i)) p (axis j) + I * fderiv ℝ (curvature A i j) p (axis i) * η p +
          2 * I * (curvature A i j p * covariantDeriv A η p (axis i)) := by
    have h2 : (fun q => covariantDeriv A (fun q => covariantDeriv A η q (axis j)) q (axis i))
        =ᶠ[𝓝 p] fun q => covariantDeriv A (fun q => covariantDeriv A η q (axis i)) q (axis j) +
          I * curvature A i j q * η q := by
      filter_upwards [hn] with q hq
      have := covariantDeriv_covariantDeriv_sub (hA.contDiffAt (hU.mem_nhds hq))
        (hη.contDiffAt (hU.mem_nhds hq)) (axis i) (axis j)
      rw [curvature, ← this]
      ring
    have h3 := covariantDeriv_covariantDeriv_sub hAp (hd (axis i)) (axis i) (axis j)
    rw [covariantDeriv_congr h2, covariantDeriv_add
      ((contDiffAt_covariantDeriv hAp (hd _) _).differentiableAt (by simp))
        ((hF' i).fun_mul (hηp.differentiableAt (by simp))), covariantDeriv_mul (hF' i)
          (hηp.differentiableAt (by simp)), sub_eq_iff_eq_add.1 h3]
    have h4 : fderiv ℝ (fun q => (I * curvature A i j q : ℂ)) p (axis i) =
        I * fderiv ℝ (curvature A i j) p (axis i) := by
      have h5 : HasFDerivAt (fun q => (I * curvature A i j q : ℂ)) _ p :=
        (ofRealCLM.hasFDerivAt.comp p ((hF i).differentiableAt (by simp)).hasFDerivAt).const_mul I
      rw [h5.fderiv]
      simp
    rw [h4, curvature]
    ring
  have h2 : connectionLaplacian A η = fun q => ∑ i,
      covariantDeriv A (fun q => covariantDeriv A η q (axis i)) q (axis i) := rfl
  rw [h2, covariantDeriv_sum _ fun i _ =>
    (contDiffAt_covariantDeriv hAp (hd _) _).differentiableAt (by simp)]
  simp only [connectionLaplacian, h1, Finset.sum_add_distrib, Finset.mul_sum, ofReal_sum,
    Finset.sum_mul]

/-- **Bochner's formula** for the derivative of a section. -/
theorem flatLaplacian_gradientSq : flatLaplacian (gradientSq A η) p =
    2 * ∑ j, gradientSq A (fun q => covariantDeriv A η q (axis j)) p +
      2 * ∑ j, (conj (covariantDeriv A η p (axis j)) *
        (covariantDeriv A (connectionLaplacian A η) p (axis j) +
          I * (∑ i, fderiv ℝ (curvature A i j) p (axis i) : ℝ) * η p +
          2 * I * ∑ i, curvature A i j p * covariantDeriv A η p (axis i))).re := by
  have hn := hU.mem_nhds hp
  have hAp := hA.contDiffAt hn
  have hηp := hη.contDiffAt hn
  have h1 : gradientSq A η = fun q => ∑ i, ‖covariantDeriv A η q (axis i)‖ ^ 2 := rfl
  rw [h1, flatLaplacian_sum _ fun i _ => ContDiffAt.norm_sq ℝ
    ((contDiffAt_covariantDeriv hAp hηp _).of_le (WithTop.coe_le_coe.2 le_top))]
  simp only [flatLaplacian_norm_sq hAp (contDiffAt_covariantDeriv hAp hηp _),
    connectionLaplacian_covariantDeriv hU hA hη hp, Finset.sum_add_distrib, Finset.mul_sum]

end Sections

section Solutions

variable {κ D : ℝ} {c : ℂ × ℂ → ℝ} {w s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- The Laplacian of a section in terms of the operators `D x ± i D (i x)`. -/
theorem connectionLaplacian_eq (hA : ContDiffAt ℝ ∞ A p) {η : ℂ × ℂ → ℂ} (hη : ContDiffAt ℝ ∞ η p) :
    connectionLaplacian A η p = delAlong A (dbarAlong A η (1, 0)) (1, 0) p +
      delAlong A (dbarAlong A η (0, 1)) (0, 1) p + (connectionCurvature A p (1, 0) (I, 0) +
        connectionCurvature A p (0, 1) (0, I) : ℝ) * η p ∧
    connectionLaplacian A η p = dbarAlong A (delAlong A η (1, 0)) (1, 0) p +
      dbarAlong A (delAlong A η (0, 1)) (0, 1) p - (connectionCurvature A p (1, 0) (I, 0) +
        connectionCurvature A p (0, 1) (0, I) : ℝ) * η p := by
  have hd := fun z => (contDiffAt_covariantDeriv hA hη z).differentiableAt (by simp)
  have h1 : ∀ z x, covariantDeriv A (dbarAlong A η z) p x = _ := fun z =>
    covariantDeriv_add_const_mul (hd z) (hd (I • z)) I
  have h0 : ∀ z, delAlong A η z = fun q =>
      covariantDeriv A η q z + -I * covariantDeriv A η q (I • z) :=
    fun z => funext fun q => by rw [delAlong, sub_eq_add_neg, neg_mul]
  have h2 : ∀ z x, covariantDeriv A (delAlong A η z) p x = _ := fun z x => by
    rw [h0, covariantDeriv_add_const_mul (hd z) (hd (I • z))]
  have h3 := covariantDeriv_covariantDeriv_sub hA hη
  have h4 := h3 (1, 0) (I, 0)
  have h5 := h3 (0, 1) (0, I)
  simp only [connectionLaplacian, Fin.sum_univ_four, axis, delAlong.eq_def A (dbarAlong A η _),
    dbarAlong.eq_def A (delAlong A η _), h1, h2, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    ofReal_add, Matrix.cons_val]
  constructor
  · linear_combination -I * h4 - I * h5 +
      (covariantDeriv A (fun q => covariantDeriv A η q (I, 0)) p (I, 0) +
        covariantDeriv A (fun q => covariantDeriv A η q (0, I)) p (0, I) -
        (connectionCurvature A p (1, 0) (I, 0) + connectionCurvature A p (0, 1) (0, I)) * η p) *
      I_sq
  · linear_combination I * h4 + I * h5 +
      (covariantDeriv A (fun q => covariantDeriv A η q (I, 0)) p (I, 0) +
        covariantDeriv A (fun q => covariantDeriv A η q (0, I)) p (0, I) +
        (connectionCurvature A p (1, 0) (I, 0) + connectionCurvature A p (0, 1) (0, I)) * η p) *
      I_sq

/-- The square of the length of a complex number. -/
private theorem conj_mul_self (z : ℂ) : conj z * z = (‖z‖ ^ 2 : ℝ) := by
  rw [conj_mul', ofReal_pow]

/-- **The equation of second order** for the first part of a solution. -/
theorem connectionLaplacian_fst (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U) (hp : p ∈ U) :
    connectionLaplacian A α p =
      κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2 - c p : ℝ) * α p - 2 * conj (w p) * β p) := by
  have hn := hU.mem_nhds hp
  have h1 : dbarAlong A α (1, 0) =ᶠ[𝓝 p] delAlong A β (0, 1) := by
    filter_upwards [hn] with q hq using h.dbarAlong_fst q hq
  have h2 : dbarAlong A α (0, 1) =ᶠ[𝓝 p] fun q => -delAlong A β (1, 0) q := by
    filter_upwards [hn] with q hq using h.dbarAlong_snd q hq
  have h3 := h.delAlong_delAlong_sub hU hp
  have h4 : delAlong A (fun q => -delAlong A β (1, 0) q) (0, 1) p =
      -delAlong A (delAlong A β (1, 0)) (0, 1) p := by
    simp only [delAlong.eq_def A (fun q => -delAlong A β (1, 0) q),
      delAlong.eq_def A (delAlong A β (1, 0)), covariantDeriv, fderiv_fun_neg, neg_apply]
    ring
  have h5 {u v : ℂ × ℂ → ℂ} (h : u =ᶠ[𝓝 p] v) (x) : delAlong A u x p = delAlong A v x p := by
    simp only [delAlong, covariantDeriv_congr h]
  rw [(connectionLaplacian_eq (h.contDiffOn_form.contDiffAt hn)
    (h.contDiffOn_first.contDiffAt hn)).1, h5 h1, h5 h2, h4, h.trace_eq p hp]
  simp only [map_sub, map_mul, conj_conj] at h3
  have h6 := conj_mul_self (β p)
  push_cast at h6 ⊢
  linear_combination h3 + 2 * κ * α p * h6

/-- **The equation of second order** for the second part of a solution. -/
theorem connectionLaplacian_snd (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U) (hp : p ∈ U) :
    connectionLaplacian A β p =
      κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2 + c p : ℝ) * β p - 2 * w p * α p) := by
  have hn := hU.mem_nhds hp
  have h3 := h.dbarAlong_delAlong_add hU hp
  have h6 := conj_mul_self (α p)
  rw [(connectionLaplacian_eq (h.contDiffOn_form.contDiffAt hn)
    (h.contDiffOn_second.contDiffAt hn)).2, h3, h.trace_eq p hp]
  push_cast at h6 ⊢
  linear_combination 2 * κ * β p * h6

/-- **The Laplacian of the defect**. -/
theorem flatLaplacian_defect (hs : IsVacuumOn D U s t) (h : IsSolutionOn κ
    (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β) (hp : p ∈ U) :
    flatLaplacian (defect s t α β) p = flatLaplacian (fun q => ‖s q‖ ^ 2 + ‖t q‖ ^ 2) p -
      2 * (gradientSq A α p + gradientSq A β p) +
        2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * defect s t α β p -
          4 * κ * ‖secondPart s t α β p‖ ^ 2 := by
  have hn := hs.isOpen.mem_nhds hp
  have hA := h.contDiffOn_form.contDiffAt hn
  have h2 {η : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η U) : ContDiffAt ℝ 2 (fun q => ‖η q‖ ^ 2) p :=
    ContDiffAt.norm_sq ℝ ((hη.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top))
  have h3 : defect s t α β = fun q => (‖s q‖ ^ 2 + ‖t q‖ ^ 2) + -1 * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by
    funext q
    rw [defect]
    ring
  rw [h3, flatLaplacian_add ((h2 hs.contDiffOn_fst).add (h2 hs.contDiffOn_snd))
    (contDiffAt_const.mul ((h2 h.contDiffOn_first).add (h2 h.contDiffOn_second))),
    flatLaplacian_const_mul ((h2 h.contDiffOn_first).add (h2 h.contDiffOn_second)),
    flatLaplacian_add (h2 h.contDiffOn_first) (h2 h.contDiffOn_second),
    flatLaplacian_norm_sq hA (h.contDiffOn_first.contDiffAt hn),
    flatLaplacian_norm_sq hA (h.contDiffOn_second.contDiffAt hn),
    connectionLaplacian_fst h hs.isOpen hp, connectionLaplacian_snd h hs.isOpen hp]
  simp only [norm_sq_eq_re, secondPart]
  simp
  ring

/-- **The equations for the two parts** of the spinor. -/
theorem exists_norm_connectionLaplacian_sub_le (D : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → ∀ p ∈ U,
      ‖connectionLaplacian A (secondPart s t α β) p - κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 + ‖s p‖ ^ 2 +
        ‖t p‖ ^ 2 : ℝ) * secondPart s t α β p‖ ≤
          K * (√(gradientSq A α p + gradientSq A β p) + √(‖α p‖ ^ 2 + ‖β p‖ ^ 2)) ∧
      ‖connectionLaplacian A (firstPart s t α β) p + κ * defect s t α β p *
        firstPart s t α β p‖ ≤
          K * (√(gradientSq A α p + gradientSq A β p) + √(‖α p‖ ^ 2 + ‖β p‖ ^ 2)) := by
  have hm (z : ℂ × ℂ) (hz : z ∈ ({0}ᶜ : Set (ℂ × ℂ))) : (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) ≠ 0 := by
    intro h
    have h1 : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    exact hz (Prod.ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2))
  have hψ {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
      ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => conj (f z) * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ)⁻¹) {0}ᶜ :=
    (conjCLE.contDiff.comp hf).contDiffOn.mul ((ofRealCLM.contDiff.comp
      ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))).contDiffOn.inv
        fun z hz => ofReal_ne_zero.2 (hm z hz))
  obtain ⟨C₁, h1⟩ := exists_norm_iteratedFDeriv_le (hψ contDiff_fst) D
  obtain ⟨C₂, h2⟩ := exists_norm_iteratedFDeriv_le (hψ contDiff_snd) D
  refine ⟨16 * (|D| + |C₁| + |C₂|) + 1, by positivity, fun {κ U s t α β A} hs h p hp => ?_⟩
  have hn := hs.isOpen.mem_nhds hp
  have hA := h.contDiffOn_form.contDiffAt hn
  have hα := h.contDiffOn_first.contDiffAt hn
  have hβ := h.contDiffOn_second.contDiffAt hn
  have hs' := hs.contDiffOn_fst.contDiffAt hn
  have ht' := hs.contDiffOn_snd.contDiffAt hn
  have b1 := le_abs_self D
  have b2 := le_abs_self C₁
  have b3 := le_abs_self C₂
  have b4 := abs_nonneg D
  have b5 := abs_nonneg C₁
  have b6 := abs_nonneg C₂
  have h0 : 0 ≤ √(gradientSq A α p + gradientSq A β p) + √(‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
  constructor
  · have h3 : secondPart s t α β = fun q => -t q * α q + s q * β q := by
      funext q
      rw [secondPart]
      ring
    have h4 := norm_connectionLaplacian_sub_le hA hα hβ ht'.neg hs' (C := |D|) fun n hn => ?_
    · rw [h3]
      refine (le_of_eq ?_).trans (h4.trans (mul_le_mul_of_nonneg_right (by linarith) h0))
      congr 2
      rw [connectionLaplacian_fst h hs.isOpen hp, connectionLaplacian_snd h hs.isOpen hp]
      have k1 := conj_mul_self (s p)
      have k2 := conj_mul_self (t p)
      push_cast at k1 k2 ⊢
      simp only [map_mul, conj_conj]
      linear_combination 2 * κ * α p * t p * k1 - 2 * κ * β p * s p * k2
    · have k1 := hs.norm_iteratedFDeriv_le p hp n (hn.trans (by norm_num))
      refine ⟨?_, k1.1.trans b1⟩
      change ‖iteratedFDeriv ℝ n (-t) p‖ ≤ |D|
      rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
      exact k1.2.trans b1
  · have h3 : firstPart s t α β = fun q => conj (s q) * ((‖s q‖ ^ 2 + ‖t q‖ ^ 2 : ℝ) : ℂ)⁻¹ * α q +
        conj (t q) * ((‖s q‖ ^ 2 + ‖t q‖ ^ 2 : ℝ) : ℂ)⁻¹ * β q := by
      funext q
      rw [firstPart]
      ring
    obtain ⟨k1, k2⟩ := h1 hs
    obtain ⟨k3, k4⟩ := h2 hs
    have h4 := norm_connectionLaplacian_sub_le hA hα hβ (k1.contDiffAt hn) (k3.contDiffAt hn)
      (C := |C₁| + |C₂|) fun n hn => ⟨(k2 p hp n (by lia)).trans (le_add_of_le_of_nonneg b2 b6),
        (k4 p hp n (by lia)).trans (le_add_of_nonneg_of_le b5 b3)⟩
    rw [h3]
    refine (le_of_eq ?_).trans (h4.trans (mul_le_mul_of_nonneg_right (by linarith) h0))
    congr 1
    rw [connectionLaplacian_fst h hs.isOpen hp, connectionLaplacian_snd h hs.isOpen hp, defect]
    have k1 := conj_mul_self (s p)
    have k2 := conj_mul_self (t p)
    push_cast at k1 k2 ⊢
    simp only [map_mul, conj_conj]
    linear_combination -2 * κ * conj (t p) * β p * (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℂ)⁻¹ * k1 -
      2 * κ * conj (s p) * α p * (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℂ)⁻¹ * k2

end Solutions

end SeibergWitten.MovingField

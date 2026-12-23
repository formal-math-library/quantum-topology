/-
Differential operators with constant coefficients on theta functions.
-/
import Canon.Lemmas.Checks.RiemannTheta
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Differential operators on theta functions

A polynomial `P` in `g` variables gives the differential operator `P (∇ / 2πi)` with constant
coefficients.  On the term of the theta function at the lattice point `p` it is the multiplication
by `P (p + μ)`.

## Main definition

* `TopologicalRecursion.IsThetaGradient`: the map `P ↦ P (∇ / 2πi) ϑ`.

## Main results

* `TopologicalRecursion.existsUnique_isThetaGradient`: there is exactly one such map.
* `TopologicalRecursion.IsThetaGradient.hasSum`: its values as sums over the lattice.
-/

noncomputable section

open Complex Matrix RiemannSurface Checks.RiemannTheta
open scoped Real

namespace TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The logarithmic derivative of the term at `p`. -/
private def slope (μ : Fin g → ℂ) (p : Fin g → ℤ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, (2 * π * I * ((p i : ℂ) + μ i)) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i

private theorem norm_slope_le (μ : Fin g → ℂ) (p : Fin g → ℤ) :
    ‖slope μ p‖ ≤ 2 * π * ∑ i, ‖(p i : ℂ) + μ i‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  have h1 : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_le_pi_norm v i
  have h2 : ‖(2 * π * I * ((p i : ℂ) + μ i))‖ = 2 * π * ‖(p i : ℂ) + μ i‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) h1

/-- The product of the slopes in `n` directions. -/
private def slopes (μ : Fin g → ℂ) (p : Fin g → ℤ) (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin g → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap fun _ => slope μ p

private theorem norm_slopes_le (μ : Fin g → ℂ) (p : Fin g → ℤ) (n : ℕ) :
    ‖slopes μ p n‖ ≤ ‖slope μ p‖ ^ n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- The derivatives of the theta function of any order are the sums of those of the terms. -/
private theorem hasSum_iteratedFDeriv (hτ : (τ.map im).PosDef) (μ ν : Fin g → ℂ) (n : ℕ)
    (z : Fin g → ℂ) : HasSum (fun p : Fin g → ℤ => thetaTerm τ μ ν z p • slopes μ p n)
      (iteratedFDeriv ℂ n (thetaWithCharacteristic τ μ ν) z) := by
  induction n generalizing z with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℂ (Fin g → ℂ) ℂ).symm.toContinuousLinearEquiv
    have h : (fun p => thetaTerm τ μ ν z p • slopes μ p 0) = fun p => L (thetaTerm τ μ ν z p) :=
      funext fun p => by ext v; simp [slopes, L]
    exact h ▸ L.toContinuousLinearMap.hasSum (hasSum_thetaTerm hτ μ ν z)
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := exists_majorant hτ μ ν (‖z‖ + 1)
    have hmem : z ∈ Metric.ball (0 : Fin g → ℂ) (‖z‖ + 1) := by simp
    have hb (p : Fin g → ℤ) (w : Fin g → ℂ) (hw : w ∈ Metric.ball (0 : Fin g → ℂ) (‖z‖ + 1)) :
        ‖(thetaTerm τ μ ν w p • slope μ p).smulRight (slopes μ p n)‖ ≤ (n + 1).factorial * u p := by
      have h1 : ‖slope μ p‖ * ‖slopes μ p n‖ ≤
          (n + 1).factorial * Real.exp (2 * π * ∑ i, ‖(p i : ℂ) + μ i‖) := by
        refine (mul_le_mul_of_nonneg_left (norm_slopes_le μ p n) (norm_nonneg _)).trans ?_
        rw [← pow_succ']
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_slope_le μ p) _).trans ?_
        have := Real.pow_div_factorial_le_exp (2 * π * ∑ i, ‖(p i : ℂ) + μ i‖) (by positivity)
          (n + 1)
        rwa [div_le_iff₀' (by positivity)] at this
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, mul_assoc]
      calc _ ≤ ‖thetaTerm τ μ ν w p‖ *
            ((n + 1).factorial * Real.exp (2 * π * ∑ i, ‖(p i : ℂ) + μ i‖)) := by gcongr
        _ = (n + 1).factorial *
            (‖thetaTerm τ μ ν w p‖ * Real.exp (2 * π * ∑ i, ‖(p i : ℂ) + μ i‖)) := by ring
        _ ≤ _ := by
          gcongr
          exact h w (by simpa using (Metric.mem_ball.1 hw).le) p
    have hs := hu.mul_left ((n + 1).factorial : ℝ)
    have hd := hasFDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
      (convex_ball (0 : Fin g → ℂ) (‖z‖ + 1)).isPreconnected
      (fun p w _ => (hasFDerivAt_thetaTerm (τ := τ) μ ν w p).smul_const (slopes μ p n)) hb hmem
      (ih z).summable hmem
    have hf : (fun w => ∑' p : Fin g → ℤ, thetaTerm τ μ ν w p • slopes μ p n) =
        iteratedFDeriv ℂ n (thetaWithCharacteristic τ μ ν) := funext fun w => (ih w).tsum_eq
    rw [hf] at hd
    have hsum := (Summable.of_norm_bounded
      (f := fun p => (thetaTerm τ μ ν z p • slope μ p).smulRight (slopes μ p n)) hs
        fun p => hb p z hmem).hasSum
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv]
    let L := (continuousMultilinearCurryLeftEquiv ℂ
      (fun _ : Fin (n + 1) => Fin g → ℂ) ℂ).symm.toContinuousLinearEquiv
    have h : (fun p => thetaTerm τ μ ν z p • slopes μ p (n + 1)) =
        fun p => L ((thetaTerm τ μ ν z p • slope μ p).smulRight (slopes μ p n)) :=
      funext fun p => by
        ext v
        simp only [slopes, _root_.smul_apply, smul_eq_mul,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_succ]
        exact (mul_assoc _ _ _).symm
    exact h ▸ L.toContinuousLinearMap.hasSum hsum

/-- The derivatives of the theta function of any order are the sums of those of the terms. -/
theorem hasSum_iteratedFDeriv_theta (hτ : (τ.map im).PosDef) (μ ν : Fin g → ℂ) {n : ℕ}
    (z : Fin g → ℂ) (i : Fin n → Fin g) :
    HasSum (fun p : Fin g → ℤ => thetaTerm τ μ ν z p * ∏ k, (2 * π * I * ((p (i k) : ℂ) + μ (i k))))
      (iteratedFDeriv ℂ n (thetaWithCharacteristic τ μ ν) z fun k => Pi.single (i k) 1) := by
  have h := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin g → ℂ) ℂ
    fun k => Pi.single (i k) 1).hasSum (hasSum_iteratedFDeriv hτ μ ν n z)
  simpa [slopes, slope, Pi.single_apply] using h

/-- Every monomial is the product along a word. -/
private theorem exists_word (m : Fin g →₀ ℕ) : ∃ (d : ℕ) (j : Fin d → Fin g),
    ∀ {R : Type} [CommRing R] (f : Fin g → R), ∏ k, f (j k) = ∏ i, f i ^ m i := by
  refine ⟨_, (Finsupp.toMultiset m).toList.get, fun f => ?_⟩
  refine (Fin.prod_univ_fun_getElem _ f).trans ?_
  rw [Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (by simp) fun _ _ _ => pow_add _ _ _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]

variable (τ) in
/-- The linear map `D` takes a polynomial `P` to `P (∇ / 2πi) ϑ`: the product of the variables
`j 0, j 1, …` to the derivative in these directions, with the factor `(2πi)⁻¹` for each. -/
def IsThetaGradient (μ ν : Fin g → ℂ) (D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (d : ℕ) (j : Fin d → Fin g) (z : Fin g → ℂ), D (∏ i, MvPolynomial.X (j i)) z =
    (2 * π * I)⁻¹ ^ d *
      iteratedFDeriv ℂ d (thetaWithCharacteristic τ μ ν) z fun i => Pi.single (j i) 1

/-- On the term at `p` the gradient is `p + μ`. -/
private theorem hasSum_word (hτ : (τ.map im).PosDef) (μ ν z : Fin g → ℂ) {d : ℕ}
    (j : Fin d → Fin g) :
    HasSum (fun p : Fin g → ℤ => thetaTerm τ μ ν z p * ∏ i, ((p (j i) : ℂ) + μ (j i)))
      ((2 * π * I)⁻¹ ^ d *
        iteratedFDeriv ℂ d (thetaWithCharacteristic τ μ ν) z fun i => Pi.single (j i) 1) := by
  have h : (fun p : Fin g → ℤ => thetaTerm τ μ ν z p * ∏ i, ((p (j i) : ℂ) + μ (j i))) = fun p =>
      (2 * π * I)⁻¹ ^ d * (thetaTerm τ μ ν z p * ∏ i, (2 * π * I * ((p (j i) : ℂ) + μ (j i)))) :=
    funext fun p => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_left_comm, ← mul_assoc ((2 * π * I)⁻¹ ^ d), ← mul_pow,
        inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_pow, one_mul]
  exact h ▸ (hasSum_iteratedFDeriv_theta hτ μ ν z j).mul_left _

/-- Every monomial is a multiple of the product along a word. -/
private theorem exists_monomial_eq (m : Fin g →₀ ℕ) (c : ℂ) : ∃ (d : ℕ) (j : Fin d → Fin g),
    MvPolynomial.monomial m c = c • ∏ k, MvPolynomial.X (j k) := by
  obtain ⟨d, j, h⟩ := exists_word m
  refine ⟨d, j, ?_⟩
  rw [h, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    MvPolynomial.smul_eq_C_mul]

/-- The operator `P (∇ / 2πi)` multiplies the term at `p` by `P (p + μ)`. -/
theorem IsThetaGradient.hasSum (hτ : (τ.map im).PosDef) {μ ν : Fin g → ℂ}
    {D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ} (hD : IsThetaGradient τ μ ν D)
    (P : MvPolynomial (Fin g) ℂ) (z : Fin g → ℂ) :
    HasSum (fun p : Fin g → ℤ => thetaTerm τ μ ν z p * P.eval fun i => (p i : ℂ) + μ i)
      (D P z) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨d, j, h1⟩ := exists_monomial_eq m c
    have h2 := (hasSum_word hτ μ ν z j).mul_left c
    rw [← hD] at h2
    rw [h1, map_smul, Pi.smul_apply, smul_eq_mul]
    simpa [mul_left_comm] using h2
  | add P Q hP hQ => simpa [mul_add] using hP.add hQ

/-- There is exactly one such map. -/
theorem existsUnique_isThetaGradient (hτ : (τ.map im).PosDef) (μ ν : Fin g → ℂ) :
    ∃! D, IsThetaGradient τ μ ν D := by
  have hs (P : MvPolynomial (Fin g) ℂ) (z : Fin g → ℂ) : Summable fun p : Fin g → ℤ =>
      thetaTerm τ μ ν z p * P.eval fun i => (p i : ℂ) + μ i := by
    induction P using MvPolynomial.induction_on' with
    | monomial m c =>
      obtain ⟨d, j, h1⟩ := exists_monomial_eq m c
      simpa [h1, mul_left_comm] using (hasSum_word hτ μ ν z j).summable.mul_left c
    | add P Q hP hQ => simpa [mul_add] using hP.add hQ
  refine ⟨⟨⟨fun P z => ∑' p : Fin g → ℤ, thetaTerm τ μ ν z p * P.eval fun i => (p i : ℂ) + μ i,
    fun P Q => funext fun z => ?_⟩, fun c P => funext fun z => ?_⟩, fun d j z => ?_, fun D hD => ?_⟩
  · simpa [mul_add] using (hs P z).tsum_add (hs Q z)
  · simp [mul_left_comm, tsum_mul_left]
  · simpa using (hasSum_word hτ μ ν z j).tsum_eq
  · exact LinearMap.ext fun P => funext fun z => (hD.hasSum hτ P z).tsum_eq.symm

end TopologicalRecursion

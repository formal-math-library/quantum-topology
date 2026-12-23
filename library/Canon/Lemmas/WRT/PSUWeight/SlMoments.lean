/-
Moments of the traces of a Gaussian series of open diagrams for `sl_n`.
-/
import Canon.Lemmas.LieSuper.SlTensor
import Canon.Lemmas.LieSuper.SlTrace.Moments
import Canon.Lemmas.WRT.PSUWeight.TraceMoments

/-!
# The moments of the traces for `sl_n`

For an orthonormal basis of `sl_n` the products over the colours of the traces of a Gaussian
series, times the Weyl denominator, have for their formal moments in translated orthogonal
coordinates the weight system of `sl_n` on the formal Gaussian integral.

## Main results

* `Jacobi.sum_slBasis_entry_mul`
* `Jacobi.cartanVariance`, `Jacobi.cartanVariance_ne_zero`
* `Jacobi.numPositiveRoots_eq`
* `Jacobi.moments_traceColours`
-/

noncomputable section

open Finset MvPolynomial FormalGauss SlTrace LieAlgebra.SpecialLinear

namespace Jacobi

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ (sl (Fin n) ℂ))
  (hb : ∀ i j, slWeightSeries.form ℂ n (b i) (b j) = if i = j then 1 else 0)

include hb in
/-- An orthonormal basis of `sl_n` is complete among the traceless matrices. -/
theorem sum_slBasis_entry_mul (hn : n ≠ 0) (i j k l : Fin n) :
    ∑ a, (b a).1 i j * (b a).1 k l =
      (if i = l ∧ j = k then 1 else 0) - if i = j ∧ k = l then (n : ℂ)⁻¹ else 0 := by
  set π : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j =>
    Matrix.single j i 1 - (if i = j then (n : ℂ)⁻¹ else 0) • 1 with hπ
  have htr : ∀ i j, Matrix.trace (π i j) = 0 := fun i j => by
    rcases eq_or_ne i j with h | h
    · subst h
      simp [hπ, hn]
    · simp [hπ, h, Matrix.trace_single_eq_of_ne _ _ _ h.symm]
  set p : Fin n → Fin n → sl (Fin n) ℂ := fun i j => ⟨π i j, htr i j⟩
  have hentry : ∀ (X : Matrix (Fin n) (Fin n) ℂ) i j, Matrix.trace X = 0 →
      Matrix.trace (X * π i j) = X i j := fun X i j hX => by
    simp only [hπ, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hX,
      smul_zero, sub_zero]
    simp [Matrix.trace_mul_single]
  have hval : ∀ a i j, (b a).1 i j = slWeightSeries.form ℂ n (b a) (p i j) := fun a i j =>
    (hentry _ i j (b a).2).symm
  simp only [hval, sum_slForm_mul b hb]
  change Matrix.trace (π i j * π k l) = _
  rw [hentry _ k l (htr i j)]
  simp only [hπ, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply,
    smul_eq_mul]
  congr 1
  · simp only [and_comm]
  · split_ifs <;> simp_all

/-- The variances of the orthogonal coordinates for the framings `g`. -/
def cartanVariance {S : Type*} (g : S → ℂ) (n : ℕ) (p : S × Fin (n - 1)) : ℂ :=
  -(g p.1)⁻¹ / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : ℂ)

/-- The variances are not zero. -/
theorem cartanVariance_ne_zero {S : Type*} {g : S → ℂ} (hg : ∀ x, g x ≠ 0)
    (p : S × Fin (n - 1)) : cartanVariance g n p ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 (inv_ne_zero (hg _))) (Nat.cast_ne_zero.2 (Nat.mul_ne_zero
    (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)))

/-- The positive roots of `sl_n` are `n (n - 1) / 2` in number. -/
theorem numPositiveRoots_eq (n : ℕ) : numPositiveRoots n = n * (n - 1) / 2 := by
  rw [numPositiveRoots, orderedPairs, card_filter, Fintype.sum_prod_type,
    sum_congr rfl (g := fun i : Fin n => n - 1 - (i : ℕ)) fun i _ => by
      rw [← card_filter, filter_lt_eq_Ioi, Fin.card_Ioi],
    Fin.sum_univ_eq_sum_range (fun i => n - 1 - i), sum_range_reflect (fun i => i) n,
    sum_range_id]

include hb in
/-- **The moments of the traces for `sl_n` in translated orthogonal coordinates.** -/
theorem moments_traceColours (hn : n ≠ 0) {m : ℕ} {g : Colour m → ℂ} (hg : ∀ x, g x ≠ 0)
    {G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))}
    (hG : IsGaussian (Matrix.diagonal g) G)
    (s : Colour m × Fin (n - 1) → ℂ) (u : PowerSeries ℂ) :
    let c := cartanVariance g n
    let R := PowerSeries.map MvPolynomial.C
        (u * PowerSeries.X ^ (Fintype.card (Colour m) * numPositiveRoots n)) *
      (expQuadratic c * (expLinear (fun p => s p / c p) *
        PowerSeries.map (MvPolynomial.taylorShift s).toRingHom
        (PowerSeries.C (weylDenominator ℂ (Colour m) n) * PowerSeries.mk fun d =>
          traceColours (fun a => (b a).1) (Colour m) (tensorPolynomial ℂ m
            (isStructureTensor_slStructure b hb) (GradedCompletion.component _ d G)))))
    IsSummable R ∧ IsSummable (expLinear (fun p => -(s p / c p)) * R) ∧
      moments c (expLinear (fun p => -(s p / c p)) * R) =
        u * PowerSeries.C (∏ x, (n.factorial : ℂ) * (-(g x)⁻¹) ^ numPositiveRoots n) *
          slWeightSeries ℂ n (gaussianIntegral (Matrix.diagonal g) G) := by
  set E : ι → Matrix (Fin n) (Fin n) ℂ := fun a => (b a).1
  have hA : formExtension (ι := ι) ℂ m (Matrix.diagonal g)⁻¹ =
      fun p q => if p = q then -(-(g p.1)⁻¹) else 0 := by
    rw [Matrix.inv_eq_left_inv (show Matrix.diagonal (fun x => (g x)⁻¹) * Matrix.diagonal g = 1 by
      simp [hg])]
    funext p q
    simp only [formExtension, Matrix.diagonal_apply, Prod.ext_iff, neg_neg]
    split_ifs <;> first | rfl | tauto
  have hmom : ∀ h, ∑ e ∈ (weylDenominator ℂ (Colour m) n * orbitColours E (Colour m) h).support,
      pairing (cartanVariance g n) e *
        (weylDenominator ℂ (Colour m) n * orbitColours E (Colour m) h).coeff e =
      (∏ x, (n.factorial : ℂ) * (-(g x)⁻¹) ^ numPositiveRoots n) *
        wickPairing (formExtension ℂ m (Matrix.diagonal g)⁻¹) h := fun h => by
    rw [prod_mul_distrib, prod_const, card_univ, hA]
    exact sum_pairing_mul_coeff_orbitColours E hb (fun a => (b a).2) (fun x => -(g x)⁻¹) h
  refine moments_expLinear_mul_translate_trace (isStructureTensor_slStructure b hb)
    (cartanVariance_ne_zero hg) isHomogeneous_weylDenominator weylDenominator_ne_zero
    (isHomogeneous_orbitColours E (Colour m)) (operatorPart_zero (n := n) (Colour m))
    (isHomogeneous_operatorPart (Colour m)) (fun i hi => diffOperator_operatorPart_weylDenominator
      (Colour m) hi) (fun h => ?_) (fun h => ?_) (fun _ h _ => hmom h) hG
    (fun k => coeff_slWeightSeries_gaussianIntegral b hb hn _ G hG k) s u
  · rw [orbitColours_eq_sum_diffOperator E (Colour m) (fun a => (b a).2) h
      (D := h.totalDegree + (traceColours E (Colour m) h).totalDegree + 1) (by omega)]
    refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
    rw [mem_range, not_lt] at hi
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_zero]
    by_contra hne
    obtain ⟨e', he', hd⟩ := exists_coeff_ne_zero_of_diffOperator
      (isHomogeneous_operatorPart (Colour m) i) hne
    have := le_totalDegree (mem_support_iff.2 he')
    change e'.degree ≤ _ at this
    omega
  · rw [orbitColours_sum_sq_mul E (Colour m) (sum_slBasis_entry_mul b hb hn) (fun x => -g x / 2) h]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    congr 2
    have h1 := hg p.1
    have h2 : ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    rw [cartanVariance]
    field_simp

end Jacobi

end

import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Coefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Lattice

/-!
# Matrix coefficients cover the two charts

When the module of a word `w` is spanned by the matrix coefficients of the integrable quotient, the
matrix coefficients on `i w` generate the Laurent polynomials over that module: the alternating
products of divided powers `∑ (-1) ^ b x i b x i (n - b)` vanish for `n > 0`. As the transition is
surjective, the two charts cover.

## Main statements

* `Canon.BottSamelson.vanishes_of_le_span`: the covering.
-/

noncomputable section

open Finset MvPolynomial
open LaurentPolynomial (T)

namespace Canon

open DividedPresentation BottSamelson

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

/-- The alternating products of the divided powers of one colour vanish in positive degree. -/
lemma DividedPresentation.sum_neg_one_pow_smul_x_mul_x (i : I) (n : ℕ) :
    ∑ b ∈ range (n + 1), (-1 : ℤ) ^ b • (x i b * x i (n - b) : DividedPresentation C R) =
      if n = 0 then 1 else 0 := by
  have h : ∀ b ∈ range (n + 1), (-1 : ℤ) ^ b • (x i b * x i (n - b) : DividedPresentation C R) =
      ((-1 : ℤ) ^ b * (n.choose b : ℤ)) • x i n := fun b hb => by
    rw [isDividedFamily_x.mul, Nat.add_sub_cancel' (mem_range_succ_iff.1 hb), ← natCast_zsmul,
      smul_smul]
  rw [sum_congr rfl h, ← sum_smul, Int.alternating_sum_range_choose]
  split_ifs with hn
  · rw [one_smul, hn, isDividedFamily_x.zero]
  · rw [zero_smul]

variable [DecidableEq I] {n : ℕ}

namespace BottSamelson

/-- A matrix coefficient on `w` is an alternating sum of shifts of those on `i w`. -/
lemma C_coefficientMap_mul_T (i : I) (w : Fin n → I) (κ : I →₀ ℕ)
    (ξ : DividedPresentation C R →ₗ[R] R) (k : ℤ) :
    LaurentPolynomial.C (coefficientMap w κ ξ) * T k =
      ∑ b ∈ range (κ i + 1), (-1 : ℤ) ^ b • (firstChart
        (coefficientMap (Fin.cons i w : Fin (n + 1) → I) (κ - Finsupp.single i b)
          (ξ.comp (LinearMap.mulLeft R (x i b)))) * T (k + b)) := by
  refine LaurentPolynomial.ext fun E => ?_
  rw [coeff_C_mul_T, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T,
    AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  rcases lt_or_ge E k with hE | hE
  · rw [if_neg (by omega)]
    refine (sum_eq_zero fun b _ => ?_).symm
    have hlt : E + -(k + b) < 0 := by omega
    rw [firstChart_eq_sum (Nat.lt_succ_self _), AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply, sum_eq_zero fun a _ => by rw [coeff_C_mul_T, if_neg (by omega)], smul_zero]
  obtain ⟨m, rfl⟩ := Int.le.dest hE
  have hterm : ∀ b ∈ range (κ i + 1), ((-1 : ℤ) ^ b • (firstChart
      (coefficientMap (Fin.cons i w : Fin (n + 1) → I) (κ - Finsupp.single i b)
        (ξ.comp (LinearMap.mulLeft R (x i b))))).coeff (k + m + -(k + b)) :
        MvPolynomial (Fin n) R) =
      if b ≤ m ∧ m ≤ κ i then coefficientMap w (κ - Finsupp.single i m)
        ((-1 : ℤ) ^ b • ξ.comp (LinearMap.mulLeft R (x i b * x i (m - b)))) else 0 := fun b hb => by
    have hb' := mem_range_succ_iff.1 hb
    by_cases hbm : b ≤ m
    · rw [show k + m + -(k + b) = ((m - b : ℕ) : ℤ) by omega, coeff_firstChart,
        coeffFirst_coefficientMap, Finsupp.tsub_apply, Finsupp.single_eq_same]
      by_cases hm : m ≤ κ i
      · rw [if_pos (show m - b ≤ κ i - b by omega), if_pos ⟨hbm, hm⟩, map_zsmul, tsub_tsub,
          ← Finsupp.single_add, Nat.add_sub_cancel' hbm, LinearMap.comp_assoc,
          ← LinearMap.mulLeft_mul]
      · rw [if_neg (show ¬ m - b ≤ κ i - b by omega), if_neg fun h => hm h.2, smul_zero]
    · rw [if_neg fun h => hbm h.1, firstChart_eq_sum (Nat.lt_succ_self _),
        AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        sum_eq_zero fun a _ => by rw [coeff_C_mul_T, if_neg (by omega)], smul_zero]
  refine Eq.trans ?_ (sum_congr rfl hterm).symm
  by_cases hm : m ≤ κ i
  swap
  · rw [if_neg (by omega), sum_eq_zero fun b _ => if_neg fun h => hm h.2]
  rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ hm)) fun b _ hb =>
    if_neg fun h => hb (mem_range_succ_iff.2 h.1)]
  rw [sum_congr rfl fun b hb => if_pos ⟨mem_range_succ_iff.1 hb, hm⟩, ← map_sum]
  have hsum : ∑ b ∈ range (m + 1),
      (-1 : ℤ) ^ b • ξ.comp (LinearMap.mulLeft R (x i b * x i (m - b))) =
      if m = 0 then ξ else 0 := by
    refine LinearMap.ext fun u => ?_
    have hb : ∀ b : ℕ, ((-1 : ℤ) ^ b • ξ.comp (LinearMap.mulLeft R (x i b * x i (m - b)))) u =
        ξ (((-1 : ℤ) ^ b • (x i b * x i (m - b) : DividedPresentation C R)) * u) := fun b => by
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul_assoc,
        map_zsmul]
    rw [LinearMap.sum_apply, sum_congr rfl fun b _ => hb b, ← map_sum, ← sum_mul,
      sum_neg_one_pow_smul_x_mul_x]
    split_ifs with h <;> simp
  rw [hsum]
  rcases eq_or_ne m 0 with rfl | h
  · simp
  · rw [if_neg h, map_zero, if_neg (by omega)]

/-- The charts cover when the module is spanned by the matrix coefficients of the integrable
quotient. -/
theorem vanishes_of_le_span {l : I → ℕ} (w : Fin n → I) (i : I)
    (hspan : bottSamelson C (fun j => (l j : ℤ)) w ≤ Submodule.span R
      {P | ∃ (ν : I →₀ ℕ) (ξ : DividedPresentation C R →ₗ[R] R),
        (∀ u ∈ integrableKernel C R l, ξ u = 0) ∧ P = coefficientMap w ν ξ}) :
    Vanishes R C (fun j => (l j : ℤ)) w i := by
  intro B hB
  have hE : ∀ f ∈ bottSamelson (R := R) C (fun j => (l j : ℤ)) w, ∀ p,
      dividedE C w (fun j => (l j : ℤ)) i p f ∈ bottSamelson (R := R) C (fun j => (l j : ℤ)) w :=
    fun _ hf p => dividedE_mem_bottSamelson C (fun j => (l j : ℤ)) w hf i p
  set L : I → ℤ := fun j => (l j : ℤ)
  set N := bottSamelson (R := R) C L w
  set φ := transition (R := R) C w L i B
  rcases Nat.eq_zero_or_pos B with rfl | hB1
  · have hN0 : ∀ f ∈ N, f = 0 := fun f hf => by simpa [dividedE_zero] using hB f hf 0 le_rfl
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, a, rfl⟩
    simp [hN0 f hf]
  have hgr : ∀ f ∈ N, torusShift C w L i f ∈ laurentCoeffs N := fun _ hf =>
    torusShift_mem_laurentCoeffs C R L w i hf
  have hφ : ∀ P ∈ laurentCoeffs N, φ P ∈ laurentCoeffs N := transition_mem_laurentCoeffs C L hE hgr
  obtain ⟨N₀, hN₀⟩ := exists_totalDegree_le (R := R) C L w
  -- the sections given by the matrix coefficients on `i w`
  have hsec : ∀ (ν : I →₀ ℕ) (ξ : DividedPresentation C R →ₗ[R] R),
      (∀ u ∈ integrableKernel C R l, ξ u = 0) →
      firstChart (coefficientMap (Fin.cons i w : Fin (n + 1) → I) ν ξ) ∈ chartSections φ N := by
    intro ν ξ hξ
    have h := (mem_bottSamelson_iff_mem_chartSections C L (w := (Fin.cons i w : Fin (n + 1) → I))
      (B := B) (by simpa only [Fin.tail_cons, Fin.cons_zero] using hB)
      (by simpa only [Fin.tail_cons, Fin.cons_zero] using hφ)).1
      (coefficientMap_mem_bottSamelson l _ ν hξ)
    simpa only [Fin.tail_cons, Fin.cons_zero] using h
  let S : Submodule R (LaurentPolynomial (MvPolynomial (Fin n) R)) :=
    Submodule.span R {x | ∃ s ∈ chartSections φ N, ∃ k : ℤ, x = s * T k}
  have hgen : laurentCoeffs N ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, a, rfl⟩
    refine C_mem_of_mem_span ?_ (hspan hf)
    rintro _ ⟨ν, ξ, hξ, rfl⟩
    rw [C_coefficientMap_mul_T i w ν ξ a]
    refine sum_mem fun b _ => zsmul_mem (K := S) ?_ _
    have hξb : ∀ u ∈ integrableKernel C R l, ξ.comp (LinearMap.mulLeft R (x i b)) u = 0 :=
      fun u hu => by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        exact hξ _ (mul_mem_integrableKernel _ hu)
    exact Submodule.subset_span ⟨firstChart (coefficientMap (Fin.cons i w : Fin (n + 1) → I)
      (ν - Finsupp.single i b) (ξ.comp (LinearMap.mulLeft R (x i b)))), hsec _ _ hξb, a + b, rfl⟩
  refine (laurentCoeffs_le_map_transition C L hN₀ hB1 hE hgr).trans
    ((Submodule.map_mono hgen).trans ?_)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨s, hsC, k, rfl⟩, rfl⟩
  obtain ⟨hs, hs'⟩ := mem_chartSections.1 hsC
  rcases le_or_gt 1 k with hk | hk
  · refine Submodule.mem_sup_left (Submodule.mem_map_of_mem (mem_laurentAbove_iff.2 fun a => ?_))
    rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
    exact ⟨(mem_laurentAbove_iff.1 hs _).1, fun ha => (mem_laurentAbove_iff.1 hs _).2 (by omega)⟩
  · refine Submodule.mem_sup_right ?_
    rw [transition_mul_T]
    refine mem_laurentBelow_iff.2 fun a => ?_
    rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
    have hs'' := mem_laurentBelow_iff.1 hs' (a + -k)
    exact ⟨hs''.1, fun ha => hs''.2 (by omega)⟩

end BottSamelson

end Canon

end

import Canon.Lemmas.Checks.KZCoefficients.Formula
import Canon.Lemmas.KashiwaraVergne.AssociatorKZ
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Zeta values in the Knizhnik–Zamolodchikov associator of Alekseev and Torossian

Among the associators of Alekseev and Torossian, whose equations are read in the groups of
tangential automorphisms, the Knizhnik–Zamolodchikov associator is the series
`Φ(A, B) = KZ.phi(B / (2 π i), A / (2 π i))`. Its logarithm is `h(ad B) A` up to terms that contain
`A` at least twice, with `h(x) = -∑ ζ(n) / (2 π i) ^ n * x ^ (n - 1)`, the sum over `n ≥ 2`. This is
the function of Example 9.1 of Alekseev and Torossian.

## Main results

* `RefinedNotions.DrinfeldSeries.coeff_phi`: the coefficient of `A ^ (n - 1) B` in `KZ.phi` is `-ζ(n)`.
* `RefinedNotions.DrinfeldSeries.coeff_log_kz`: the coefficient of `B ^ (n - 1) A` in the logarithm of
  the series `Φ` is `-ζ(n) / (2 π i) ^ n`.
-/

open GradedCompletion (component)
open FreeAlgebra (gradedPart)

namespace RefinedNotions.DrinfeldSeries

open KV KV.Ass

/-- Exchanging and rescaling the two variables of a series: the coefficients. -/
theorem coeff_subst_swap_smul {K : Type*} [Field K] (c : K) (Ψ : Ass K (Fin 2))
    (w : List (Fin 2)) : coeff w (Ass.subst ![c • gen 1, c • gen 0] Ψ : Ass K (Fin 2)) =
      c ^ w.length * coeff (w.map Fin.rev) Ψ := by
  classical
  set N : Fin 2 → FreeAlgebra K (Fin 2) :=
    ![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)] with hN
  have hN' : ∀ x, N x = c • FreeAlgebra.ι K (Fin.rev x) := fun x => by fin_cases x <;> rfl
  have hp : ∀ v : List (Fin 2), (v.map N).prod =
      c ^ v.length • FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList (v.map Fin.rev)) := by
    intro v
    induction v with
    | nil => simp [FreeAlgebra.basisFreeMonoid_apply]
    | cons x v ih =>
      rw [List.map_cons, List.prod_cons, ih, hN', smul_mul_smul_comm, List.length_cons, pow_succ']
      congr 1
      simp [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.ofList_cons]
  have key : ∀ a : FreeAlgebra K (Fin 2),
      (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr (FreeAlgebra.lift K N a) (FreeMonoid.ofList w) =
        c ^ w.length *
          (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr a (FreeMonoid.ofList (w.map Fin.rev)) := by
    intro a
    have e : ((FreeAlgebra.basisFreeMonoid K (Fin 2)).coord (FreeMonoid.ofList w)).comp
        (FreeAlgebra.lift K N).toLinearMap =
        c ^ w.length • (FreeAlgebra.basisFreeMonoid K (Fin 2)).coord
          (FreeMonoid.ofList (w.map Fin.rev)) := by
      refine (FreeAlgebra.basisFreeMonoid K (Fin 2)).ext fun v => ?_
      change (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr (FreeAlgebra.lift K N _) _ =
        c ^ w.length * (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr _ _
      rw [lift_basisFreeMonoid, hp, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : v.toList.map Fin.rev = w
      · have h' : v = FreeMonoid.ofList (w.map Fin.rev) := by
          rw [← h, List.map_map]
          simp [Function.comp_def]
        rw [if_pos (congrArg _ h), if_pos h', ← h, List.length_map]
      · have h' : v ≠ FreeMonoid.ofList (w.map Fin.rev) := by
          rintro rfl
          apply h
          simp [List.map_map, Function.comp_def]
        rw [if_neg fun e => h (FreeMonoid.ofList.injective e), if_neg h', mul_zero, mul_zero]
    exact LinearMap.congr_fun e a
  rw [coeff_eq_repr_component, coeff_eq_repr_component, component_subst_swap_smul, List.length_map]
  exact key _

/-- In a group-like series in which the letter `y` has the coefficient zero, the words
`y ⋯ y x` have the same coefficients as in the logarithm. -/
theorem coeff_log_of_isGroupLike {K : Type*} [Field K] [CharZero K] {X : Type*} {Φ : Ass K X}
    (hG : Associator.IsGroupLike Φ) {x y : X} (hy : coeff [y] Φ = 0) (m : ℕ) :
    coeff (List.replicate m y ++ [x]) (GradedCompletion.log Φ) =
      coeff (List.replicate m y ++ [x]) Φ := by
  obtain ⟨h0, hl⟩ := (Ass.isGroupLike_iff_log_mem_lie Φ).mp hG
  set φ : Ass K X := GradedCompletion.log Φ with hφ
  have e : Φ = GradedCompletion.exp φ := (GradedCompletion.exp_log h0).symm
  have hr : ∀ j, coeff (List.replicate j y) φ = 0 := fun j => by
    by_cases hj : j = 1
    · rw [e, coeff_exp] at hy
      simpa [hj, Finset.sum_range_succ, coeff_one] using hy
    · exact coeff_replicate_of_mem_lie hl y hj
  have hn : coeff [] φ = 0 := coeff_nil_of_mem_lie hl
  have hp : ∀ k, coeff [] (φ ^ (k + 1)) = 0 := fun k => by
    rw [pow_succ, coeff_mul]
    simp [hn]
  set w := List.replicate m y ++ [x] with hw
  have hlen : w.length = m + 1 := by simp [hw]
  have hk : ∀ k, coeff w (φ ^ (k + 2)) = 0 := fun k => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range, hlen] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · have ht : w.take i = List.replicate i y := by
        rw [hw, List.take_append_of_le_length (by simp; omega), List.take_replicate]
        congr 1
        omega
      rw [ht, hr, zero_mul]
    · have hd : w.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, hp, mul_zero]
  rw [e, coeff_exp, Finset.sum_eq_single 1]
  · simp
  · intro k _ h1
    match k with
    | 0 => simp [coeff_one, hw]
    | 1 => exact absurd rfl h1
    | k + 2 => rw [hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The coefficient of `A ^ (n - 1) B` in the Knizhnik–Zamolodchikov series is `-ζ(n)`. -/
theorem coeff_phi {n : ℕ} (hn : 2 ≤ n) :
    coeff (List.replicate (n - 1) 0 ++ [1]) (KZ.phi : Ass ℂ (Fin 2)) = -riemannZeta n := by
  have h := Checks.KZCoefficients.repr_kzPhi_blockWord (L := [(n - 1, 1)])
    (by simpa using (by omega : 0 < n - 1))
  have hw : Checks.KZCoefficients.blockWord [(n - 1, 1)] =
      List.replicate (n - 1) (0 : Fin 2) ++ [1] := by simp [Checks.KZCoefficients.blockWord]
  have hi : Checks.KZCoefficients.blockIndex [(n - 1, 1)] = [n] := by
    simp [Checks.KZCoefficients.blockIndex, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hz : multipleZeta [n] = ∑' k : ℕ, ((k : ℝ) ^ n)⁻¹ := by
    rw [← Checks.KZCoefficients.tsum_lastSum_reverse]
    refine tsum_congr fun k => ?_
    change (Checks.KZCoefficients.lastSum [n] k).toReal = _
    rw [Checks.KZCoefficients.toReal_lastSum_cons]
    rcases k with _ | k
    · simp [zero_pow (by omega : n ≠ 0)]
    · rw [Finset.sum_range_succ']
      simp [Checks.KZCoefficients.lastSum]
  rw [hw, hi] at h
  rw [coeff_eq_repr_component, KZAssociator.phi_eq_kzPhi]
  refine h.trans ?_
  rw [zeta_nat_eq_tsum_of_gt_one (by omega), hz, Complex.ofReal_tsum]
  simp

/-- **Example 9.1 of Alekseev and Torossian.** In the logarithm of the Knizhnik–Zamolodchikov
associator `Φ(A, B) = KZ.phi(B / (2 π i), A / (2 π i))`, one of the associators of
`KV.IsDrinfeldAssociator`, the coefficient of `B ^ (n - 1) A` is `-ζ(n) / (2 π i) ^ n`. -/
theorem coeff_log_kz {n : ℕ} (hn : 2 ≤ n) :
    coeff (List.replicate (n - 1) 1 ++ [0]) (GradedCompletion.log
      (Ass.subst ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 1,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 0] KZ.phi : Ass ℂ (Fin 2))) =
      -riemannZeta n / (2 * (Real.pi : ℂ) * Complex.I) ^ n := by
  set c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ with hc
  have h := KV.isDrinfeldAssociator_subst_phi
  rw [← hc] at h
  have hG := (Ass.isGroupLike_iff_comul _).mp h.1
  rw [coeff_log_of_isGroupLike hG (coeff_letter_of_pentagonDefect h.1.1 h.2.2.1 1),
    coeff_subst_swap_smul]
  have hr : (List.replicate (n - 1) (1 : Fin 2) ++ [0]).map Fin.rev =
      List.replicate (n - 1) (0 : Fin 2) ++ [1] := by simp
  rw [hr, coeff_phi hn, List.length_append, List.length_replicate, List.length_singleton,
    Nat.sub_add_cancel (by omega : 1 ≤ n), hc, inv_pow, div_eq_mul_inv, mul_comm]

end RefinedNotions.DrinfeldSeries

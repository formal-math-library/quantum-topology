/-
The integral form of the idempotented quantum group is spanned by sorted products of divided powers.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Integral
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.KacMoody.Canonical.Triangular.CanonicalFamily

/-!
# Sorted products of divided powers

The integral form `AU̇` of the idempotented quantum group is spanned over `ℤ[q, q⁻¹]` by the
products of divided powers in which the divided powers of the `E_i` stand to the left of those of
the `F_i`.

## Main definitions and results

* `QuantumGroup.Udot.sortedForm`: the span of these products.
* `QuantumGroup.Udot.mkFrom_divWordFree_mem_sortedForm`: it contains all products of divided powers.
-/

namespace QuantumGroup

namespace Udot

open UdotOver TensorRep

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The span over `ℤ[q, q⁻¹]` of the products of divided powers in which the divided powers of the
`E_i` stand to the left of those of the `F_i`. -/
noncomputable def sortedForm (lam : X) :
    Submodule (laurentSubalgebra ℤ ℚ) (From C α h (RatFunc ℚ) indeterminate lam) :=
  Submodule.span (laurentSubalgebra ℤ ℚ) {u | ∃ w w' : List (I × ℕ),
    u = mkFrom C α h (RatFunc ℚ) indeterminate lam
      (divWordFree C (RatFunc ℚ) indeterminate (sortedDiv w w'))}

/-- A product of divided powers acts factor by factor. -/
theorem mkFrom_divWordFree_cons (lam : X) (e : ℤˣ) (i : I) (a : ℕ) (w : List (ℤˣ × I × ℕ)) :
    mkFrom C α h (RatFunc ℚ) indeterminate lam
        (divWordFree C (RatFunc ℚ) indeterminate ((e, i, a) :: w)) =
      dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) (e, i)) a •
        mkFrom C α h (RatFunc ℚ) indeterminate lam (divWordFree C (RatFunc ℚ) indeterminate w) := by
  rw [smul_mkFrom, divWordFree, List.map_cons, List.prod_cons]
  rfl

/-- The sorted products are stable under the divided powers of the `E_i`. -/
theorem dividedPower_E_smul_mem_sortedForm (lam : X) (i : I) (a : ℕ)
    {u : From C α h (RatFunc ℚ) indeterminate lam} (hu : u ∈ sortedForm C α h lam) :
    dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a • u ∈
      sortedForm C α h lam := by
  unfold sortedForm at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, w', rfl⟩ := hu
    rw [← mkFrom_divWordFree_cons]
    exact Submodule.subset_span ⟨(i, a) :: w, w', rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e, smul_comm]
    exact Submodule.smul_mem _ c hx

/-- The letters `F_i` and `E_j` commute on `U̇ 1_lam` for `i ≠ j`. -/
theorem F_smul_E_smul_of_ne (lam : X) {i j : I} (hij : i ≠ j)
    (u : From C α h (RatFunc ℚ) indeterminate lam) :
    FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i) • FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j) • u =
      FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j) • FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i) • u := by
  classical
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam u
  induction a using LusztigFree.induction_word with
  | hw w =>
    have h1 := mkFrom_swap C α h (RatFunc ℚ) indeterminate lam 1 j i w
    rw [if_neg hij.symm, zero_smul, sub_zero, mkFrom_word_cons, mkFrom_word_cons, mkFrom_word_cons,
      mkFrom_word_cons] at h1
    exact h1
  | hadd x y hx hy => rw [map_add]; simp only [smul_add, hx, hy]
  | hsmul c x hx =>
    rw [mkFrom_smul, smul_comm _ c, smul_comm _ c, hx, smul_comm _ c, smul_comm _ c]

/-- The divided powers of `F_i` and `E_j` commute on `U̇ 1_lam` for `i ≠ j`. -/
theorem dividedPower_F_smul_dividedPower_E_smul_of_ne (lam : X) {i j : I} (hij : i ≠ j) (a b : ℕ)
    (u : From C α h (RatFunc ℚ) indeterminate lam) :
    dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) a •
        dividedPowerB (indeterminate ^ C.d j) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j)) b • u =
      dividedPowerB (indeterminate ^ C.d j) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j)) b •
        dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) a • u := by
  have h1 : Commute
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (From C α h (RatFunc ℚ) indeterminate lam)
        (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)))
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (From C α h (RatFunc ℚ) indeterminate lam)
        (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j))) :=
    LinearMap.ext fun u => F_smul_E_smul_of_ne C α h lam hij u
  have h2 := LinearMap.congr_fun (h1.pow_pow a b) u
  rw [← map_pow, ← map_pow] at h2
  have h3 : FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i) ^ a •
      FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j) ^ b • u =
      FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j) ^ b •
        FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i) ^ a • u := h2
  simp only [dividedPowerB, smul_assoc]
  rw [smul_comm _ (Ring.inverse (qFactorial (indeterminate ^ C.d j) b : RatFunc ℚ)), h3,
    smul_comm _ (Ring.inverse (qFactorial (indeterminate ^ C.d i) a : RatFunc ℚ)),
    smul_comm (Ring.inverse (qFactorial (indeterminate ^ C.d i) a : RatFunc ℚ))]

/-- The commutation of the divided powers of `F_i` and `E_i` on a vector of a weight space. -/
theorem dividedPower_F_smul_dividedPower_E_smul (lam mu : X) (i : I) (a b : ℕ)
    {u : From C α h (RatFunc ℚ) indeterminate lam}
    (hu : u ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) a •
        dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) b • u =
      ∑ t ∈ Finset.range (min a b + 1),
        qBinomialInt (indeterminate ^ C.d i) (((-1 : ℤˣ) : ℤ) * h i mu + a - b) t •
          dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) (b - t) •
            dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i))
              (a - t) • u := by
  have h1 := congrArg (mulFrom C α h (RatFunc ℚ) indeterminate lam mu u hu)
    (mkFrom_dividedPower_mul_dividedPower C α h (RatFunc ℚ) indeterminate mu (-1) i
      (fun n hn => by
        by_contra h0
        exact LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i n h0 hn) a b)
  rw [map_sum, mulFrom_mkFrom, mul_smul, neg_neg] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mulFrom_smul_arg, mulFrom_mkFrom, mul_smul]

/-- A divided power of `F_i` times a sorted product is a combination of sorted products. -/
theorem dividedPower_F_smul_mkFrom_mem_sortedForm (lam : X) (i : I) (a : ℕ) (w w' : List (I × ℕ)) :
    dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) a •
        mkFrom C α h (RatFunc ℚ) indeterminate lam
          (divWordFree C (RatFunc ℚ) indeterminate (sortedDiv w w')) ∈ sortedForm C α h lam := by
  induction w generalizing a with
  | nil =>
    rw [← mkFrom_divWordFree_cons]
    exact Submodule.subset_span ⟨[], (i, a) :: w', rfl⟩
  | cons p w ih =>
    obtain ⟨j, b⟩ := p
    have e : sortedDiv ((j, b) :: w) w' = ((1 : ℤˣ), j, b) :: sortedDiv w w' := rfl
    rw [e, mkFrom_divWordFree_cons]
    by_cases hij : i = j
    · subst hij
      rw [dividedPower_F_smul_dividedPower_E_smul C α h lam _ i a b
        (mkFrom_mem_of_mem_wtSpan C α h (RatFunc ℚ) indeterminate lam _
          (divWordFree_mem_wtSpan C α (RatFunc ℚ) indeterminate (sortedDiv w w')) rfl)]
      refine sum_mem fun t _ => ?_
      have h1 : (qBinomialInt (indeterminate ^ C.d i)
          (((-1 : ℤˣ) : ℤ) * h i (lam + wtDiv α (sortedDiv w w')) + a - b) t : RatFunc ℚ) ∈
          laurentSubalgebra ℤ ℚ := by
        rw [← laurentEval_qBinomialInt]
        exact LowestHighest.laurentEval_mem_laurentSubalgebra _
      exact Submodule.smul_mem _ (⟨_, h1⟩ : laurentSubalgebra ℤ ℚ)
        (dividedPower_E_smul_mem_sortedForm C α h lam i (b - t) (ih (a - t)))
    · rw [dividedPower_F_smul_dividedPower_E_smul_of_ne C α h lam hij]
      exact dividedPower_E_smul_mem_sortedForm C α h lam j b (ih a)

/-- The sorted products are stable under the divided powers of the `F_i`. -/
theorem dividedPower_F_smul_mem_sortedForm (lam : X) (i : I) (a : ℕ)
    {u : From C α h (RatFunc ℚ) indeterminate lam} (hu : u ∈ sortedForm C α h lam) :
    dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) a • u ∈
      sortedForm C α h lam := by
  unfold sortedForm at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, w', rfl⟩ := hu
    exact dividedPower_F_smul_mkFrom_mem_sortedForm C α h lam i a w w'
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e, smul_comm]
    exact Submodule.smul_mem _ c hx

/-- All products of divided powers are combinations over `ℤ[q, q⁻¹]` of the sorted ones. -/
theorem mkFrom_divWordFree_mem_sortedForm (lam : X) (w : List (ℤˣ × I × ℕ)) :
    mkFrom C α h (RatFunc ℚ) indeterminate lam (divWordFree C (RatFunc ℚ) indeterminate w) ∈
      sortedForm C α h lam := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], [], rfl⟩
  | cons s w ih =>
    obtain ⟨e, i, a⟩ := s
    rw [mkFrom_divWordFree_cons]
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact dividedPower_E_smul_mem_sortedForm C α h lam i a ih
    · exact dividedPower_F_smul_mem_sortedForm C α h lam i a ih

/-- The integral form `AU̇` is spanned over `ℤ[q, q⁻¹]` by the sorted products of divided powers. -/
theorem val_mem_sortedForm {lam mu : X} (β : AUdot.Hom C α h lam mu) :
    β.1.1 ∈ sortedForm C α h lam := by
  induction β using AUdot.induction_on with
  | divWord w hw => exact mkFrom_divWordFree_mem_sortedForm C α h lam w
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | smul c x hx =>
    exact Submodule.smul_mem _
      (⟨_, LowestHighest.laurentEval_mem_laurentSubalgebra c⟩ : laurentSubalgebra ℤ ℚ) hx

end Udot

end QuantumGroup

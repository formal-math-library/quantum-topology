/-
The signs of fields in front of both pieces with the sign of Wick's rule along the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontTerms
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign

/-!
# The signs of the seam fields of both pieces

The signs that fields of complementary degrees on the seam cause in graphs of the pieces, times
the sign of Wick's rule along the seam, are an explicit function of the total degree of the fields.

## Main definitions

* `QuantisationTheory.BVBFV.kernelExponent`: the exponent.

## Main results

* `QuantisationTheory.BVBFV.contractionSign_mul_frontExponents`

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The exponent of the signs of `k` pairs of seam fields, those of the first piece of total degree
`s`, before outer variables of degree `d`: `T₁`, `T₂` are the degrees of the other parameters and
`D₁`, `D₂` the dimensions of the integrals of the pieces. -/
def kernelExponent (n k K₁ K₂ : ℕ) (d T₁ T₂ D₁ D₂ s : ℤ) : ℤ :=
  let e : ℤ := (k : ℤ) * ((n : ℤ) - 1) - s
  ((n + 1) * (k.choose 2 : ℤ) + e * (D₁ + D₂ + k + 1)) + e * (d - e) +
    (((n : ℤ) - 1) * (k * (K₁ * ((n : ℤ) + 1)) + (k.choose 2 : ℕ)) +
      (k * (K₂ * ((n : ℤ) + 1)) + ((n : ℤ) - 1) * (k.choose 2 : ℕ))) +
    (s * (T₁ - e) + ((k : ℤ) * n - s) * (T₂ - e))

/-- **The signs of both pieces with Wick's sign.** -/
theorem contractionSign_mul_frontExponents {n k : ℕ} (K₁ K₂ : ℕ) (d T₁ T₂ D₁ D₂ : ℤ)
    (q : Fin k → Fin (n + 1)) :
    contractionSign n q d * interleavingSign n q *
        ((((frontExponent n false K₁ D₁ T₁ fun r => (q r : ℕ)).negOnePow : ℤˣ) : ℤ) *
          (((frontExponent n true K₂ D₂ T₂ fun r => n - (q r : ℕ)).negOnePow : ℤˣ) : ℤ)) =
      (((kernelExponent n k K₁ K₂ d T₁ T₂ D₁ D₂ (∑ r, ((q r : ℕ) : ℤ))).negOnePow : ℤˣ) : ℤ) := by
  set e : ℤ := (k : ℤ) * ((n : ℤ) - 1) - ∑ r, ((q r : ℕ) : ℤ) with he
  have hle : ∀ r, (q r : ℕ) ≤ n := fun r => Nat.le_of_lt_succ (q r).2
  have hsum : e = ∑ i, ((n : ℤ) - 1 - (q i : ℕ)) := by
    simp [he, Finset.sum_sub_distrib, mul_sub]
  have h := _root_.BVBFV.contractionSign_mul_interleavingSign n q e D₁ D₂ (by rw [hsum])
  have key : ∀ a b : ℤ, ((((a.negOnePow : ℤˣ) : ℤ) : ℂ) = (((b.negOnePow : ℤˣ) : ℤ) : ℂ)) ↔
      (a : ZMod 2) = b := fun a b => by
    rw [Int.cast_inj, Units.val_inj, Int.negOnePow_eq_iff, even_iff_two_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm.trans (by rw [Int.cast_sub, sub_eq_zero])
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  have hS : ((∑ i, ((n + 1 + (q i : ℕ) : ℕ) : ℤ) : ℤ) : ZMod 2) = (e : ℤ) := by
    rw [hsum]
    push_cast
    simp only [hsub]
  have hpair : ((∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
      (((n - (q x : ℕ) : ℕ) : ℤ) * (1 - ((n - (q y : ℕ) : ℕ) : ℤ))) : ℤ) : ZMod 2) =
      ((∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
        (((n : ℤ) - (q x : ℕ)) * ((n : ℤ) - 1 - (q y : ℕ))) : ℤ) : ZMod 2) := by
    push_cast [Nat.cast_sub (hle _)]
    simp only [hsub]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hq₂ : ((∑ x, ((n - (q x : ℕ) : ℕ) : ℤ)) : ℤ) = (k : ℤ) * n - ∑ r, ((q r : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (hle _)]
    simp [Finset.sum_sub_distrib]
  have hd₁ : (∑ x, ((compositeDegree n false 1) - ((q x : ℕ) : ℤ))) = e := by
    rw [hsum]
    simp [compositeDegree]
  have hd₂ : ((∑ x, (compositeDegree n true 1 - ((n - (q x : ℕ) : ℕ) : ℤ)) : ℤ) : ZMod 2) =
      (e : ℤ) := by
    rw [hsum, show compositeDegree n true 1 = 1 by simp [compositeDegree]]
    push_cast [Nat.cast_sub (hle _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hsub]
    ring
  have hR : (∑ i, ((q i : ℕ) : ℤ)) + ∑ i, ((n : ℤ) - (q i : ℕ)) = (k : ℤ) * n := by
    simp [Finset.sum_sub_distrib]
  simp only [contractionSign, interleavingSign, ← Int.cast_mul, ← Units.val_mul,
    ← Int.negOnePow_add, key] at h ⊢
  simp only [frontExponent, kernelExponent, ← he, hd₁, hq₂, Bool.false_eq_true, if_false, if_true]
  rw [show compositeDegree n false 1 = (n : ℤ) - 1 by simp [compositeDegree],
    show compositeDegree n true 1 = 1 by simp [compositeDegree]]
  rw [show compositeDegree n true 1 = 1 by simp [compositeDegree]] at hd₂
  rw [← hR]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, hpair, hd₂, hS] at h ⊢
  linear_combination h

end QuantisationTheory.BVBFV

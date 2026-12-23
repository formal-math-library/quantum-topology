/-
The integral complexes of data of monopole Floer theory with the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Complexes
import Canon.Lemmas.MonopoleFloer.Opposite.SignedCounts

/-!
# Signs and the opposite orientation

The signed numbers of trajectories for the opposite orientation are those of the datum, up to signs
of the classes and of their degrees. So the differential is transposed over the integers.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.hasOppositeCounts_int`
-/

open MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The differential for the opposite orientation** is the transposed one over the integers, with
the signs of the degrees. -/
theorem hasOppositeCounts_int : HasOppositeCounts ℤ := by
  intro D hD d d' N K s hs i hi hK
  obtain ⟨ε, p, hε, hp, h, -⟩ := exists_integralRigid_eq hD d d'
  obtain ⟨hOS, hOU, -⟩ := disjoint_classes D
  let ε' (a : D.BlownUpClass) : ℤˣ := ⟨ε a, ε a, hε a, hε a⟩
  let p' (a : D.BlownUpClass) : ℤˣ := ⟨p a, p a, hp a, hp a⟩
  let η (a : K.Generator) : ℤˣ := -(s (K.degree a) * p' (i a))
  let τ (a : K.Generator) : ℤˣ := if η a = 1 then 1 else s (K.degree a)
  refine ⟨fun a => ε' (i a) * τ a, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := h (i b) (i a) (hOS.notMem_of_mem_left (hi b)) (hOU.notMem_of_mem_left (hi a))
  refine (K.twist_differential_single _ a b).trans ?_
  rw [hK, h1, Int.cast_id]
  by_cases h0 : integralRigid d (i b) (i a) = 0
  · rw [h0, mul_zero, mul_zero, mul_zero]
  have h3 : p' (i b) = -p' (i a) := Units.ext (mul_right_cancel₀ h0 (h2.trans (neg_mul _ _).symm))
  have h4 : K.degree b = K.degree a - 1 := by
    refine (Finsupp.mem_supported ℤ _).1 (K.differential_mem a) (Finsupp.mem_support_iff.2 ?_)
    rw [hK, h1]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (p' (i a)).ne_zero
      (mul_ne_zero (ε' (i b)).ne_zero (ε' (i a)).ne_zero))) h0
  have h5 : η b = η a := by
    simp only [η, h3, h4, hs, neg_mul_neg]
  have h6 : τ a * τ b = η a := by
    rcases Int.units_eq_one_or (η a) with h | h
    · simp [τ, h5, h]
    · simp only [τ, h5, h, if_neg (by decide : (-1 : ℤˣ) ≠ 1), h4, hs, mul_neg, Int.units_mul_self]
  have h7 := congrArg (Units.val (α := ℤ)) h6
  simp only [η, Units.val_mul, Units.val_neg] at h7
  push_cast
  linear_combination (-(ε (i a) * ε (i b) * integralRigid d (i b) (i a))) * h7

end FurtherProofs.MonopoleKnot.SliceDatum

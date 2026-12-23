/-
Where the values of a derivation come from.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise

/-!
# The lists a derivation evaluates

A coefficient of a derivation vanishes if it does on all lists with one entry replaced by an
image, and relations between values at two variables killed by the field pass to the derivation.

## Main definitions

* `QuantisationTheory.BVBFV.replacedLists`: the lists with one entry replaced by an image.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {A : GradedSpace.{0}} {R : Type*} [CommRing R] {s : ℤ}

/-- The lists with one entry replaced by one of its images. -/
def replacedLists (L : GradedMap A A s) : List A.Point → List (List A.Point)
  | [] => []
  | x :: l => (L.apply x).map (fun y => y :: l) ++ (replacedLists L l).map (fun m => x :: m)

/-- An additive function killing the values on replaced lists kills the derivation. -/
theorem map_derivation_eq_zero (φ : R →+ ℂ) (L : GradedMap A A s) (l : List A.Point)
    {f : List A.Point → R} (hf : ∀ m ∈ replacedLists L l, φ (f m) = 0) :
    φ (derivation L f l) = 0 := by
  induction l generalizing f with
  | nil => exact map_zero φ
  | cons x l ih =>
    rw [derivation_cons, map_add, map_list_sum, List.map_map,
      List.sum_eq_zero fun t ht => ?_, zero_add, koszulSign, ← zsmul_eq_mul, map_zsmul,
      ih (f := insertion x f) fun m hm =>
        hf (x :: m) (List.mem_append_right _ (List.mem_map_of_mem hm)), smul_zero]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    exact hf _ (List.mem_append_left _ (List.mem_map_of_mem hy))

/-- A relation between two variables killed by the field passes to the derivation. -/
theorem derivation_swap (L : GradedMap A A s) {z z' : A.Point} (k : R) (hz : L.apply z = [])
    (hz' : L.apply z' = []) (hdeg : A.degree z.1 = A.degree z'.1) (pre post : List A.Point)
    {f : List A.Point → R}
    (hf : ∀ pre post, f (pre ++ z :: post) = k * f (pre ++ z' :: post)) :
    derivation L f (pre ++ z :: post) = k * derivation L f (pre ++ z' :: post) := by
  induction pre generalizing f with
  | nil =>
    rw [List.nil_append, List.nil_append, derivation_cons, derivation_cons, hz, hz', hdeg]
    simp only [List.map_nil, List.sum_nil, zero_add]
    rw [show insertion z f = k • insertion z' f from funext fun m => hf [] m, derivation_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]
  | cons x pre ih =>
    rw [List.cons_append, List.cons_append, derivation_cons, derivation_cons,
      ih (f := insertion x f) fun a b => hf (x :: a) b, mul_add, ← List.sum_map_mul_left]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y _ => ?_))
      (mul_left_comm _ _ _)
    exact hf (y :: pre) post

end QuantisationTheory.BVBFV

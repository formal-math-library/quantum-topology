/-
The dimensions of Khovanov homology do not depend on the field of characteristic zero.
-/
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.LinearAlgebra.RankAlgebraMap

/-!
# Khovanov homology over fields of characteristic zero

The ranks of the differentials are those of matrices of integers.  So the dimensions of the
homology of a diagram are the same over all fields of characteristic zero.

## Main results

* `RefinedNotions.finrank_map_differential`: the rank of a differential as that of a matrix.
* `RefinedNotions.finrank_homology_eq_rat`: **the dimensions over a field of characteristic zero**.
-/

open Diagram KhovanovB Module

namespace RefinedNotions

variable (k : Type*) [Field k] [CharZero k] (D : PD)

/-- The rank of the differential on the chains of one height and degree is that of a matrix of
integers. -/
theorem finrank_map_differential (i j : ℤ) :
    finrank k ((bracketPiece k D i j).map (differential k D)) = (Matrix.of fun y
      (x : {x : EnhancedState D // x.height = i ∧ x.qDegree = j}) => incidence D x.1 y).rank := by
  classical
  rw [← Matrix.rank_map_algebraMap (L := k), Matrix.rank]
  have h : ∀ (f : EnhancedState D → k) (y : EnhancedState D),
      (∀ x, f x ≠ 0 → x.height = i ∧ x.qDegree = j) → differential k D f y =
        ∑ x : {x : EnhancedState D // x.height = i ∧ x.qDegree = j},
          ((incidence D x.1 y : ℤ) : k) * f x.1 := fun f y hf => by
    rw [differential_apply, ← Finset.sum_filter_of_ne (p := fun x : EnhancedState D =>
      x.height = i ∧ x.qDegree = j) fun x _ hx => hf x (left_ne_zero_of_mul hx),
      Finset.sum_subtype _ fun x => Finset.mem_filter_univ x]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  refine congrArg (fun N : Submodule k (EnhancedState D → k) => finrank k N)
    (Submodule.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun x => f x.1, funext fun y => (h f y hf).symm⟩
  · rintro ⟨f, rfl⟩
    refine ⟨fun x => if hx : x.height = i ∧ x.qDegree = j then f ⟨x, hx⟩ else 0, fun x hx => ?_,
      funext fun y => ?_⟩
    · by_contra h0
      exact hx (dif_neg h0)
    · refine (h _ y fun x hx => ?_).trans (Finset.sum_congr rfl fun x _ => ?_)
      · by_contra h0
        exact hx (dif_neg h0)
      · rw [dif_pos x.2]
        rfl

/-- **The dimensions of Khovanov homology** are the same over all fields of characteristic
zero. -/
theorem finrank_homology_eq_rat (o : D.Orientation) (i j : ℤ) :
    FiniteDimensional k (homology k D o i j) ∧
      finrank k (homology k D o i j) = finrank ℚ (homology ℚ D o i j) := by
  refine ⟨finiteDimensional_homology k o i j, Nat.cast_injective (R := ℤ) ?_⟩
  rw [finrank_homology_eq_card_sub_finrank_map k D.isPlanar,
    finrank_homology_eq_card_sub_finrank_map ℚ D.isPlanar]
  simp only [finrank_map_differential]

end RefinedNotions

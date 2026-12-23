import Canon.Lemmas.TopologicalTheories.Subfactor.Vines.QuickCheck
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.TranslateBound

/-!
# Families of translates up to index `21 / 4`, even chains, part 2

Equations of finished states of the search at squared modulus at most `21 / 4` behind an even
number of chain edges. The checks show that the square of the modulus is not cyclotomic, but for
the few translates listed in `exc`.

## Main results

* `FarTopology.Subf.check_familiesEven2`: the checks succeed.
-/

open SmallIndexSubfactors.Translates

namespace FarTopology.Subf

/-- The translates of the equation `[-1, -1, 0, -2, -2, 1]` from the exponent `6` on. -/
def quarterEven9 : Family where
  g := [-1, -1, 0, -2, -2, 1]
  m₀ := 4
  s := 1
  a := [5, 0, -7, -1, 1]
  b := [-1, 10, 1, -8, -1, 1]
  den := 16
  pts := [(-32, -31), (-23, -22), (1, 2), (18, 19), (50, 51)]
  S := [(3, 103, 46), (5, 101, 36)]
  C := [(4, 13, 5), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2),
    (12, 13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (17, 103, 8), (18, 19, 2),
    (19, 191, 5), (20, 41, 2), (21, 43, 9), (22, 23, 5), (24, 73, 7), (25, 101, 5), (26, 53, 4),
    (27, 109, 3), (28, 29, 2), (30, 31, 3), (32, 97, 19), (33, 67, 4), (34, 103, 3), (36, 37, 2),
    (38, 191, 11), (40, 41, 6), (42, 43, 3), (44, 89, 5), (48, 97, 2), (50, 101, 4),
    (54, 109, 12), (60, 61, 2), (66, 67, 2)]
  ps := [2, 13, 17, 2, 5, 5, 2, 5, 13, 2, 5, 11, 2, 5, 13, 2, 29, 17, 2, 17, 17, 2, 5, 5, 2, 5,
    13, 2, 5, 11, 2, 17, 23, 2, 5, 5, 2, 5, 17, 2, 5, 11, 2, 5, 17, 2, 29, 11, 2, 13, 17]
  exc := []

/-- The translates of the equation `[-1, -2, -2, -3, -3, -1, 1]` from the exponent `6` on. -/
def quarterEven10 : Family where
  g := [-1, -2, -2, -3, -3, -1, 1]
  m₀ := 4
  s := 2
  a := [3, -1, -6, -1, 1]
  b := [0, 7, 0, -7, -1, 1]
  den := 32
  pts := [(-55, -54), (-44, -43), (-1, 1), (31, 33), (97, 98)]
  S := [(3, 103, 46), (4, 101, 10), (5, 101, 36), (6, 103, 47)]
  C := [(7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2), (12, 13, 2), (13, 53, 10),
    (14, 29, 4), (15, 31, 7), (16, 17, 3), (17, 103, 8), (18, 19, 2), (19, 191, 5), (20, 41, 2),
    (21, 43, 9), (22, 23, 5), (23, 47, 2), (24, 73, 7), (25, 101, 5), (26, 53, 4), (27, 109, 3),
    (28, 29, 2), (30, 31, 3), (32, 97, 19), (33, 67, 4), (34, 103, 3), (35, 71, 2), (36, 37, 2),
    (38, 191, 11), (39, 79, 2), (40, 41, 6), (42, 43, 3), (44, 89, 5), (45, 181, 3), (46, 47, 5),
    (48, 97, 2), (50, 101, 4), (52, 53, 2), (54, 109, 12), (56, 113, 9), (60, 61, 2), (66, 67, 2),
    (70, 71, 7), (72, 73, 5), (78, 79, 3), (84, 337, 9), (90, 181, 4)]
  ps := [0, 2, 11, 29, 2, 11, 13, 2, 17, 3, 31, 3, 11, 2, 13, 3, 2, 3, 13, 2, 13, 13, 17, 7, 17,
    2, 13, 3, 2, 3, 17, 2, 13, 3, 13, 3, 47, 2, 17, 7, 2, 13, 11, 2, 17, 3, 17, 3, 13, 2, 31, 3,
    2, 3, 17, 2, 23, 19, 17, 13, 13]
  exc := [0]

set_option maxHeartbeats 4000000 in -- the kernel checks 2 families
/-- The families pass the check. -/
theorem check_familiesEven2 : ∀ F ∈ [quarterEven9, quarterEven10],
    F.check = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  -- One kernel check after another: their memory adds up when they run together.
  refine ⟨?_, ?_⟩ <;> exact check_of_quickFamilyCheck (by decide +kernel)

end FarTopology.Subf

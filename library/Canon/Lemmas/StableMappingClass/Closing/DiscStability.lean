/-
Closing a disc is a bijection on homology in the range of stability.
-/
import Canon.Lemmas.StableMappingClass.Closing.DiscSystem
import Canon.Lemmas.StableMappingClass.Closing.FaceIso
import Canon.Lemmas.StableMappingClass.Closing.Rows
import Canon.Lemmas.StableMappingClass.Tower.Exactness

/-!
# Closing a disc on homology

When the disc groups have excision, all fillings of a level induce one bijection on homology of
degree `i` with `3 * i + 3 ≤ g`, so the rows of the capping system leave only the group with one
hole: passing from it to the closed group is a bijection in that range.

## Main results

* `StableMappingClass.Closing.bijective_trivialMap_discOut`.
-/

noncomputable section

namespace StableMappingClass.Closing

open GroupStability (trivialMap)

/-- **Closing a disc**, given excision of the disc groups: in degree `i` with `3 * i + 3 ≤ g` the
passage from the disc group of one hole to the closed group is a bijection on homology. -/
theorem bijective_trivialMap_discOut {g i : ℕ} (hS : (discSystem g).Excision)
    (hi : 3 * i + 3 ≤ g) :
    Function.Bijective (trivialMap (discOut g 0).rangeRestrict i) :=
  (discSystem g).bijective_trivialMap_π hS i
    (fun _ _ hq => bijective_discMap_skip Tower.isExactInRange (by omega) 0)
    (fun _ _ l hq => trivialMap_discMap_skip_eq Tower.isExactInRange (by omega) l 0)
    (trivialMap_discMap_skip_eq Tower.isExactInRange hi 1 0)

end StableMappingClass.Closing

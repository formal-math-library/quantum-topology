import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Finset.Insert

/-!
# Finite sets of cuts

A space is cut along finitely many members of a sequence of disjoint closed subsets.  The finite
sets of the numbers of such members are ordered by inclusion.

## Main definitions

* `FactorizationHomology.CutSet`: the nonempty finite sets of natural numbers.
-/

universe u

open CategoryTheory

namespace FactorizationHomology

/-- A nonempty finite set of natural numbers. -/
structure CutSet : Type u where
  /-- The members. -/
  cuts : Finset ℕ
  nonempty : cuts.Nonempty

namespace CutSet

/-- The nonempty finite sets of natural numbers are ordered by inclusion. -/
instance : Category.{0} CutSet.{u} where
  Hom κ κ' := PLift (κ.cuts ⊆ κ'.cuts)
  id _ := ⟨subset_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance (κ κ' : CutSet.{u}) : Subsingleton (κ ⟶ κ') :=
  inferInstanceAs (Subsingleton (PLift _))

/-- The set `κ` together with the number `N`. -/
abbrev add (κ : Finset ℕ) (N : ℕ) : CutSet.{u} := ⟨insert N κ, Finset.insert_nonempty _ _⟩

/-- The inclusion of `κ` in its union with `{N}`. -/
abbrev left (κ : CutSet.{u}) (N : ℕ) : κ ⟶ add κ.cuts N := ⟨Finset.subset_insert _ _⟩

/-- The inclusion of `{N}` in its union with `κ`. -/
abbrev right (κ : Finset ℕ) (N : ℕ) : add.{u} ∅ N ⟶ add κ N :=
  ⟨Finset.insert_subset_insert _ (Finset.empty_subset _)⟩

end CutSet

end FactorizationHomology

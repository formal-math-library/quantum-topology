import Canon.HigherCat.WeakEquivalence
import Canon.Tangle.Higher.LittleDisks
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Monoids over the little disks operad

An algebra of the little `r`-disks operad in `k`-uple simplicial spaces, with their product, is a
functor on the category of operators of the operad whose value at `p` inputs is the `p`-fold product
of its value at one input.  The objects of the category of operators `HigherTangle.DiskOperators`
contain a simplicial degree, so changes of degree have to act by weak equivalences.

## Main definitions

* `HigherTangle.DiskOperators.keep r i`: the operators that keep the input `i` and no other.
* `HigherTangle.IsDiskMonoid F`: monoids over the little disks operad.
-/

open CategoryTheory Opposite HigherCat
open scoped CategoryTheory.Prod

namespace HigherTangle

variable {r k p : ℕ}

/-- The operator that keeps the input `i` with the identity of the disk and forgets the others. -/
noncomputable def DiskOperator.keep (r l : ℕ) (i : Fin p) : DiskOperator r l p 1 :=
  ⟨fun j => if j = i then some (0, DiskFamily.id r l) else none, fun j j' o d d' h h' hne => by
    rw [Option.ite_none_right_eq_some] at h h'
    exact absurd (h.1.trans h'.1.symm) hne⟩

/-- The only input that is kept is `i`. -/
theorem DiskOperator.keep_part_eq_some_iff {l : ℕ} {i j : Fin p} {x : Fin 1 × DiskFamily r l} :
    (DiskOperator.keep r l i).part j = some x ↔ i = j ∧ x.2 = DiskFamily.id r l := by
  change (if j = i then some ((0 : Fin 1), DiskFamily.id r l) else none) = some x ↔ _
  rw [Option.ite_none_right_eq_some, Option.some.injEq, eq_comm (a := j)]
  exact and_congr_right fun _ => ⟨fun h => h ▸ rfl, fun h =>
    Prod.ext (Subsingleton.elim _ _) h.symm⟩

/-- Keeping one input does not depend on the simplicial degree. -/
theorem DiskOperator.restrict_keep {l l' : ℕ} (φ : Fin (l' + 1) → Fin (l + 1)) (i : Fin p) :
    (DiskOperator.keep r l i).restrict φ = DiskOperator.keep r l' i := by
  refine DiskOperator.ext (funext fun j => ?_)
  change (if j = i then some _ else none).map _ = if j = i then some _ else none
  split_ifs <;> rfl

/-- The operators that keep the input `i` and no other, in all simplicial degrees. -/
noncomputable def DiskOperators.keep (r : ℕ) (i : Fin p) :
    DiskOperators.degrees r p ⟶ DiskOperators.degrees r 1 where
  app L := (⟨𝟙 L.unop, DiskOperator.keep r L.unop.len i⟩ :
    DiskOperators.Hom (r := r) (L.unop, p) (L.unop, 1))
  naturality _ _ _ := DiskOperators.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((DiskOperator.id_comp _).trans
      ((DiskOperator.restrict_keep _ i).symm.trans (DiskOperator.comp_id _).symm))

/-- A functor `F` on the operators of the little `r`-disks operad, with values in `k`-uple
simplicial spaces, is a **monoid over the little `r`-disks operad** when it does not depend on the
simplicial degree and its value at `p` inputs is the `p`-fold product of its value at one input.
Both are up to weak equivalence, and the product comes from the operators that keep one input. -/
structure IsDiskMonoid (F : DiskOperators r × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : Prop where
  /-- Changes of the simplicial degree act by weak equivalences. -/
  isWeakEquivalence_degrees : ∀ (p : ℕ) {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (K : (Fin k → SimplexCategory)ᵒᵖ),
    IsWeakEquivalence (F.map ((DiskOperators.degrees r p).map φ ×ₘ 𝟙 K))
  /-- The value at `p` inputs is the product of `p` values at one input. -/
  isWeakEquivalence_keep : ∀ (p : ℕ) (L : SimplexCategoryᵒᵖ) (K : (Fin k → SimplexCategory)ᵒᵖ),
    IsWeakEquivalence
      (Limits.Pi.lift fun i : Fin p => F.map ((DiskOperators.keep r i).app L ×ₘ 𝟙 K))

end HigherTangle

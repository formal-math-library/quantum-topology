import Canon.Lemmas.HigherCat.ArrowFunctor
import Canon.Lemmas.Tangle.Higher.LittleDisks.Placement

/-!
# Placements with the empty ones as their unit

The walls without disks form the unit of the placements of little disks.  With this unit the
placements are a functor of the operators to diagrams on the product of the arrow with the
multi-indices, which is how deloopings with their units are given.

## Main definitions

* `HigherTangle.DiskOperators.noInput r`: the functor that forgets the inputs.
* `HigherTangle.pointedPlacements m`: the placements with their unit.
-/

open CategoryTheory

namespace HigherTangle

variable {r l p : ℕ}

/-- There is one operator to no outputs. -/
instance : Unique (DiskOperator r l p 0) where
  default := ⟨fun _ => none, fun _ _ _ _ _ h => by cases h⟩
  uniq f := DiskOperator.ext (funext fun i => by
    cases h : f.part i with
    | none => rfl
    | some x => exact x.1.elim0)

namespace DiskOperators

/-- The functor on the category of operators that forgets the inputs. -/
def noInput (r : ℕ) : DiskOperators r ⥤ DiskOperators r where
  obj a := (a.1, 0)
  map {a b} (f : Hom a b) := (⟨f.1, default⟩ : Hom (r := r) (a.1, 0) (b.1, 0))
  map_id _ := Hom.ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Hom.ext rfl (Subsingleton.elim _ _)

/-- The operators to no outputs, as a natural transformation. -/
def toNoInput (r : ℕ) : 𝟭 (DiskOperators r) ⟶ noInput r where
  app a := (⟨𝟙 a.1, default⟩ : Hom (r := r) a (a.1, 0))
  naturality {a b} (f : Hom a b) :=
    Hom.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
      (Subsingleton.elim (α := DiskOperator r b.1.len a.2 0) _ _)

end DiskOperators

/-- The placements of little disks with the walls without disks as their unit: a functor of the
operators with values in the diagrams on the product of the arrow with the multi-indices. -/
noncomputable def pointedPlacements (m : ℕ) :
    (DiskOperators m)ᵒᵖ ⥤ Fin 2 × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (ComposableArrows.mk₁ (Functor.whiskerRight (NatTrans.op (DiskOperators.toNoInput m))
    (placements m))).flip ⋙ Functor.uncurry

end HigherTangle

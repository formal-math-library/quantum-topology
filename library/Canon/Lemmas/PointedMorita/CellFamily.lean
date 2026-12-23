import Canon.InfinityCat.FinPointed
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Data.Real.Basic

/-!
# Families of cells

Let `K` be an object of `Δⁿ`.  A family of disjoint boxes in `ℝⁿ` whose sides in each direction are
equal or disjoint has, in each direction, an ordered set of rows; if `ℝⁿ` is cut by hyperplanes, the
intervals of a row have a label, the numbers of hyperplanes at or below their start and below their
end.  Here are these data without the boxes.

## Main definitions

* `FactorizationHomology.CellFamily K`: finite families of cells with rows and labels, and their
  category.
* `FactorizationHomology.CellFamily.index`: the functor to pointed finite sets.
* `FactorizationHomology.totalMaps`: the morphisms over maps of pointed finite sets that forget
  nothing.
* `FactorizationHomology.CellFamily.restrict`: the family of some of the cells.
-/

universe u

open CategoryTheory InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

/-- The morphisms over a map of pointed finite sets that sends only the base point to the base
point. -/
def totalMaps {C : Type*} [Category C] (p : C ⥤ FinPtd.{u}) : MorphismProperty C :=
  fun _ _ f => ∀ a, (p.map f a).isSome

instance {C : Type*} [Category C] (p : C ⥤ FinPtd.{u}) : (totalMaps p).IsMultiplicative where
  id_mem X a := by
    rw [p.map_id]
    rfl
  comp_mem f g hf hg a := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hf a)
    rw [p.map_comp]
    change ((p.map f a).bind (p.map g)).isSome
    rw [hb]
    exact hg b

/-- A *family of cells* for the object `K` of `Δⁿ`: finitely many cells, each of which has in every
direction `d` a row, given by a real number of which only the place in the order counts, and a label
`lo ≤ hi`, two elements of `K d`.  The labels depend on the row only and increase from row to row,
and a cell is determined by its rows. -/
structure CellFamily (K : Fin n → SimplexCategory) : Type u where
  /-- The number of cells. -/
  card : ℕ
  /-- The row of a cell in a direction. -/
  row : Fin card → Fin n → ℝ
  /-- The label at the start of a cell in a direction. -/
  lo : Fin card → ∀ d, Fin ((K d).len + 1)
  /-- The label at the end of a cell in a direction. -/
  hi : Fin card → ∀ d, Fin ((K d).len + 1)
  lo_le_hi : ∀ a d, lo a d ≤ hi a d
  lo_eq : ∀ a b d, row a d = row b d → lo a d = lo b d
  hi_eq : ∀ a b d, row a d = row b d → hi a d = hi b d
  hi_le_lo : ∀ a b d, row a d < row b d → hi a d ≤ lo b d
  row_injective : Function.Injective row

namespace CellFamily

variable {K : Fin n → SimplexCategory}

/-- A pointed map is a morphism of families of cells if the labels of a cell lie between those of
its image and the map preserves the order of the rows in every direction. -/
def IsHom (p q : CellFamily.{u} K) (f : Fin p.card → Option (Fin q.card)) : Prop :=
  (∀ a b, f a = some b → ∀ d, q.lo b d ≤ p.lo a d ∧ p.hi a d ≤ q.hi b d) ∧
    ∀ a a' b b', f a = some b → f a' = some b' →
      ∀ d, p.row a d ≤ p.row a' d → q.row b d ≤ q.row b' d

/-- The category of families of cells. -/
instance category : Category.{0} (CellFamily.{u} K) where
  Hom p q := {f : Fin p.card → Option (Fin q.card) // IsHom p q f}
  id p := ⟨some, fun a b h d => by
      obtain rfl := Option.some_injective _ h
      exact ⟨le_rfl, le_rfl⟩, fun a a' b b' h h' d hd => by
      obtain rfl := Option.some_injective _ h
      obtain rfl := Option.some_injective _ h'
      exact hd⟩
  comp f g := ⟨fun a => (f.1 a).bind g.1, fun a c h d => by
      obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨(g.2.1 b c hc d).1.trans (f.2.1 a b hb d).1,
        (f.2.1 a b hb d).2.trans (g.2.1 b c hc d).2⟩,
    fun a a' c c' h h' d hd => by
      obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', hb', hc'⟩ := Option.bind_eq_some_iff.1 h'
      exact g.2.2 b b' c c' hc hc' d (f.2.2 a a' b b' hb hb' d hd)⟩
  id_comp f := Subtype.ext (by funext a; rfl)
  comp_id f := Subtype.ext (by funext a; simp)
  assoc f g h := Subtype.ext (by funext a; simp [Option.bind_assoc])

/-- A morphism of families of cells is determined by its map of indices. -/
@[ext]
theorem hom_ext {p q : CellFamily.{u} K} {f g : p ⟶ q} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

variable (K) in
/-- The functor to pointed finite sets. -/
def index : CellFamily.{u} K ⥤ FinPtd.{u} where
  obj p := FinPtd.of p.card
  map f := f.1

/-- The family of the cells with the indices given by an injective map. -/
def restrict (p : CellFamily.{u} K) {m : ℕ} (i : Fin m ↪ Fin p.card) : CellFamily.{u} K where
  card := m
  row a := p.row (i a)
  lo a := p.lo (i a)
  hi a := p.hi (i a)
  lo_le_hi a := p.lo_le_hi (i a)
  lo_eq a b := p.lo_eq (i a) (i b)
  hi_eq a b := p.hi_eq (i a) (i b)
  hi_le_lo a b := p.hi_le_lo (i a) (i b)
  row_injective := p.row_injective.comp i.injective

/-- The inclusion of some of the cells in all of them. -/
def incl (p : CellFamily.{u} K) {m : ℕ} (i : Fin m ↪ Fin p.card) : p.restrict i ⟶ p :=
  ⟨fun a => some (i a), fun a b h d => by
      obtain rfl := Option.some_injective _ h
      exact ⟨le_rfl, le_rfl⟩, fun a a' b b' h h' d hd => by
      obtain rfl := Option.some_injective _ h
      obtain rfl := Option.some_injective _ h'
      exact hd⟩

end CellFamily

end FactorizationHomology

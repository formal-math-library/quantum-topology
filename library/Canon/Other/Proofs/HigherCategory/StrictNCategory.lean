import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.Order.Fin.Basic

/-!
# Strict `n`-categories

A strict `n`-category is given by the single set of all its cells, a cell of dimension less than
`n` being identified with its identity `n`-cell. For each `k < n` there are the source and target
`k`-cell and the composition of cells along a common `k`-cell.
-/

open CategoryTheory

namespace Canon

/-- The structure of a strict `n`-category on a set of cells `X`: for each `k < n` a source and a
target `k`-cell and a composition along `k`-cells, which is associative and unital, such that the
globular identities and the interchange law hold.


-/
@[ext]
structure StrictNCategory (n : ℕ) (X : Type) where
  /-- The source `k`-cell. -/
  src : Fin n → X → X
  /-- The target `k`-cell. -/
  tgt : Fin n → X → X
  /-- The composite along a `k`-cell, the first argument coming first. -/
  comp : ∀ (k : Fin n) (a b : X), tgt k a = src k b → X
  src_src_of_lt : ∀ {j k : Fin n}, j < k → ∀ a, src j (src k a) = src j a
  src_tgt_of_lt : ∀ {j k : Fin n}, j < k → ∀ a, src j (tgt k a) = src j a
  tgt_src_of_lt : ∀ {j k : Fin n}, j < k → ∀ a, tgt j (src k a) = tgt j a
  tgt_tgt_of_lt : ∀ {j k : Fin n}, j < k → ∀ a, tgt j (tgt k a) = tgt j a
  src_src_of_le : ∀ {j k : Fin n}, j ≤ k → ∀ a, src k (src j a) = src j a
  tgt_src_of_le : ∀ {j k : Fin n}, j ≤ k → ∀ a, tgt k (src j a) = src j a
  src_tgt_of_le : ∀ {j k : Fin n}, j ≤ k → ∀ a, src k (tgt j a) = tgt j a
  tgt_tgt_of_le : ∀ {j k : Fin n}, j ≤ k → ∀ a, tgt k (tgt j a) = tgt j a
  src_comp : ∀ (k : Fin n) a b h, src k (comp k a b h) = src k a
  tgt_comp : ∀ (k : Fin n) a b h, tgt k (comp k a b h) = tgt k b
  src_comp_of_lt : ∀ {k j : Fin n} (hkj : k < j) a b h, src j (comp k a b h) =
    comp k (src j a) (src j b)
      ((tgt_src_of_lt hkj a).trans (h.trans (src_src_of_lt hkj b).symm))
  tgt_comp_of_lt : ∀ {k j : Fin n} (hkj : k < j) a b h, tgt j (comp k a b h) =
    comp k (tgt j a) (tgt j b)
      ((tgt_tgt_of_lt hkj a).trans (h.trans (src_tgt_of_lt hkj b).symm))
  id_comp : ∀ (k : Fin n) a, comp k (src k a) a (tgt_src_of_le (le_refl k) a) = a
  comp_id : ∀ (k : Fin n) a, comp k a (tgt k a) (src_tgt_of_le (le_refl k) a).symm = a
  assoc : ∀ (k : Fin n) a b c (hab : tgt k a = src k b) (hbc : tgt k b = src k c),
    comp k (comp k a b hab) c ((tgt_comp k a b hab).trans hbc) =
      comp k a (comp k b c hbc) (hab.trans (src_comp k b c hbc).symm)
  interchange : ∀ {j k : Fin n}, j < k → ∀ a b c d (hab : tgt k a = src k b)
    (hcd : tgt k c = src k d) (hac : tgt j a = src j c) (hbd : tgt j b = src j d)
    (h : tgt j (comp k a b hab) = src j (comp k c d hcd))
    (h' : tgt k (comp j a c hac) = src k (comp j b d hbd)),
    comp j (comp k a b hab) (comp k c d hcd) h = comp k (comp j a c hac) (comp j b d hbd) h'

/-- A strict `n`-category: a set of cells with the structure of one.

-/
structure StrictNCat (n : ℕ) where
  /-- The cells of all dimensions up to `n`. -/
  Cell : Type
  /-- The sources, targets and composition. -/
  str : StrictNCategory n Cell

namespace StrictNCat

variable {n : ℕ}

/-- A strict functor: a map of cells commuting with sources, targets and composition.

-/
@[ext]
structure Hom (C D : StrictNCat n) where
  /-- The map of cells. -/
  toFun : C.Cell → D.Cell
  map_src : ∀ k a, toFun (C.str.src k a) = D.str.src k (toFun a)
  map_tgt : ∀ k a, toFun (C.str.tgt k a) = D.str.tgt k (toFun a)
  map_comp : ∀ k a b h, toFun (C.str.comp k a b h) = D.str.comp k (toFun a) (toFun b)
    ((map_tgt k a).symm.trans ((congrArg toFun h).trans (map_src k b)))

instance : Category.{0} (StrictNCat n) where
  Hom := Hom
  id C :=
    { toFun := id
      map_src := fun _ _ ↦ rfl
      map_tgt := fun _ _ ↦ rfl
      map_comp := fun _ _ _ _ ↦ rfl }
  comp {_ _ _} F G :=
    { toFun := fun a ↦ G.toFun (F.toFun a)
      map_src := fun k a ↦ by rw [F.map_src, G.map_src]
      map_tgt := fun k a ↦ by rw [F.map_tgt, G.map_tgt]
      map_comp := fun k a b h ↦ by simp only [F.map_comp, G.map_comp] }

variable {C D E : StrictNCat n}

@[ext]
lemma hom_ext {F G : C ⟶ D} (h : ∀ a, F.toFun a = G.toFun a) : F = G :=
  Hom.ext (funext h)

@[simp] lemma id_toFun (a : C.Cell) : (𝟙 C : C ⟶ C).toFun a = a := rfl

@[simp] lemma comp_toFun (F : C ⟶ D) (G : D ⟶ E) (a : C.Cell) :
    (F ≫ G).toFun a = G.toFun (F.toFun a) := rfl

/-- A strict `n`-category is gaunt when its only invertible cells are identities: a
`(k + 1)`-cell with a two-sided inverse for composition along `k`-cells is a `k`-cell.

-/
def IsGaunt (C : StrictNCat n) : Prop :=
  ∀ (k : Fin n) (a : C.Cell), (∀ j, k < j → C.str.src j a = a) →
    (∃ (b : C.Cell) (hab : C.str.tgt k a = C.str.src k b) (hba : C.str.tgt k b = C.str.src k a),
      C.str.comp k a b hab = C.str.src k a ∧ C.str.comp k b a hba = C.str.src k b) →
    C.str.src k a = a

end StrictNCat

end Canon

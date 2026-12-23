/-
Collages without constraints and the points of these.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Chains
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Collages without constraints
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- The compositions and the units of a collage, without associators and unitors. -/
structure PreCollage (k : Type u) [Field k] (P : Type) [Preorder P] where
  /-- The category from `i` to `j`. -/
  hom : ∀ i j : P, i ≤ j → PrCode k
  /-- Composition. -/
  comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    (hom i j h).Obj ⥤ (hom j l h').Obj ⥤ (hom i l (h.trans h')).Obj
  /-- Composition is cocontinuous linear in its second variable. -/
  cocontinuous_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (hom i j h).Obj), IsCocontinuousLinear k ((comp h h').obj X)
  /-- Composition is cocontinuous linear in its first variable. -/
  cocontinuous_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (Y : (hom j l h').Obj), IsCocontinuousLinear k ((comp h h').flip.obj Y)
  /-- The unit at a point. -/
  unit : ∀ i : P, (hom i i le_rfl).Obj

namespace PreCollage

variable (B : PreCollage k P)

/-- The category from `i` to `j`. -/
abbrev Cell (i j : P) (h : i ≤ j) : Type (u + 1) := (B.hom i j h).Obj

/-- Composition of objects. -/
abbrev mul {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    B.Cell i l (h.trans h') :=
  ((B.comp h h').obj X).obj Y

/-- Composition of isomorphisms. -/
@[simps!]
def mulIso {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h} (f : X ≅ X')
    {Y Y' : B.Cell j l h'} (g : Y ≅ Y') : B.mul h h' X Y ≅ B.mul h h' X' Y' where
  hom := bimap (B.comp h h') f.hom g.hom
  inv := bimap (B.comp h h') f.inv g.inv
  hom_inv_id := by rw [bimap_comp, f.hom_inv_id, g.hom_inv_id, bimap_id]
  inv_hom_id := by rw [bimap_comp, f.inv_hom_id, g.inv_hom_id, bimap_id]

end PreCollage

/-- A point of the compositions and the units of a collage over a family `x` of indices: cells with
comparisons for composites and units. -/
structure PrePoint (B : PreCollage k P) {R : Type} [Preorder R] (x : R →o P) where
  /-- The cells. -/
  cell : ∀ (s t : R) (h : s ≤ t), B.Cell (x s) (x t) (x.monotone h)
  /-- Their composites. -/
  compIso : ∀ {s t u : R} (h : s ≤ t) (h' : t ≤ u),
    B.mul (x.monotone h) (x.monotone h') (cell s t h) (cell t u h') ≅ cell s u (h.trans h')
  /-- Over a point the cell is the unit. -/
  unitIso : ∀ s, B.unit (x s) ≅ cell s s le_rfl

namespace PrePoint

variable {B : PreCollage k P} {R S : Type} [Preorder R] [Preorder S] {x : R →o P}
  (w w' : PrePoint B x)

/-- The restriction of a point along a monotone map. -/
def restrict (t : S →o R) : PrePoint B (x.comp t) where
  cell s s' h := w.cell (t s) (t s') (t.monotone h)
  compIso h h' := w.compIso (t.monotone h) (t.monotone h')
  unitIso s := w.unitIso (t s)

variable {w w'} in
/-- A family of morphisms of cells is a morphism of points if it is compatible with the comparisons
for composites and units. -/
structure IsHom (φ : ∀ (s t : R) (h : s ≤ t), w.cell s t h ⟶ w'.cell s t h) : Prop where
  /-- Compatibility with composites. -/
  comp : ∀ {s t u : R} (h : s ≤ t) (h' : t ≤ u),
    (w.compIso h h').hom ≫ φ s u (h.trans h') =
      bimap (B.comp (x.monotone h) (x.monotone h')) (φ s t h) (φ t u h') ≫ (w'.compIso h h').hom
  /-- Compatibility with units. -/
  unit : ∀ s, (w.unitIso s).hom ≫ φ s s le_rfl = (w'.unitIso s).hom

/-- The composite of two morphisms to successive cells of a point, as a morphism to the cell of the
point over both steps. -/
def star {s t u : R} (h : s ≤ t) (h' : t ≤ u) {X : B.Cell (x s) (x t) (x.monotone h)}
    {Y : B.Cell (x t) (x u) (x.monotone h')} (a : X ⟶ w.cell s t h) (b : Y ⟶ w.cell t u h') :
    B.mul (x.monotone h) (x.monotone h') X Y ⟶ w.cell s u (h.trans h') :=
  bimap (B.comp (x.monotone h) (x.monotone h')) a b ≫ (w.compIso h h').hom

variable {w w'} {s t u : R} {h : s ≤ t} {h' : t ≤ u} {X X' : B.Cell (x s) (x t) (x.monotone h)}
    {Y Y' : B.Cell (x t) (x u) (x.monotone h')}

/-- The composite of two morphisms to cells is natural. -/
@[reassoc]
theorem bimap_star (f : X ⟶ X') (g : Y ⟶ Y') (a : X' ⟶ w.cell s t h) (b : Y' ⟶ w.cell t u h') :
    bimap (B.comp (x.monotone h) (x.monotone h')) f g ≫ w.star h h' a b =
      w.star h h' (f ≫ a) (g ≫ b) := by
  rw [star, bimap_comp_assoc]
  rfl

/-- The composite of two morphisms to cells is natural in the first variable. -/
@[simp, reassoc]
theorem map_app_star (f : X ⟶ X') (a : X' ⟶ w.cell s t h) (b : Y ⟶ w.cell t u h') :
    ((B.comp (x.monotone h) (x.monotone h')).map f).app Y ≫ w.star h h' a b =
      w.star h h' (f ≫ a) b := by
  simpa [bimap] using bimap_star f (𝟙 Y) a b

/-- The composite of two morphisms to cells is natural in the second variable. -/
@[simp, reassoc]
theorem map_star (g : Y ⟶ Y') (a : X ⟶ w.cell s t h) (b : Y' ⟶ w.cell t u h') :
    ((B.comp (x.monotone h) (x.monotone h')).obj X).map g ≫ w.star h h' a b =
      w.star h h' a (g ≫ b) := by
  simpa [bimap] using bimap_star (𝟙 X) g a b

variable (w) in
/-- The composite of a cell and a morphism to a cell. -/
theorem star_id_left (b : Y ⟶ w.cell t u h') : w.star h h' (𝟙 _) b =
    ((B.comp (x.monotone h) (x.monotone h')).obj _).map b ≫ (w.compIso h h').hom := by
  simp [star, bimap]

variable (w) in
/-- The composite of a morphism to a cell and a cell. -/
theorem star_id_right (a : X ⟶ w.cell s t h) : w.star h h' a (𝟙 _) =
    ((B.comp (x.monotone h) (x.monotone h')).map a).app _ ≫ (w.compIso h h').hom := by
  simp [star, bimap]

variable (w) in
/-- The composite of two cells. -/
theorem star_id : w.star h h' (𝟙 _) (𝟙 _) = (w.compIso h h').hom := by
  simp [star, bimap]

/-- The composite of two invertible morphisms to cells is invertible. -/
instance (a : X ⟶ w.cell s t h) (b : Y ⟶ w.cell t u h') [IsIso a] [IsIso b] :
    IsIso (w.star h h' a b) := by
  unfold star bimap
  infer_instance

/-- Morphisms of points respect composites of morphisms to cells. -/
theorem IsHom.star_comp {φ : ∀ (s t : R) (h : s ≤ t), w.cell s t h ⟶ w'.cell s t h}
    (hφ : IsHom φ) (a : X ⟶ w.cell s t h) (b : Y ⟶ w.cell t u h') :
    w.star h h' a b ≫ φ s u (h.trans h') = w'.star h h' (a ≫ φ s t h) (b ≫ φ t u h') := by
  rw [star, Category.assoc, hφ.comp, ← Category.assoc, bimap_comp]
  rfl

end PrePoint

end BraidedDualizability.TensModel

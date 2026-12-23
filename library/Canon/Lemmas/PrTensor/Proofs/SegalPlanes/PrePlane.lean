/-
Planes without constraints and the points of these.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Collage
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# Planes without constraints
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- The compositions and the units of a plane, without constraints. -/
structure PrePlane (k : Type u) [Field k] (P Q : Type) [Preorder P] [Preorder Q] where
  /-- The categories, compositions and units over two points of `Q`. -/
  row : ∀ p q : Q, p ≤ q → PreCollage k P
  /-- Composition along `Q`. -/
  vcomp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i j : P) (h : i ≤ j),
    (row p q g).Cell i j h ⥤ (row q r g').Cell i j h ⥤ (row p r (g.trans g')).Cell i j h
  /-- Composition along `Q` is cocontinuous linear in its second variable. -/
  vcocontinuous_left : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i j : P) (h : i ≤ j)
    (X : (row p q g).Cell i j h), IsCocontinuousLinear k ((vcomp g g' i j h).obj X)
  /-- Composition along `Q` is cocontinuous linear in its first variable. -/
  vcocontinuous_right : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i j : P) (h : i ≤ j)
    (Y : (row q r g').Cell i j h), IsCocontinuousLinear k ((vcomp g g' i j h).flip.obj Y)
  /-- The units along `Q`. -/
  vunit : ∀ (p : Q) (i j : P) (h : i ≤ j), (row p p le_rfl).Cell i j h

namespace PrePlane

variable (B : PrePlane k P Q)

/-- The category of a box. -/
abbrev Cell (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) : Type (u + 1) :=
  (B.row p q g).Cell i j h

/-- The categories, compositions and units over two points of `P`. -/
@[reducible]
def col (i j : P) (h : i ≤ j) : PreCollage k Q where
  hom p q g := (B.row p q g).hom i j h
  comp g g' := B.vcomp g g' i j h
  cocontinuous_left g g' := B.vcocontinuous_left g g' i j h
  cocontinuous_right g g' := B.vcocontinuous_right g g' i j h
  unit p := B.vunit p i j h

end PrePlane

/-- A point of the compositions and the units of a plane over two families of indices. -/
structure PrePlanePoint (B : PrePlane k P Q) {R S : Type} [Preorder R] [Preorder S] (x : R →o P)
    (y : S →o Q) where
  /-- The points of the rows. -/
  row : ∀ (u v : S) (g : u ≤ v), PrePoint (B.row (y u) (y v) (y.monotone g)) x
  /-- The composites of the cells along `Q`. -/
  vcompIso : ∀ {u v r : S} (g : u ≤ v) (g' : v ≤ r) (s t : R) (h : s ≤ t),
    ((B.vcomp (y.monotone g) (y.monotone g') _ _ (x.monotone h)).obj
      ((row u v g).cell s t h)).obj ((row v r g').cell s t h) ≅ (row u r (g.trans g')).cell s t h
  /-- Over a point of `Q` the cell is the unit along `Q`. -/
  vunitIso : ∀ (u : S) (s t : R) (h : s ≤ t),
    B.vunit (y u) _ _ (x.monotone h) ≅ (row u u le_rfl).cell s t h

namespace PrePlanePoint

variable {B : PrePlane k P Q} {R S R' S' : Type} [Preorder R] [Preorder S] [Preorder R']
  [Preorder S'] {x : R →o P} {y : S →o Q} (w w' : PrePlanePoint B x y)

/-- The cell over a box. -/
abbrev cell (s t : R) (h : s ≤ t) (u v : S) (g : u ≤ v) :
    B.Cell (x s) (x t) (x.monotone h) (y u) (y v) (y.monotone g) :=
  (w.row u v g).cell s t h

/-- The point of a column. -/
@[reducible]
def col (s t : R) (h : s ≤ t) : PrePoint (B.col (x s) (x t) (x.monotone h)) y where
  cell u v g := w.cell s t h u v g
  compIso g g' := w.vcompIso g g' s t h
  unitIso u := w.vunitIso u s t h

/-- The restriction of a point along monotone maps. -/
def restrict (f : R' →o R) (e : S' →o S) : PrePlanePoint B (x.comp f) (y.comp e) where
  row u v g := (w.row (e u) (e v) (e.monotone g)).restrict f
  vcompIso g g' s t h := w.vcompIso (e.monotone g) (e.monotone g') (f s) (f t) (f.monotone h)
  vunitIso u s t h := w.vunitIso (e u) (f s) (f t) (f.monotone h)

variable {w w'} in
/-- A family of morphisms of cells is a morphism of points if it is compatible with the comparisons
for both compositions and both families of units. -/
structure IsHom (φ : ∀ s t h u v g, w.cell s t h u v g ⟶ w'.cell s t h u v g) : Prop where
  /-- The rows are morphisms. -/
  row : ∀ u v g, PrePoint.IsHom (w := w.row u v g) (w' := w'.row u v g) fun s t h => φ s t h u v g
  /-- The columns are morphisms. -/
  col : ∀ s t h, PrePoint.IsHom (w := w.col s t h) (w' := w'.col s t h) fun u v g => φ s t h u v g

variable {w w'} {s s' s'' : R} {h : s ≤ s'} {h' : s' ≤ s''} {u v r : S} {g : u ≤ v} {g' : v ≤ r}

variable (w) in
/-- The composite along `P` of two morphisms to cells. -/
def star (h : s ≤ s') (h' : s' ≤ s'') (g : u ≤ v)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    {Y : B.Cell (x s') (x s'') (x.monotone h') (y u) (y v) (y.monotone g)}
    (a : X ⟶ w.cell s s' h u v g) (b : Y ⟶ w.cell s' s'' h' u v g) :
    (B.row (y u) (y v) (y.monotone g)).mul (x.monotone h) (x.monotone h') X Y ⟶
      w.cell s s'' (h.trans h') u v g :=
  (w.row u v g).star h h' a b

variable (w) in
/-- The composite along `Q` of two morphisms to cells. -/
def vstar (h : s ≤ s') (g : u ≤ v) (g' : v ≤ r)
    {X : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
    {Y : B.Cell (x s) (x s') (x.monotone h) (y v) (y r) (y.monotone g')}
    (a : X ⟶ w.cell s s' h u v g) (b : Y ⟶ w.cell s s' h v r g') :
    ((B.vcomp (y.monotone g) (y.monotone g') _ _ (x.monotone h)).obj X).obj Y ⟶
      w.cell s s' h u r (g.trans g') :=
  (w.col s s' h).star g g' a b

variable (w) in
/-- The composite along `P` of two cells. -/
theorem star_id (h : s ≤ s') (h' : s' ≤ s'') (g : u ≤ v) :
    w.star h h' g (𝟙 _) (𝟙 _) = ((w.row u v g).compIso h h').hom :=
  (w.row u v g).star_id

variable (w) in
/-- The composite along `Q` of two cells. -/
theorem vstar_id (h : s ≤ s') (g : u ≤ v) (g' : v ≤ r) :
    w.vstar h g g' (𝟙 _) (𝟙 _) = (w.vcompIso g g' s s' h).hom :=
  (w.col s s' h).star_id

section

variable {X X' : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
  {Y Y' : B.Cell (x s') (x s'') (x.monotone h') (y u) (y v) (y.monotone g)}
  (a : X' ⟶ w.cell s s' h u v g) (b : Y' ⟶ w.cell s' s'' h' u v g)

@[reassoc]
theorem bimap_star (f : X ⟶ X') (e : Y ⟶ Y') :
    bimap ((B.row (y u) (y v) (y.monotone g)).comp (x.monotone h) (x.monotone h')) f e ≫
      w.star h h' g a b = w.star h h' g (f ≫ a) (e ≫ b) :=
  PrePoint.bimap_star f e a b

@[simp, reassoc]
theorem map_app_star (f : X ⟶ X') (b : Y ⟶ w.cell s' s'' h' u v g) :
    (((B.row (y u) (y v) (y.monotone g)).comp (x.monotone h) (x.monotone h')).map f).app Y ≫
      w.star h h' g a b = w.star h h' g (f ≫ a) b :=
  PrePoint.map_app_star f a b

@[simp, reassoc]
theorem map_star (e : Y ⟶ Y') (a : X ⟶ w.cell s s' h u v g) :
    (((B.row (y u) (y v) (y.monotone g)).comp (x.monotone h) (x.monotone h')).obj X).map e ≫
      w.star h h' g a b = w.star h h' g a (e ≫ b) :=
  PrePoint.map_star e a b

instance [IsIso a] [IsIso b] : IsIso (w.star h h' g a b) :=
  inferInstanceAs (IsIso ((w.row u v g).star h h' a b))

theorem IsHom.star_comp {φ : ∀ s t h u v g, w.cell s t h u v g ⟶ w'.cell s t h u v g}
    (hφ : IsHom φ) : w.star h h' g a b ≫ φ _ _ (h.trans h') _ _ g =
      w'.star h h' g (a ≫ φ _ _ h _ _ g) (b ≫ φ _ _ h' _ _ g) :=
  (hφ.row u v g).star_comp a b

end

section

variable {X X' : B.Cell (x s) (x s') (x.monotone h) (y u) (y v) (y.monotone g)}
  {Y Y' : B.Cell (x s) (x s') (x.monotone h) (y v) (y r) (y.monotone g')}
  (a : X' ⟶ w.cell s s' h u v g) (b : Y' ⟶ w.cell s s' h v r g')

@[reassoc]
theorem bimap_vstar (f : X ⟶ X') (e : Y ⟶ Y') :
    bimap (B.vcomp (y.monotone g) (y.monotone g') _ _ (x.monotone h)) f e ≫ w.vstar h g g' a b =
      w.vstar h g g' (f ≫ a) (e ≫ b) :=
  PrePoint.bimap_star (w := w.col s s' h) f e a b

instance [IsIso a] [IsIso b] : IsIso (w.vstar h g g' a b) :=
  inferInstanceAs (IsIso ((w.col s s' h).star g g' a b))

theorem IsHom.vstar_comp {φ : ∀ s t h u v g, w.cell s t h u v g ⟶ w'.cell s t h u v g}
    (hφ : IsHom φ) : w.vstar h g g' a b ≫ φ _ _ h _ _ (g.trans g') =
      w'.vstar h g g' (a ≫ φ _ _ h _ _ g) (b ≫ φ _ _ h _ _ g') :=
  (hφ.col s s' h).star_comp a b

end

end PrePlanePoint

end BraidedDualizability.BrTensModel

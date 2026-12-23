import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Order.Hom.Basic

/-!
# Homotopy coherent simplices

Let a category have path objects with two ends and resolutions.  A homotopy coherent simplex has an
object at every vertex, a morphism of resolutions on every edge, a path on every triangle, a square
of paths on every tetrahedron, and a cube for every five vertices.  It is unital: the identity of a
vertex is an identity, and paths and squares with such an edge at an end are constant.

## Main definitions

* `Supplements.IdentificationSpace.PathData W`: path objects and resolutions.
* `Supplements.IdentificationSpace.PathSimplex D I`: the simplices with vertices `I`.
* `Supplements.IdentificationSpace.PathCocone σ Z`: the cocones from a simplex to an object.
-/

universe v u

open CategoryTheory

namespace Supplements.IdentificationSpace

/-- Path objects with their ends and constant paths, and resolutions. Squares of paths lift uniquely
along every morphism once their sides are lifted. Morphisms from resolutions, and paths of such,
lift to resolutions. -/
structure PathData (W : Type u) [Category.{v} W] where
  /-- The path objects. -/
  P : W ⥤ W
  /-- The start of a path. -/
  src (Z : W) : P.obj Z ⟶ Z
  /-- The end of a path. -/
  tgt (Z : W) : P.obj Z ⟶ Z
  /-- Constant paths. -/
  const (Z : W) : Z ⟶ P.obj Z
  map_src {Z Z' : W} (g : Z ⟶ Z') : P.map g ≫ src Z' = src Z ≫ g
  map_tgt {Z Z' : W} (g : Z ⟶ Z') : P.map g ≫ tgt Z' = tgt Z ≫ g
  const_map {Z Z' : W} (g : Z ⟶ Z') : const Z ≫ P.map g = g ≫ const Z'
  const_src (Z : W) : const Z ≫ src Z = 𝟙 Z
  const_tgt (Z : W) : const Z ≫ tgt Z = 𝟙 Z
  /-- The resolutions. -/
  Q : W → W
  /-- The projection of a resolution. -/
  ε (Z : W) : Q Z ⟶ Z
  exists_lift {X Z : W} (x : Q X ⟶ Z) : ∃ y : Q X ⟶ Q Z, y ≫ ε Z = x
  exists_lift_path {X Z : W} (x : Q X ⟶ P.obj Z) (a b : Q X ⟶ Q Z) (ha : a ≫ ε Z = x ≫ src Z)
    (hb : b ≫ ε Z = x ≫ tgt Z) :
    ∃ y : Q X ⟶ P.obj (Q Z), y ≫ src _ = a ∧ y ≫ tgt _ = b ∧ y ≫ P.map (ε Z) = x
  existsUnique_lift_square {Y Z Z' : W} (f : Z ⟶ Z') (x : Y ⟶ P.obj (P.obj Z'))
    (a b c d : Y ⟶ P.obj Z) (hac : a ≫ src Z = c ≫ src Z)
    (had : a ≫ tgt Z = d ≫ src Z) (hbc : b ≫ src Z = c ≫ tgt Z)
    (hbd : b ≫ tgt Z = d ≫ tgt Z) (ha : a ≫ P.map f = x ≫ src _)
    (hb : b ≫ P.map f = x ≫ tgt _) (hc : c ≫ P.map f = x ≫ P.map (src _))
    (hd : d ≫ P.map f = x ≫ P.map (tgt _)) :
    ∃! y : Y ⟶ P.obj (P.obj Z), y ≫ src _ = a ∧ y ≫ tgt _ = b ∧
      y ≫ P.map (src _) = c ∧ y ≫ P.map (tgt _) = d ∧ y ≫ P.map (P.map f) = x

namespace PathData

variable {W : Type u} [Category.{v} W] (D : PathData W) {Y Y' Z Z' : W}

attribute [reassoc (attr := simp)] map_src map_tgt const_map const_src const_tgt

/-- The image of a commutative square. -/
theorem map_eq {A B C E : W} {f : A ⟶ B} {g : B ⟶ E} {h : A ⟶ C} {k : C ⟶ E} (e : f ≫ g = h ≫ k) :
    D.P.map f ≫ D.P.map g = D.P.map h ≫ D.P.map k :=
  (D.P.map_comp f g).symm.trans ((congrArg D.P.map e).trans (D.P.map_comp h k))

@[reassoc (attr := simp)]
theorem map_map_src (g : Z ⟶ Z') :
    D.P.map (D.P.map g) ≫ D.P.map (D.src Z') = D.P.map (D.src Z) ≫ D.P.map g := by
  rw [← D.P.map_comp, map_src, D.P.map_comp]

@[reassoc (attr := simp)]
theorem map_map_tgt (g : Z ⟶ Z') :
    D.P.map (D.P.map g) ≫ D.P.map (D.tgt Z') = D.P.map (D.tgt Z) ≫ D.P.map g := by
  rw [← D.P.map_comp, map_tgt, D.P.map_comp]

@[reassoc (attr := simp)]
theorem map_map_map_src (g : Z ⟶ Z') :
    D.P.map (D.P.map (D.P.map g)) ≫ D.P.map (D.P.map (D.src Z')) =
      D.P.map (D.P.map (D.src Z)) ≫ D.P.map (D.P.map g) := by
  rw [← D.P.map_comp, map_map_src, D.P.map_comp]

@[reassoc (attr := simp)]
theorem map_map_map_tgt (g : Z ⟶ Z') :
    D.P.map (D.P.map (D.P.map g)) ≫ D.P.map (D.P.map (D.tgt Z')) =
      D.P.map (D.P.map (D.tgt Z)) ≫ D.P.map (D.P.map g) := by
  rw [← D.P.map_comp, map_map_tgt, D.P.map_comp]

/-- Six squares that are the sides of a cube. -/
def IsCube (a b c d e f : Y ⟶ D.P.obj (D.P.obj Z)) : Prop :=
  ∃ w : Y ⟶ D.P.obj (D.P.obj (D.P.obj Z)), w ≫ D.src _ = a ∧ w ≫ D.tgt _ = b ∧
    w ≫ D.P.map (D.src _) = c ∧ w ≫ D.P.map (D.tgt _) = d ∧
    w ≫ D.P.map (D.P.map (D.src _)) = e ∧ w ≫ D.P.map (D.P.map (D.tgt _)) = f

variable {D} {a b c d e f : Y ⟶ D.P.obj (D.P.obj Z)}

/-- The image of a cube. -/
theorem IsCube.map (h : D.IsCube a b c d e f) (g : Z ⟶ Z') :
    D.IsCube (a ≫ D.P.map (D.P.map g)) (b ≫ D.P.map (D.P.map g)) (c ≫ D.P.map (D.P.map g))
      (d ≫ D.P.map (D.P.map g)) (e ≫ D.P.map (D.P.map g)) (f ≫ D.P.map (D.P.map g)) := by
  obtain ⟨w, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨w ≫ D.P.map (D.P.map (D.P.map g)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp

/-- Squares are determined by their sides and their image under a morphism. -/
theorem square_ext {a b : Y ⟶ D.P.obj (D.P.obj Z)} (g : Z ⟶ Z')
    (h₁ : a ≫ D.src _ = b ≫ D.src _) (h₂ : a ≫ D.tgt _ = b ≫ D.tgt _)
    (h₃ : a ≫ D.P.map (D.src _) = b ≫ D.P.map (D.src _))
    (h₄ : a ≫ D.P.map (D.tgt _) = b ≫ D.P.map (D.tgt _))
    (h : a ≫ D.P.map (D.P.map g) = b ≫ D.P.map (D.P.map g)) : a = b :=
  (D.existsUnique_lift_square g (a ≫ D.P.map (D.P.map g)) (a ≫ D.src _) (a ≫ D.tgt _)
    (a ≫ D.P.map (D.src _)) (a ≫ D.P.map (D.tgt _)) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).unique ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, h.symm⟩

/-- Cubes are determined by their sides. -/
theorem cube_ext {w w' : Y ⟶ D.P.obj (D.P.obj (D.P.obj Z))}
    (h₁ : w ≫ D.src _ = w' ≫ D.src _) (h₂ : w ≫ D.tgt _ = w' ≫ D.tgt _)
    (h₃ : w ≫ D.P.map (D.src _) = w' ≫ D.P.map (D.src _))
    (h₄ : w ≫ D.P.map (D.tgt _) = w' ≫ D.P.map (D.tgt _))
    (h₅ : w ≫ D.P.map (D.P.map (D.src _)) = w' ≫ D.P.map (D.P.map (D.src _))) :
    w = w' :=
  square_ext (D.src Z) h₁ h₂ h₃ h₄ h₅

/-- The sides of six squares fit together as those of a cube. -/
structure IsBoundary (a b c d e f : Y ⟶ D.P.obj (D.P.obj Z)) : Prop where
  ac : a ≫ D.src _ = c ≫ D.src _
  ad : a ≫ D.tgt _ = d ≫ D.src _
  bc : b ≫ D.src _ = c ≫ D.tgt _
  bd : b ≫ D.tgt _ = d ≫ D.tgt _
  ae : a ≫ D.P.map (D.src _) = e ≫ D.src _
  be : b ≫ D.P.map (D.src _) = e ≫ D.tgt _
  ce : c ≫ D.P.map (D.src _) = e ≫ D.P.map (D.src _)
  de : d ≫ D.P.map (D.src _) = e ≫ D.P.map (D.tgt _)
  af : a ≫ D.P.map (D.tgt _) = f ≫ D.src _
  bf : b ≫ D.P.map (D.tgt _) = f ≫ D.tgt _
  cf : c ≫ D.P.map (D.tgt _) = f ≫ D.P.map (D.src _)
  df : d ≫ D.P.map (D.tgt _) = f ≫ D.P.map (D.tgt _)

/-- Squares that fit together are the sides of a cube if their images under a morphism are. -/
theorem IsBoundary.isCube (h : IsBoundary a b c d e f) (g : Z ⟶ Z')
    (h' : D.IsCube (a ≫ D.P.map (D.P.map g)) (b ≫ D.P.map (D.P.map g)) (c ≫ D.P.map (D.P.map g))
      (d ≫ D.P.map (D.P.map g)) (e ≫ D.P.map (D.P.map g)) (f ≫ D.P.map (D.P.map g))) :
    D.IsCube a b c d e f := by
  obtain ⟨x, ha, hb, hc, hd, he, hf⟩ := h'
  obtain ⟨y, ⟨hya, hyb, hyc, hyd, hy⟩, -⟩ := D.existsUnique_lift_square (D.P.map g) x a b c d
    h.ac h.ad h.bc h.bd ha.symm hb.symm hc.symm hd.symm
  refine ⟨y, hya, hyb, hyc, hyd, square_ext g ?_ ?_ ?_ ?_ ?_, square_ext g ?_ ?_ ?_ ?_ ?_⟩
  · rw [← h.ae, ← hya, Category.assoc, Category.assoc, map_src]
  · rw [← h.be, ← hyb, Category.assoc, Category.assoc, map_tgt]
  · rw [← h.ce, ← hyc, Category.assoc, Category.assoc, map_map_src]
  · rw [← h.de, ← hyd, Category.assoc, Category.assoc, map_map_tgt]
  · rw [← he, ← hy, Category.assoc, Category.assoc, map_map_map_src]
  · rw [← h.af, ← hya, Category.assoc, Category.assoc, map_src]
  · rw [← h.bf, ← hyb, Category.assoc, Category.assoc, map_tgt]
  · rw [← h.cf, ← hyc, Category.assoc, Category.assoc, map_map_src]
  · rw [← h.df, ← hyd, Category.assoc, Category.assoc, map_map_tgt]
  · rw [← hf, ← hy, Category.assoc, Category.assoc, map_map_map_tgt]

end PathData

variable {W : Type u} [Category.{v} W] (D : PathData W)

/-- A homotopy coherent simplex with vertices `I`. -/
structure PathSimplex (I : Type) [Preorder I] where
  /-- The objects. -/
  obj : I → W
  /-- The morphisms of resolutions. -/
  hom {i j : I} (p : i ≤ j) : D.Q (obj i) ⟶ D.Q (obj j)
  /-- The paths. -/
  path {i j l : I} (p : i ≤ j) (q : j ≤ l) : D.Q (obj i) ⟶ D.P.obj (D.Q (obj l))
  path_src {i j l : I} (p : i ≤ j) (q : j ≤ l) : path p q ≫ D.src _ = hom p ≫ hom q
  path_tgt {i j l : I} (p : i ≤ j) (q : j ≤ l) : path p q ≫ D.tgt _ = hom (p.trans q)
  /-- The squares. -/
  square {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    D.Q (obj i) ⟶ D.P.obj (D.P.obj (D.Q (obj m)))
  square_src {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    square p q r ≫ D.src _ = hom p ≫ path q r
  square_tgt {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    square p q r ≫ D.tgt _ = path (p.trans q) r
  square_map_src {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    square p q r ≫ D.P.map (D.src _) = path p q ≫ D.P.map (hom r)
  square_map_tgt {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    square p q r ≫ D.P.map (D.tgt _) = path p (q.trans r)
  cube {i j l m n : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    D.IsCube (hom p ≫ square q r s) (square (p.trans q) r s) (path p q ≫ D.P.map (path r s))
      (square p (q.trans r) s) (square p q r ≫ D.P.map (D.P.map (hom s))) (square p q (r.trans s))
  hom_refl (i : I) : hom (le_refl i) = 𝟙 _
  path_refl_left {i j : I} (p : i ≤ j) : path (le_refl i) p = hom p ≫ D.const _
  path_refl_right {i j : I} (p : i ≤ j) : path p (le_refl j) = hom p ≫ D.const _
  square_refl_left {i j l : I} (p : i ≤ j) (q : j ≤ l) :
    square (le_refl i) p q = path p q ≫ D.const _
  square_refl_right {i j l : I} (p : i ≤ j) (q : j ≤ l) :
    square p q (le_refl l) = path p q ≫ D.P.map (D.const _)

attribute [reassoc (attr := simp)] PathSimplex.path_src PathSimplex.path_tgt PathSimplex.square_src
  PathSimplex.square_tgt PathSimplex.square_map_src PathSimplex.square_map_tgt

variable {D}

/-- A cocone from a homotopy coherent simplex to an object. -/
structure PathCocone {I : Type} [Preorder I] (σ : PathSimplex D I) (Z : W) where
  /-- The morphisms from the resolutions. -/
  hom (i : I) : D.Q (σ.obj i) ⟶ Z
  /-- The paths. -/
  path {i j : I} (p : i ≤ j) : D.Q (σ.obj i) ⟶ D.P.obj Z
  path_src {i j : I} (p : i ≤ j) : path p ≫ D.src _ = σ.hom p ≫ hom j
  path_tgt {i j : I} (p : i ≤ j) : path p ≫ D.tgt _ = hom i
  /-- The squares. -/
  square {i j l : I} (p : i ≤ j) (q : j ≤ l) : D.Q (σ.obj i) ⟶ D.P.obj (D.P.obj Z)
  square_src {i j l : I} (p : i ≤ j) (q : j ≤ l) :
    square p q ≫ D.src _ = σ.hom p ≫ path q
  square_tgt {i j l : I} (p : i ≤ j) (q : j ≤ l) : square p q ≫ D.tgt _ = path (p.trans q)
  square_map_src {i j l : I} (p : i ≤ j) (q : j ≤ l) :
    square p q ≫ D.P.map (D.src _) = σ.path p q ≫ D.P.map (hom l)
  square_map_tgt {i j l : I} (p : i ≤ j) (q : j ≤ l) :
    square p q ≫ D.P.map (D.tgt _) = path p
  cube {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    D.IsCube (σ.hom p ≫ square q r) (square (p.trans q) r) (σ.path p q ≫ D.P.map (path r))
      (square p (q.trans r)) (σ.square p q r ≫ D.P.map (D.P.map (hom m))) (square p q)
  path_refl (i : I) : path (le_refl i) = hom i ≫ D.const _
  square_refl {i j : I} (p : i ≤ j) : square (le_refl i) p = path p ≫ D.const _

attribute [reassoc (attr := simp)] PathCocone.path_src PathCocone.path_tgt PathCocone.square_src
  PathCocone.square_tgt PathCocone.square_map_src PathCocone.square_map_tgt

namespace PathSimplex

variable {I J : Type} [Preorder I] [Preorder J]

/-- Simplices with equal objects, morphisms, paths and squares are equal. -/
theorem ext' {σ τ : PathSimplex D I} (h : σ.obj = τ.obj)
    (h₁ : ∀ {i j : I} (p : i ≤ j), HEq (σ.hom p) (τ.hom p))
    (h₂ : ∀ {i j l : I} (p : i ≤ j) (q : j ≤ l), HEq (σ.path p q) (τ.path p q))
    (h₃ : ∀ {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (σ.square p q r) (τ.square p q r)) : σ = τ := by
  obtain ⟨X, F, a, _, _, s, _, _, _, _, _, _, _, _, _, _⟩ := σ
  obtain ⟨X', F', a', _, _, s', _, _, _, _, _, _, _, _, _, _⟩ := τ
  dsimp only at h h₁ h₂ h₃
  subst h
  obtain rfl : @F = @F' := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₁ p)
  obtain rfl : @a = @a' := funext fun _ => funext fun _ => funext fun _ =>
    funext fun p => funext fun q => eq_of_heq (h₂ p q)
  obtain rfl : @s = @s' := funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    funext fun p => funext fun q => funext fun r => eq_of_heq (h₃ p q r)
  rfl

/-- The simplex reindexed along a monotone map. -/
def pullback (σ : PathSimplex D I) (f : J →o I) : PathSimplex D J where
  obj i := σ.obj (f i)
  hom p := σ.hom (f.monotone p)
  path p q := σ.path (f.monotone p) (f.monotone q)
  path_src p q := σ.path_src (f.monotone p) (f.monotone q)
  path_tgt p q := σ.path_tgt (f.monotone p) (f.monotone q)
  square p q r := σ.square (f.monotone p) (f.monotone q) (f.monotone r)
  square_src p q r := σ.square_src (f.monotone p) (f.monotone q) (f.monotone r)
  square_tgt p q r := σ.square_tgt (f.monotone p) (f.monotone q) (f.monotone r)
  square_map_src p q r := σ.square_map_src (f.monotone p) (f.monotone q) (f.monotone r)
  square_map_tgt p q r := σ.square_map_tgt (f.monotone p) (f.monotone q) (f.monotone r)
  cube p q r s := σ.cube (f.monotone p) (f.monotone q) (f.monotone r) (f.monotone s)
  hom_refl i := σ.hom_refl (f i)
  path_refl_left p := σ.path_refl_left (f.monotone p)
  path_refl_right p := σ.path_refl_right (f.monotone p)
  square_refl_left p q := σ.square_refl_left (f.monotone p) (f.monotone q)
  square_refl_right p q := σ.square_refl_right (f.monotone p) (f.monotone q)

end PathSimplex

namespace PathCocone

variable {I J : Type} [Preorder I] [Preorder J] {σ : PathSimplex D I} {Z Z' : W}

/-- Cocones with equal morphisms, paths and squares are equal. -/
theorem ext' {c d : PathCocone σ Z} (h₁ : ∀ i, c.hom i = d.hom i)
    (h₂ : ∀ {i j : I} (p : i ≤ j), c.path p = d.path p)
    (h₃ : ∀ {i j l : I} (p : i ≤ j) (q : j ≤ l), c.square p q = d.square p q) : c = d := by
  obtain ⟨F, a, _, _, s, _, _, _, _, _, _, _⟩ := c
  obtain ⟨F', a', _, _, s', _, _, _, _, _, _, _⟩ := d
  dsimp only at h₁ h₂ h₃
  obtain rfl : F = F' := funext h₁
  obtain rfl : @a = @a' := funext fun _ => funext fun _ => funext fun p => h₂ p
  obtain rfl : @s = @s' := funext fun _ => funext fun _ => funext fun _ =>
    funext fun p => funext fun q => h₃ p q
  rfl

/-- The cocone reindexed along a monotone map. -/
def pullback (c : PathCocone σ Z) (f : J →o I) : PathCocone (σ.pullback f) Z where
  hom i := c.hom (f i)
  path p := c.path (f.monotone p)
  path_src p := c.path_src (f.monotone p)
  path_tgt p := c.path_tgt (f.monotone p)
  square p q := c.square (f.monotone p) (f.monotone q)
  square_src p q := c.square_src (f.monotone p) (f.monotone q)
  square_tgt p q := c.square_tgt (f.monotone p) (f.monotone q)
  square_map_src p q := c.square_map_src (f.monotone p) (f.monotone q)
  square_map_tgt p q := c.square_map_tgt (f.monotone p) (f.monotone q)
  cube p q r := c.cube (f.monotone p) (f.monotone q) (f.monotone r)
  path_refl i := c.path_refl (f i)
  square_refl p := c.square_refl (f.monotone p)

/-- The image of a cocone under a morphism. -/
def map (c : PathCocone σ Z) (g : Z ⟶ Z') : PathCocone σ Z' where
  hom i := c.hom i ≫ g
  path p := c.path p ≫ D.P.map g
  path_src p := by simp
  path_tgt p := by simp
  square p q := c.square p q ≫ D.P.map (D.P.map g)
  square_src p q := by simp
  square_tgt p q := by simp
  square_map_src p q := by simp
  square_map_tgt p q := by simp
  cube p q r := by simpa using (c.cube p q r).map g
  path_refl i := by simp [c.path_refl]
  square_refl p := by simp [c.square_refl]

theorem map_id (c : PathCocone σ Z) : c.map (𝟙 Z) = c :=
  ext' (by simp [map]) (by simp [map]) (by simp [map])

theorem map_comp {Z'' : W} (c : PathCocone σ Z) (g : Z ⟶ Z') (g' : Z' ⟶ Z'') :
    c.map (g ≫ g') = (c.map g).map g' :=
  ext' (by simp [map]) (by simp [map]) (by simp [map])

end PathCocone

end Supplements.IdentificationSpace

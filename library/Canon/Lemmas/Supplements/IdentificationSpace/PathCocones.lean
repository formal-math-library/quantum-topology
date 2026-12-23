import Canon.Lemmas.Supplements.IdentificationSpace.PathSimplices

/-!
# The cocones of a simplex with a last vertex

The paths of a cocone to the morphism from the last vertex form a cocone to the path object.  Its
ends are the cocone itself and the image of the cocone to the last vertex.

## Main definitions

* `Supplements.IdentificationSpace.PathSimplex.lastCocone`: the cocone to the last vertex.
* `Supplements.IdentificationSpace.PathCocone.toPaths`: the cocone to the path object.
-/

universe v u

open CategoryTheory

namespace Supplements.IdentificationSpace

variable {W : Type u} [Category.{v} W] {D : PathData W} {I : Type} [Preorder I]
  {σ : PathSimplex D I} {Z Z' : W} {b : I} (hb : ∀ i, i ≤ b)

variable (σ) in
/-- The cocone to the last vertex of a simplex. -/
def PathSimplex.lastCocone : PathCocone σ (D.Q (σ.obj b)) where
  hom i := σ.hom (hb i)
  path p := σ.path p (hb _)
  path_src p := σ.path_src p (hb _)
  path_tgt p := σ.path_tgt p (hb _)
  square p q := σ.square p q (hb _)
  square_src p q := σ.square_src p q (hb _)
  square_tgt p q := σ.square_tgt p q (hb _)
  square_map_src p q := σ.square_map_src p q (hb _)
  square_map_tgt p q := σ.square_map_tgt p q (hb _)
  cube p q r := σ.cube p q r (hb _)
  path_refl i := σ.path_refl_left (hb i)
  square_refl p := σ.square_refl_left p (hb _)

namespace PathCocone

variable (c : PathCocone σ Z)

/-- The cube on the last vertex and three others. -/
noncomputable def cubeMap {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    D.Q (σ.obj i) ⟶ D.P.obj (D.P.obj (D.P.obj Z)) :=
  (c.cube p q r).choose

section

variable {i j l m : I} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m)

@[reassoc (attr := simp)]
theorem cubeMap_src : c.cubeMap p q r ≫ D.src _ = σ.hom p ≫ c.square q r :=
  (c.cube p q r).choose_spec.1

@[reassoc (attr := simp)]
theorem cubeMap_tgt : c.cubeMap p q r ≫ D.tgt _ = c.square (p.trans q) r :=
  (c.cube p q r).choose_spec.2.1

@[reassoc (attr := simp)]
theorem cubeMap_map_src :
    c.cubeMap p q r ≫ D.P.map (D.src _) = σ.path p q ≫ D.P.map (c.path r) :=
  (c.cube p q r).choose_spec.2.2.1

@[reassoc (attr := simp)]
theorem cubeMap_map_tgt : c.cubeMap p q r ≫ D.P.map (D.tgt _) = c.square p (q.trans r) :=
  (c.cube p q r).choose_spec.2.2.2.1

@[reassoc (attr := simp)]
theorem cubeMap_map_map_src : c.cubeMap p q r ≫ D.P.map (D.P.map (D.src _)) =
    σ.square p q r ≫ D.P.map (D.P.map (c.hom m)) :=
  (c.cube p q r).choose_spec.2.2.2.2.1

@[reassoc (attr := simp)]
theorem cubeMap_map_map_tgt :
    c.cubeMap p q r ≫ D.P.map (D.P.map (D.tgt _)) = c.square p q :=
  (c.cube p q r).choose_spec.2.2.2.2.2

theorem eq_cubeMap {w : D.Q (σ.obj i) ⟶ D.P.obj (D.P.obj (D.P.obj Z))}
    (h₁ : w ≫ D.src _ = σ.hom p ≫ c.square q r) (h₂ : w ≫ D.tgt _ = c.square (p.trans q) r)
    (h₃ : w ≫ D.P.map (D.src _) = σ.path p q ≫ D.P.map (c.path r))
    (h₄ : w ≫ D.P.map (D.tgt _) = c.square p (q.trans r))
    (h₅ : w ≫ D.P.map (D.P.map (D.src _)) = σ.square p q r ≫ D.P.map (D.P.map (c.hom m))) :
    w = c.cubeMap p q r :=
  PathData.cube_ext (h₁.trans (c.cubeMap_src p q r).symm) (h₂.trans (c.cubeMap_tgt p q r).symm)
    (h₃.trans (c.cubeMap_map_src p q r).symm) (h₄.trans (c.cubeMap_map_tgt p q r).symm)
    (h₅.trans (c.cubeMap_map_map_src p q r).symm)

theorem cubeMap_refl : c.cubeMap (le_refl i) p q = c.square p q ≫ D.const _ := by
  refine (c.eq_cubeMap _ _ _ ?_ ?_ ?_ ?_ ?_).symm
  all_goals simp [σ.hom_refl, σ.path_refl_left, σ.square_refl_left, c.square_refl]

end

/-- The paths of a cocone to the morphism from the last vertex. -/
noncomputable def toPaths : PathCocone σ (D.P.obj Z) where
  hom i := c.path (hb i)
  path p := c.square p (hb _)
  path_src p := c.square_src p (hb _)
  path_tgt p := c.square_tgt p (hb _)
  square p q := c.cubeMap p q (hb _)
  square_src p q := c.cubeMap_src p q (hb _)
  square_tgt p q := c.cubeMap_tgt p q (hb _)
  square_map_src p q := c.cubeMap_map_src p q (hb _)
  square_map_tgt p q := c.cubeMap_map_tgt p q (hb _)
  cube {i j l m} p q r := by
    refine PathData.IsBoundary.isCube ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (D.src Z) ?_
    case refine_7 =>
      simp [D.map_eq (c.square_src r (hb m))]
    case refine_11 =>
      simp [← D.P.map_comp]
    case refine_13 =>
      have h := D.map_eq (D.map_eq (c.path_src (hb m)))
      simpa [h, D.map_eq (c.square_map_src r (hb m))] using (σ.cube p q r (hb m)).map (c.hom b)
    all_goals simp
  path_refl i := c.square_refl (hb i)
  square_refl p := c.cubeMap_refl p (hb _)

/-- The end of the paths of a cocone. -/
theorem toPaths_tgt : (c.toPaths hb).map (D.tgt Z) = c :=
  ext' (fun i => c.path_tgt (hb i)) (fun p => c.square_map_tgt p (hb _))
    fun p q => c.cubeMap_map_map_tgt p q (hb _)

/-- The start of the paths of a cocone. -/
theorem toPaths_src : (c.toPaths hb).map (D.src Z) = (σ.lastCocone hb).map (c.hom b) :=
  ext' (fun i => c.path_src (hb i)) (fun p => c.square_map_src p (hb _))
    fun p q => c.cubeMap_map_map_src p q (hb _)

/-- The paths of the image of a cocone. -/
theorem toPaths_map (g : Z ⟶ Z') : (c.toPaths hb).map (D.P.map g) = (c.map g).toPaths hb := by
  refine ext' (fun _ => rfl) (fun _ => rfl) fun {i j l} p q =>
    (c.map g).eq_cubeMap p q (hb l) ?_ ?_ ?_ ?_ ?_
  all_goals simp [toPaths, map]

end PathCocone

end Supplements.IdentificationSpace

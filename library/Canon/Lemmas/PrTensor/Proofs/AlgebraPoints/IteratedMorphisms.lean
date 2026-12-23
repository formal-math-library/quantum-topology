/-
Iterated spaces of morphisms of multi-simplicial spaces.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.CellSpaces

/-!
# Iterated spaces of morphisms

The morphisms between two objects of a multi-simplicial space form a multi-simplicial space, and so
do the morphisms between two of these, and so on.  The points of such an iterated space are points
of the first one with fixed ends in some directions.

## Main definitions and results

* `PrTensor.AlgebraPoints.CellSpace`: iterated spaces of morphisms, with their inclusions.
* `PrTensor.AlgebraPoints.CellSpace.refl`, `PrTensor.AlgebraPoints.CellSpace.hom`: the whole space,
  and the morphisms between two objects of such a space.
* `PrTensor.AlgebraPoints.CellSpace.map_point_hom`: the ends of a morphism.
-/

universe u

open CategoryTheory Opposite Simplicial Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)

namespace PrTensor.AlgebraPoints

/-- A multi-simplicial space *of cells* of another one: its points are points of the other one, at
multi-indices that depend on theirs, and its cells are cells of the other one. -/
structure CellSpace {N r : ℕ} (X : MultiSimplicialSpace.{u} N) (Z : MultiSimplicialSpace.{u} r)
    where
  /-- The multi-indices of the points. -/
  index : MultiSimplex r ⥤ MultiSimplex N
  /-- The inclusion of the points. -/
  incl : Z ⟶ index.op ⋙ X
  /-- The cells are cells of the other space. -/
  isCellInclusion ⦃k : MultiSimplex r⦄ ⦃H : SSet.{u}⦄ {m : H ⟶ Z.obj (op k)} :
    IsCellInclusion Z m → IsCellInclusion X (k := index.obj k) (m ≫ incl.app (op k))

namespace CellSpace

variable {N r : ℕ} {X : MultiSimplicialSpace.{u} N}

/-- A multi-simplicial space as one of cells of itself. -/
def refl (X : MultiSimplicialSpace.{u} N) : CellSpace X X where
  index := 𝟭 _
  incl := { app := fun k => 𝟙 (X.obj k) }
  isCellInclusion _ _ _ h := h

/-- The morphisms between two objects of a space of cells are cells. -/
def hom {Z : MultiSimplicialSpace.{u} (r + 1)} (c : CellSpace X Z) (x y : Z.Object) :
    CellSpace X (Hom x y) where
  index :=
    { obj := fun k => c.index.obj ((MultiSimplex.cons r).obj (⦋1⦌, k))
      map := fun f => c.index.map ((MultiSimplex.cons r).map (𝟙 _, f))
      map_id := fun k => by
        rw [← c.index.map_id]
        exact congrArg _ ((MultiSimplex.cons r).map_id (⦋1⦌, k))
      map_comp := fun f g => by
        rw [← c.index.map_comp, ← (MultiSimplex.cons r).map_comp]
        rfl }
  incl :=
    { app := fun k => (homι x y).app k ≫ c.incl.app (op ((MultiSimplex.cons r).obj (⦋1⦌, k.unop)))
      naturality := fun k k' f => by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((homι x y).naturality f)).trans
          ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
        exact congrArg (_ ≫ ·) (c.incl.naturality
          ((MultiSimplex.cons r).map (X := (⦋1⦌, k'.unop)) (Y := (⦋1⦌, k.unop)) (𝟙 _, f.unop)).op) }
  isCellInclusion _ _ _ h := c.isCellInclusion h.hom

section Objects

variable {Z : MultiSimplicialSpace.{u} r} (c : CellSpace X Z)

/-- The objects of a space of cells are cells. -/
theorem isCellInclusion_incl : IsCellInclusion X (k := c.index.obj (MultiSimplex.zero r))
    (c.incl.app (op (MultiSimplex.zero r))) :=
  c.isCellInclusion (isCellInclusion_zero _)

/-- The point of an object of a space of cells. -/
abbrev point (z : Z.Object) : (X.obj (op (c.index.obj (MultiSimplex.zero r)))) _⦋0⦌ :=
  (c.incl.app (op (MultiSimplex.zero r))).app _ z

end Objects

/-- The ends of a morphism between two objects of a space of cells. -/
theorem map_point_hom {Z : MultiSimplicialSpace.{u} (r + 1)} (c : CellSpace X Z) {x y : Z.Object}
    (z : (Hom x y).Object) (p : Fin 2) :
    (X.map (c.index.map ((MultiSimplex.cons r).map (X := (⦋0⦌, MultiSimplex.zero r))
      (Y := (⦋1⦌, MultiSimplex.zero r)) (SimplexCategory.δ p, 𝟙 _))).op).app _
        ((c.hom x y).point z) = (X.map (c.index.map (MultiSimplex.toZero
          ((MultiSimplex.cons r).obj (⦋0⦌, MultiSimplex.zero r)))).op).app _
            (c.point (![y, x] p)) := by
  have h {l l' : MultiSimplex (r + 1)} (f : l' ⟶ l) (a : (Z.obj (op l)) _⦋0⦌) :
      (X.map (c.index.map f).op).app _ ((c.incl.app (op l)).app _ a) =
        (c.incl.app (op l')).app _ ((Z.map f.op).app _ a) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) a) (c.incl.naturality f.op)).symm
  exact (h _ _).trans ((congrArg _ (Supplements.slice_map_eq_objectSimplex z p)).trans
    (h _ _).symm)

end CellSpace

end PrTensor.AlgebraPoints

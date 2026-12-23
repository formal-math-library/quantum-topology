import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal

/-!
# Higher morphisms as cells of the ambient space

A morphism in an iterated space of morphisms is a cell of the ambient multi-simplicial space, of
degree one in as many directions as its dimension. Maps of multi-simplicial spaces, among them the
faces in the first direction and the projections and product of pairs in a diagram over finite
pointed sets, act on these cells, which is how composites along lower cells and monoidal products
of higher morphisms are compared.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace

namespace MultiSimplicialSpace

/-- A 2-morphism as an element of the space of cells of bidegree `(1, 1)`. -/
def cell {n : ℕ} {X : MultiSimplicialSpace (n + 2)} {x y : X.Object} {f g : (Hom x y).Object}
    (u : (Hom f g).Object) : Simplices (X.slice.obj (op ⦋1⦌)) 1 :=
  ((homι x y).app _).app _ u.1

/-- A 3-morphism as an element of the space of cells of tridegree `(1, 1, 1)`. -/
def cell₃ {n : ℕ} {X : MultiSimplicialSpace (n + 3)} {x y : X.Object} {f g : (Hom x y).Object}
    {u v : (Hom f g).Object} (w : (Hom u v).Object) :
    Simplices ((X.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1 :=
  Object.map (sliceMap (sliceMap (homι x y) _) _) (cell w)

/-- A 4-morphism as an element of the space of cells of degree `1` in four directions. -/
def cell₄ {n : ℕ} {X : MultiSimplicialSpace (n + 4)} {x y : X.Object} {f g : (Hom x y).Object}
    {u v : (Hom f g).Object} {p q : (Hom u v).Object} (w : (Hom p q).Object) :
    Simplices (((X.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1 :=
  Object.map (sliceMap (sliceMap (sliceMap (homι x y) _) _) _) (cell₃ w)

/-- The `i`-th face map between the spaces of simplices in the first direction. -/
abbrev faceMap {n a : ℕ} (X : MultiSimplicialSpace (n + 1)) (i : Fin (a + 2)) :
    X.slice.obj (op ⦋a + 1⦌) ⟶ X.slice.obj (op ⦋a⦌) :=
  X.slice.map (SimplexCategory.δ i).op

/-- The action of a map on cells of degree `1`. -/
abbrev mapCell₁ {n : ℕ} {Y Z : MultiSimplicialSpace (n + 1)} (F : Y ⟶ Z) :
    Simplices Y 1 → Simplices Z 1 :=
  Object.map (sliceMap F _)

/-- The action of a map on cells of bidegree `(1, 1)`. -/
abbrev mapCell₂ {n : ℕ} {Y Z : MultiSimplicialSpace (n + 2)} (F : Y ⟶ Z) :
    Simplices (Y.slice.obj (op ⦋1⦌)) 1 → Simplices (Z.slice.obj (op ⦋1⦌)) 1 :=
  mapCell₁ (sliceMap F _)

/-- The action of a map on cells of tridegree `(1, 1, 1)`. -/
abbrev mapCell₃ {n : ℕ} {Y Z : MultiSimplicialSpace (n + 3)} (F : Y ⟶ Z) :
    Simplices ((Y.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1 →
      Simplices ((Z.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1 :=
  mapCell₂ (sliceMap F _)

/-- The action of a map on cells of degree `1` in four directions. -/
abbrev mapCell₄ {n : ℕ} {Y Z : MultiSimplicialSpace (n + 4)} (F : Y ⟶ Z) :
    Simplices (((Y.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1 →
      Simplices (((Z.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1 :=
  mapCell₃ (sliceMap F _)

/-- The 2-morphism `w` is, up to a path, the composite along an object of `u` and `v`: the middle
face of a prism with these horizontal faces between the simplices `s` and `t`. -/
def IsPastedAlong {n : ℕ} {X : MultiSimplicialSpace (n + 2)} {x y z : X.Object}
    {f f' : (Hom x y).Object} {g g' : (Hom y z).Object}
    {h h' : (Hom x z).Object} (s t : X.Simplices 2) (u : (Hom f f').Object)
    (v : (Hom g g').Object) (w : (Hom h h').Object) : Prop :=
  ∃ (W : Simplices (X.slice.obj (op ⦋2⦌)) 1) (w' : (Hom h h').Object),
    IsPrism W (cell u) (cell v) s t ∧ horizontalFace 1 W = cell w' ∧
      SSet.π₀.mk w' = SSet.π₀.mk w

end MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ} (A : GammaSpace (n + 1))

/-- The first of the two components of a pair. -/
def pairFst : A.level 2 ⟶ A.level 1 := A.levelMap (SegalGamma.proj 2 0)

/-- The second of the two components of a pair. -/
def pairSnd : A.level 2 ⟶ A.level 1 := A.levelMap (SegalGamma.proj 2 1)

/-- The product of a pair: both points go to the single one. -/
def pairMul : A.level 2 ⟶ A.level 1 :=
  A.levelMap ⟨fun _ : Fin 2 ↦ some (0 : Fin 1)⟩

end GammaSpace

end Canon

/-
The Khovanov flow category as Lipshitz and Sarkar define it.
-/
import Canon.Published3.Khovanov.FlowInterval
import Canon.StatementNotions.FlowCategory
import Mathlib.Topology.Covering.Basic

/-!
# The Khovanov flow category of Lipshitz and Sarkar

Lipshitz and Sarkar build the Khovanov flow category of a link diagram from spaces that they attach
to the decorated resolution configurations of the diagram, by induction on the index.  Each space is
a covering of a space of morphisms of the cube flow category, whose faces consist of composites.  In
index one it is a point, in index two it is an interval or two intervals, and the ladybug matching
says which ends belong together.  Here these requirements are stated for a topological category over
the cube flow category.

## Main definitions

* `StatementNotions.IsCubicalFlowCategory P`: a cubical flow category.
* `StatementNotions.IsKhovanovFlowCategory D o J P e`: a Khovanov flow category of a diagram.
-/

universe u

open CategoryTheory Diagram KhovanovB

namespace StatementNotions

/-- The topological category `C` is a **cubical flow category** with the functor `P` to the cube
flow category.  Its grading is the number of ones of the vertex of an object.

This is Definition 3.21 of Lawson, Lipshitz and Sarkar, *Khovanov homotopy type, Burnside category,
and products*, with the definition of a flow category written out.  The spaces of morphisms get
their structure of manifolds with corners from the permutohedra that they cover. -/
structure IsCubicalFlowCategory {n : ℕ} {C : Type u} [Category.{u} C]
    [∀ x y : C, TopologicalSpace (x ⟶ y)] (P : C ⥤ CubeFlowCategory.{u} n) : Prop where
  /-- There are finitely many objects. -/
  finite : Finite C
  /-- The spaces of morphisms are compact. -/
  compactSpace (x y : C) : CompactSpace (x ⟶ y)
  /-- The composition is continuous. -/
  continuous_comp (x y z : C) : Continuous fun f : (x ⟶ y) × (y ⟶ z) => f.1 ≫ f.2
  /-- A morphism between objects over the same vertex is an identity. -/
  eq_id {x y : C} (f : x ⟶ y) (h : P.obj x = P.obj y) : (⟨y, f⟩ : Σ y : C, x ⟶ y) = ⟨x, 𝟙 x⟩
  /-- On the morphisms from `x` to `y` the functor is a covering map. -/
  isCoveringMap (x y : C) : IsCoveringMap fun f : x ⟶ y => P.map f
  /-- The faces of a space of morphisms are the disjoint unions of the spaces of composites: a
  morphism over a composite through the vertex `w` is a composite through one object over `w`, in
  one way. -/
  existsUnique_comp {x y : C} (f : x ⟶ y) {w : CubeFlowCategory.{u} n} (g : P.obj x ⟶ w)
    (h : w ⟶ P.obj y) (e : g ≫ h = P.map f) :
    ∃! p : Σ z : C, (x ⟶ z) × (z ⟶ y), P.obj p.1 = w ∧ p.2.1 ≫ p.2.2 = f

/-- The Khovanov generators of the oriented diagram `(D, o)` whose quantum grading lies in `J`. -/
abbrev KhovanovGenerator (D : PD) (o : D.Orientation) (J : Set ℤ) : Type :=
  {x : EnhancedState D // x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
    2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J}

/-- The topological category `C` is a **Khovanov flow category** of the oriented diagram `(D, o)`,
for the set `J` of quantum gradings, with the functor `P` to the cube flow category and the
bijection `e` from its objects to the Khovanov generators.

This is Definition 5.3 of Lipshitz and Sarkar, *A Khovanov stable homotopy type*.  The space of
morphisms from `x` to `y` is the source's `M(D_L(v) ∖ D_L(u), x|, y|)`, if `x` lies over `u` and `y`
over `v`.  The conditions on a cubical flow category are its conditions (RM-1) to (RM-4).  The
spaces of index one and two are those of its sections 5.3 and 5.4; the spaces of higher index are
determined by their boundary.  For the set `J` of all integers the category is the source's
`C_K(L)`. -/
structure IsKhovanovFlowCategory (D : PD) (o : D.Orientation) (J : Set ℤ) {C : Type}
    [Category.{0} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    (P : C ⥤ CubeFlowCategory.{0} D.numCrossings) (e : C ≃ KhovanovGenerator D o J) : Prop
    extends IsCubicalFlowCategory P where
  /-- An object lies over the vertex of its generator. -/
  vertex_eq (x : C) : (P.obj x).vertex = ⟨(e x).1.state⟩
  /-- The space from `x` to `y` over an edge of the cube is a point if `x` occurs in the Khovanov
  differential of `y`, and it is empty otherwise. -/
  hom_edge {x y : C} {c : D.Crossing} (hc : (e y).1.state c = false)
    (hx : (e x).1.state = Function.update (e y).1.state c true) :
    Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ differentialCoeff D (e x).1 (e y).1 ≠ 0)
  /-- Over a two-dimensional face of the cube, at the crossings `a` and `b` of the state `s`, the
  space from `x` to `y` consists of intervals.  Two composites that are the ends of one interval are
  the ends of an interval by the rule of the source, with the ladybug matching. -/
  isFlowInterval {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false)
    (hb : s b = false) {w : D.Circle s → Bool} {l : D.Circle (Function.update s a true) → Bool}
    {l' : D.Circle (Function.update s b true) → Bool} {x z z' y : C}
    (hx : (e x).1.state = Function.update (Function.update s a true) b true)
    (hz : (e z).1 = ⟨_, l⟩) (hz' : (e z').1 = ⟨_, l'⟩) (hy : (e y).1 = ⟨s, w⟩) (f : x ⟶ z)
    (g : z ⟶ y) (f' : x ⟶ z') (g' : z' ⟶ y)
    (h : connectedComponent (f ≫ g) = connectedComponent (f' ≫ g')) :
    Published3.IsFlowInterval D s a b w l l' (e x).1

end StatementNotions

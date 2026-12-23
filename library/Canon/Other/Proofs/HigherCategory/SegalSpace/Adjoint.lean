import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Adjoints in a multi-simplicial model of an `(∞, n)`-category

Adjunctions between `1`-morphisms live in the homotopy 2-category. They are written out here
with simplices that have the required faces exactly, so that no coherence isomorphism is chosen:
composites are `2`-simplices, the associator is a `3`-simplex, a whiskering is a prism.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- The `2`-simplex `σ` exhibits `h` as a composite of `f` and then `g`. -/
def IsComposite {X : MultiSimplicialSpace (n + 1)} {x y z : X.Object} (f : (Hom x y).Object)
    (g : (Hom y z).Object) (h : (Hom x z).Object) (σ : X.Simplices 2) : Prop :=
  face 2 σ = f.1 ∧ face 0 σ = g.1 ∧ face 1 σ = h.1

variable {X : MultiSimplicialSpace (n + 2)}

/-- An edge in the second direction seen through a map in the first one: the horizontal face
`i` of a prism. -/
def horizontalFace {a b : ℕ} (i : Fin (a + 2)) (W : Simplices (X.slice.obj (op ⦋a + 1⦌)) b) :
    Simplices (X.slice.obj (op ⦋a⦌)) b :=
  Object.map (sliceMap (X.slice.map (SimplexCategory.δ i).op) (op ⦋b⦌)) W

/-- The identity `2`-morphism of a `1`-morphism, as an element of `X_{1, 1}`. -/
def identityCell {x y : X.Object} (f : (Hom x y).Object) :
    Simplices (X.slice.obj (op ⦋1⦌)) 1 :=
  degenerate f.1 _

/-- A prism `W ∈ X_{2, 1}` with the given horizontal faces `first` (on the edge `01`) and
`second` (on the edge `12`), and with the `2`-simplices `s` and `t` as its two ends. -/
def IsPrism (W : Simplices (X.slice.obj (op ⦋2⦌)) 1)
    (first second : Simplices (X.slice.obj (op ⦋1⦌)) 1) (s t : X.Simplices 2) : Prop :=
  horizontalFace 2 W = first ∧ horizontalFace 0 W = second ∧
    face 1 W = degenerate s _ ∧ face 0 W = degenerate t _

/-- The `2`-morphisms `U` and then `V` compose to the identity of the `1`-morphism `f` in the
homotopy 2-category: some composite of them is a `2`-morphism from `f` to `f` in the path
component of the identity. -/
def ComposesToIdentity {x y : X.Object} (f : (Hom x y).Object)
    (U V : Simplices (X.slice.obj (op ⦋1⦌)) 1) : Prop :=
  ∃ (P : Simplices (X.slice.obj (op ⦋1⦌)) 2) (w : (Hom f f).Object),
    face 2 P = U ∧ face 0 P = V ∧ face 1 P = ((homι x y).app _).app _ w.1 ∧
      SSet.π₀.mk w = SSet.π₀.mk (identity f)

/-- `f : x ⟶ y` is left adjoint to `g : y ⟶ x` in the homotopy 2-category: there are composites
`b` of `f` then `g` and `a` of `g` then `f`, a unit `u : id_x ⟶ b` and a counit `v : a ⟶ id_y`,
such that the two triangle composites are identities.



-/
def IsAdjointPair {x y : X.Object} (f : (Hom x y).Object) (g : (Hom y x).Object) : Prop :=
  ∃ (b : (Hom x x).Object) (a : (Hom y y).Object) (β α : X.Simplices 2)
    (u : (Hom (identity x) b).Object) (v : (Hom a (identity y)).Object),
    IsComposite f g b β ∧ IsComposite g f a α ∧
    (∃ (T : X.Simplices 3) (W V : Simplices (X.slice.obj (op ⦋2⦌)) 1),
      face 3 T = β ∧ face 0 T = α ∧
      IsPrism W (((homι x x).app _).app _ u.1) (identityCell f) (degeneracy 0 f.1) (face 1 T) ∧
      IsPrism V (identityCell f) (((homι y y).app _).app _ v.1) (face 2 T) (degeneracy 1 f.1) ∧
      ComposesToIdentity f (horizontalFace 1 W) (horizontalFace 1 V)) ∧
    (∃ (T : X.Simplices 3) (W V : Simplices (X.slice.obj (op ⦋2⦌)) 1),
      face 3 T = α ∧ face 0 T = β ∧
      IsPrism W (identityCell g) (((homι x x).app _).app _ u.1) (degeneracy 1 g.1) (face 2 T) ∧
      IsPrism V (((homι y y).app _).app _ v.1) (identityCell g) (face 1 T) (degeneracy 0 g.1) ∧
      ComposesToIdentity g (horizontalFace 1 W) (horizontalFace 1 V))

/-- Every `1`-morphism has a right adjoint and a left adjoint in the homotopy 2-category.



-/
def HasAdjointsForOneMorphisms (X : MultiSimplicialSpace (n + 2)) : Prop :=
  ∀ (x y : X.Object) (f : (Hom x y).Object),
    (∃ g : (Hom y x).Object, IsAdjointPair f g) ∧ ∃ g : (Hom y x).Object, IsAdjointPair g f

/-- An `(∞, n)`-category has adjoints when, for each `0 < k < n`, it admits adjoints for
`k`-morphisms: for `k = 1` every `1`-morphism has both adjoints, and for `k > 1` every space of
morphisms admits adjoints for `(k - 1)`-morphisms.



-/
def HasAdjoints : ∀ {n : ℕ}, MultiSimplicialSpace n → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, X => HasAdjointsForOneMorphisms X ∧ ∀ x y : X.Object, HasAdjoints (Hom x y)

end MultiSimplicialSpace

end Canon

import Canon.Lemmas.StateSum.Bend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The symmetry of the label model of a category under an exchange of two neighbouring vertices

Let `tr` be a cyclic family of linear forms on the endomorphisms of a linear monoidal category
and `D : StateSum.TraceDual tr A A'` duality data compatible with it.  Exchanging two
neighbouring vertices of a tetrahedron reverses one edge, which replaces its object `A` by `A'`,
and turns a positive tetrahedron into a negative one.  Six identities say that the weight of the
new tetrahedron is the weight of the old one, evaluated on the morphisms of the two triangles
through the reversed edge bent along `D`:

* `negWeight_eq_posWeight_swap01`, `posWeight_eq_negWeight_swap01` (vertices `0, 1`);
* `negWeight_eq_posWeight_swap12`, `posWeight_eq_negWeight_swap12` (vertices `1, 2`);
* `negWeight_eq_posWeight_swap23`, `posWeight_eq_negWeight_swap23` (vertices `2, 3`).

For the vertices `1, 2` the two bent morphisms are composed along the bent factor and the
identity is a zigzag identity; for the other two exchanges the trace moves to another object
and the identity is the adjointness of the bending maps for a cyclic trace.  Both need that the
bending maps are natural, which is proved first.

Given a family `S` of objects, a bijection `star` of the labels and duality data compatible with
`tr` between `S j` and `S (star j)` for every label `j`, the six identities make the label model
`StateSum.categoryLabelModel tr S B B' hB` symmetric under the exchange of two neighbouring
vertices: `StateSum.categoryLabelModel_swapData`.  The maps between the spaces of a triangle
before and after the exchange bend the tensor factor of the reversed edge.  In a spherical
category the duality data come from the duals and the pivotal structure, whence the name of the
file.
-/

open CategoryTheory MonoidalCategory

universe u v w u₁ v₁

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

namespace TraceDual

variable {A A' : C} (D : TraceDual tr A A')

/-! ### Naturality of the bending maps -/

/-- `bendR` of a composite with a morphism into the source. -/
theorem bendR_comp_left {P P' Q : C} (f : P' ⟶ P) (x : P ⟶ Q ⊗ A') :
    D.bendR (f ≫ x) = f ▷ A ≫ D.bendR x := by
  simp [bendR]

/-- `bendR` of a composite with a morphism out of the factor that is not bent. -/
theorem bendR_comp_whiskerRight {P Q Q' : C} (x : P ⟶ Q ⊗ A') (g : Q ⟶ Q') :
    D.bendR (x ≫ g ▷ A') = D.bendR x ≫ g := by
  simp only [bendR, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

/-- `bendR` of a morphism tensored on the left with an object. -/
theorem bendR_whiskerLeft {P Q : C} (Z : C) (x : P ⟶ Q ⊗ A') :
    D.bendR (Z ◁ x ≫ (α_ Z Q A').inv) = (α_ Z P A).hom ≫ Z ◁ D.bendR x := by
  simp [bendR]

/-- `unbendR` of a composite with a morphism out of the target. -/
theorem unbendR_comp_right {P P' Q : C} (y : Q ⊗ A' ⟶ P) (f : P ⟶ P') :
    D.unbendR (y ≫ f) = D.unbendR y ≫ f ▷ A := by
  simp [unbendR]

/-- `unbendR` of a composite with a morphism into the factor that is not bent. -/
theorem unbendR_whiskerRight_comp {P Q Q' : C} (g : Q' ⟶ Q) (y : Q ⊗ A' ⟶ P) :
    D.unbendR (g ▷ A' ≫ y) = g ≫ D.unbendR y := by
  simp only [unbendR, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- `unbendR` of a morphism tensored on the left with an object. -/
theorem unbendR_whiskerLeft {P Q : C} (Z : C) (y : Q ⊗ A' ⟶ P) :
    D.unbendR ((α_ Z Q A').hom ≫ Z ◁ y) = Z ◁ D.unbendR y ≫ (α_ Z P A).inv := by
  simp [unbendR]

/-- `bendL` of a composite with a morphism into the source. -/
theorem bendL_comp_left {R R' Q : C} (f : R' ⟶ R) (x : R ⟶ A' ⊗ Q) :
    D.bendL (f ≫ x) = A ◁ f ≫ D.bendL x := by
  simp [bendL]

/-- `bendL` of a composite with a morphism out of the factor that is not bent. -/
theorem bendL_comp_whiskerLeft {R Q Q' : C} (x : R ⟶ A' ⊗ Q) (g : Q ⟶ Q') :
    D.bendL (x ≫ A' ◁ g) = D.bendL x ≫ g := by
  simp only [bendL, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- `bendL` of a morphism tensored on the right with an object. -/
theorem bendL_whiskerRight {R Q : C} (x : R ⟶ A' ⊗ Q) (Z : C) :
    D.bendL (x ▷ Z ≫ (α_ A' Q Z).hom) = (α_ A R Z).inv ≫ D.bendL x ▷ Z := by
  simp [bendL]

/-- `unbendL` of a composite with a morphism out of the target. -/
theorem unbendL_comp_right {R R' Q : C} (y : A' ⊗ Q ⟶ R) (f : R ⟶ R') :
    D.unbendL (y ≫ f) = D.unbendL y ≫ A ◁ f := by
  simp [unbendL]

/-- `unbendL` of a composite with a morphism into the factor that is not bent. -/
theorem unbendL_whiskerLeft_comp {R Q Q' : C} (g : Q' ⟶ Q) (y : A' ⊗ Q ⟶ R) :
    D.unbendL (A' ◁ g ≫ y) = g ≫ D.unbendL y := by
  simp only [unbendL, MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- `unbendL` of a morphism tensored on the right with an object. -/
theorem unbendL_whiskerRight {R Q : C} (y : A' ⊗ Q ⟶ R) (Z : C) :
    D.unbendL ((α_ A' Q Z).inv ≫ y ▷ Z) = D.unbendL y ▷ Z ≫ (α_ A R Z).hom := by
  simp [unbendL]

/-! ### A bent factor in the middle -/

/-- The bent identities of `A' ⊗ R` and of `Q ⊗ A'`, composed along `A`, give the associator:
a zigzag identity of the pairing `(η, ε)`. -/
theorem whiskerLeft_unbendL_id_comp_bendR_id_whiskerRight (Q R : C) :
    (Q ⊗ A') ◁ D.unbendL (𝟙 (A' ⊗ R)) ≫ (α_ (Q ⊗ A') A (A' ⊗ R)).inv ≫
      D.bendR (𝟙 (Q ⊗ A')) ▷ (A' ⊗ R) = (α_ Q A' R).hom := by
  calc _ = 𝟙 _ ⊗≫ Q ◁ (A' ◁ D.η ≫ (α_ A' A A').inv ≫ D.ε ▷ A') ▷ R ⊗≫ 𝟙 _ := by
        simp only [unbendL, bendR]
        monoidal
    _ = _ := by
        rw [D.zig]
        monoidal

/-- The bent identities of `Q ⊗ A'` and of `A' ⊗ R`, composed along `A`, give the inverse of
the associator: a zigzag identity of the pairing `(η', ε')`. -/
theorem unbendR_id_whiskerRight_comp_whiskerLeft_bendL_id (Q R : C) :
    D.unbendR (𝟙 (Q ⊗ A')) ▷ (A' ⊗ R) ≫ (α_ (Q ⊗ A') A (A' ⊗ R)).hom ≫
      (Q ⊗ A') ◁ D.bendL (𝟙 (A' ⊗ R)) = (α_ Q A' R).inv := by
  calc _ = 𝟙 _ ⊗≫ Q ◁ (D.η' ▷ A' ≫ (α_ A' A A').hom ≫ A' ◁ D.ε') ▷ R ⊗≫ 𝟙 _ := by
        simp only [unbendR, bendL]
        monoidal
    _ = _ := by
        rw [D.zag']
        monoidal

/-- Two morphisms composed along a tensor factor `A'`, the last one of the target of the first
and the first one of the source of the second: bending this factor in both of them does not
change the composite. -/
@[reassoc]
theorem whiskerLeft_unbendL_comp_bendR_whiskerRight {P Q R S : C} (x : P ⟶ Q ⊗ A')
    (y : A' ⊗ R ⟶ S) :
    P ◁ D.unbendL y ≫ (α_ P A S).inv ≫ D.bendR x ▷ S =
      x ▷ R ≫ (α_ Q A' R).hom ≫ Q ◁ y := by
  have hx : D.bendR x = x ▷ A ≫ D.bendR (𝟙 (Q ⊗ A')) := by
    rw [← bendR_comp_left, Category.comp_id]
  have hy : D.unbendL y = D.unbendL (𝟙 (A' ⊗ R)) ≫ A ◁ y := by
    rw [← unbendL_comp_right, Category.id_comp]
  rw [hx, hy, ← D.whiskerLeft_unbendL_id_comp_bendR_id_whiskerRight Q R]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange,
    ← associator_inv_naturality_left_assoc, ← whisker_exchange_assoc]

/-- Two morphisms composed along a tensor factor `A'`, the first one of the target of the first
and the last one of the source of the second: bending this factor in both of them does not
change the composite. -/
@[reassoc]
theorem unbendR_whiskerRight_comp_whiskerLeft_bendL {P Q R S : C} (y : Q ⊗ A' ⟶ P)
    (x : R ⟶ A' ⊗ S) :
    D.unbendR y ▷ R ≫ (α_ P A R).hom ≫ P ◁ D.bendL x =
      Q ◁ x ≫ (α_ Q A' S).inv ≫ y ▷ S := by
  have hy : D.unbendR y = D.unbendR (𝟙 (Q ⊗ A')) ≫ y ▷ A := by
    rw [← unbendR_comp_right, Category.id_comp]
  have hx : D.bendL x = A ◁ x ≫ D.bendL (𝟙 (A' ⊗ S)) := by
    rw [← bendL_comp_left, Category.comp_id]
  rw [hx, hy, ← D.unbendR_id_whiskerRight_comp_whiskerLeft_bendL_id Q S]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc]

end TraceDual

/-! ### The six symmetries of the tetrahedron weights -/

section Weights

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc

/-- Exchange of the vertices `0, 1` of a positive tetrahedron with the objects `a, b, c, d, e, f`
on its edges: the negative weight of the new tetrahedron, whose edge `(01)` carries `a'`, is the
positive weight of the old one on the bent morphisms of the faces `(012)` and `(013)`. -/
theorem negWeight_eq_posWeight_swap01 {a a' : C} (D : TraceDual tr a a') {b c d e f : C}
    (x0 : f ⟶ d ⊗ b) (x2 : e ⟶ f ⊗ a') (y1 : d ⊗ c ⟶ e) (y3 : b ⊗ a' ⟶ c) :
    negWeight tr a' c b d f e x0 x2 y1 y3 =
      posWeight tr a b c d e f x0 (D.unbendR y3) y1 (D.bendR x2) := by
  have key : D.symm.bendR (x0 ≫ d ◁ D.unbendR y3 ≫ (α_ d c a).inv ≫ y1 ▷ a) =
      x0 ▷ a' ≫ (α_ d b a').hom ≫ d ◁ y3 ≫ y1 := by
    rw [TraceDual.bendR_comp_left, ← Category.assoc (d ◁ D.unbendR y3),
      TraceDual.bendR_comp_whiskerRight, TraceDual.bendR_whiskerLeft,
      TraceDual.symm_bendR_unbendR, Category.assoc]
  have h := D.tr_comp_bendR hcyc (x0 ≫ d ◁ D.unbendR y3 ≫ (α_ d c a).inv ≫ y1 ▷ a) x2
  rw [key] at h
  simp only [Category.assoc] at h
  rw [negWeight, posWeight, h]

/-- Exchange of the vertices `0, 1` of a negative tetrahedron with the objects `a, b, c, d, e, f`
on its edges: the positive weight of the new tetrahedron, whose edge `(01)` carries `a'`, is the
negative weight of the old one on the bent morphisms of the faces `(012)` and `(013)`. -/
theorem posWeight_eq_negWeight_swap01 {a a' : C} (D : TraceDual tr a a') {b c d e f : C}
    (x1 : e ⟶ d ⊗ c) (x3 : c ⟶ b ⊗ a') (y0 : d ⊗ b ⟶ f) (y2 : f ⊗ a' ⟶ e) :
    posWeight tr a' c b d f e x1 x3 y0 y2 =
      negWeight tr a b c d e f x1 (D.unbendR y2) y0 (D.bendR x3) := by
  have key : D.symm.unbendR (x1 ▷ a ≫ (α_ d c a).hom ≫ d ◁ D.bendR x3 ≫ y0) =
      x1 ≫ d ◁ x3 ≫ (α_ d b a').inv ≫ y0 ▷ a' := by
    rw [TraceDual.unbendR_whiskerRight_comp, ← Category.assoc (α_ d c a).hom,
      TraceDual.unbendR_comp_right, TraceDual.unbendR_whiskerLeft,
      TraceDual.symm_unbendR_bendR, Category.assoc]
  have h := D.tr_unbendR_comp hcyc y2 (x1 ▷ a ≫ (α_ d c a).hom ≫ d ◁ D.bendR x3 ≫ y0)
  rw [key] at h
  simp only [Category.assoc] at h
  rw [negWeight, posWeight, h]

omit hcyc in
/-- Exchange of the vertices `1, 2` of a positive tetrahedron with the objects `a, b, c, d, e, f`
on its edges: the negative weight of the new tetrahedron, whose edge `(12)` carries `c'`, is the
positive weight of the old one on the bent morphisms of the faces `(012)` and `(123)`. -/
theorem negWeight_eq_posWeight_swap12 {c c' : C} (D : TraceDual tr c c') {a b d e f : C}
    (x0 : d ⟶ e ⊗ c') (x2 : f ⟶ d ⊗ b) (y1 : e ⊗ a ⟶ f) (y3 : c' ⊗ b ⟶ a) :
    negWeight tr b a c' e d f x0 x2 y1 y3 =
      posWeight tr a b c d e f x2 (D.unbendL y3) (D.bendR x0) y1 := by
  rw [negWeight, posWeight, ← D.whiskerLeft_unbendL_comp_bendR_whiskerRight_assoc]

omit hcyc in
/-- Exchange of the vertices `1, 2` of a negative tetrahedron with the objects `a, b, c, d, e, f`
on its edges: the positive weight of the new tetrahedron, whose edge `(12)` carries `c'`, is the
negative weight of the old one on the bent morphisms of the faces `(012)` and `(123)`. -/
theorem posWeight_eq_negWeight_swap12 {c c' : C} (D : TraceDual tr c c') {a b d e f : C}
    (x1 : f ⟶ e ⊗ a) (x3 : a ⟶ c' ⊗ b) (y0 : e ⊗ c' ⟶ d) (y2 : d ⊗ b ⟶ f) :
    posWeight tr b a c' e d f x1 x3 y0 y2 =
      negWeight tr a b c d e f (D.unbendR y0) x1 y2 (D.bendL x3) := by
  rw [negWeight, posWeight, D.unbendR_whiskerRight_comp_whiskerLeft_bendL_assoc]

/-- Exchange of the vertices `2, 3` of a positive tetrahedron with the objects `a, b, c, d, e, f`
on its edges: the negative weight of the new tetrahedron, whose edge `(23)` carries `d'`, is the
positive weight of the old one on the bent morphisms of the faces `(023)` and `(123)`. -/
theorem negWeight_eq_posWeight_swap23 {d d' : C} (D : TraceDual tr d d') {a b c e f : C}
    (x0 : c ⟶ d' ⊗ e) (x2 : b ⟶ c ⊗ a) (y1 : d' ⊗ f ⟶ b) (y3 : e ⊗ a ⟶ f) :
    negWeight tr a f e d' c b x0 x2 y1 y3 =
      posWeight tr a b c d e f (D.unbendL y1) x2 (D.bendL x0) y3 := by
  have key : D.symm.unbendL (d ◁ x2 ≫ (α_ d c a).inv ≫ D.bendL x0 ▷ a ≫ y3) =
      x2 ≫ x0 ▷ a ≫ (α_ d' e a).hom ≫ d' ◁ y3 := by
    rw [TraceDual.unbendL_whiskerLeft_comp, ← Category.assoc (α_ d c a).inv,
      TraceDual.unbendL_comp_right, TraceDual.unbendL_whiskerRight,
      TraceDual.symm_unbendL_bendL, Category.assoc]
  have h := D.tr_unbendL_comp hcyc y1 (d ◁ x2 ≫ (α_ d c a).inv ≫ D.bendL x0 ▷ a ≫ y3)
  rw [key] at h
  simp only [Category.assoc] at h
  rw [negWeight, posWeight, h]

/-- Exchange of the vertices `2, 3` of a negative tetrahedron with the objects `a, b, c, d, e, f`
on its edges: the positive weight of the new tetrahedron, whose edge `(23)` carries `d'`, is the
negative weight of the old one on the bent morphisms of the faces `(023)` and `(123)`. -/
theorem posWeight_eq_negWeight_swap23 {d d' : C} (D : TraceDual tr d d') {a b c e f : C}
    (x1 : b ⟶ d' ⊗ f) (x3 : f ⟶ e ⊗ a) (y0 : d' ⊗ e ⟶ c) (y2 : c ⊗ a ⟶ b) :
    posWeight tr a f e d' c b x1 x3 y0 y2 =
      negWeight tr a b c d e f (D.unbendL y0) x3 (D.bendL x1) y2 := by
  have key : D.symm.bendL (x3 ≫ D.unbendL y0 ▷ a ≫ (α_ d c a).hom ≫ d ◁ y2) =
      d' ◁ x3 ≫ (α_ d' e a).inv ≫ y0 ▷ a ≫ y2 := by
    rw [TraceDual.bendL_comp_left, ← Category.assoc (D.unbendL y0 ▷ a),
      TraceDual.bendL_comp_whiskerLeft, TraceDual.bendL_whiskerRight,
      TraceDual.symm_bendL_unbendL, Category.assoc]
  have h := D.tr_comp_bendL hcyc (x3 ≫ D.unbendL y0 ▷ a ≫ (α_ d c a).hom ≫ d ◁ y2) x1
  rw [key] at h
  simp only [Category.assoc] at h
  rw [negWeight, posWeight, h]

end Weights

/-! ### The swap data of the label model -/

section SwapData

open TensorNetwork

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The symmetry of the label model of a linear monoidal category under the exchange of two
neighbouring vertices, for a cyclic family `tr` and duality data compatible with it between the
object of every label `j` and the object of its reversed label `star j`: vectors and covectors
of a triangle through the reversed edge are exchanged by bending the tensor factor of that
edge, the last one (`bendR`, `unbendR`) if the edge joins the first two vertices of the triangle
and the first one (`bendL`, `unbendL`) if it joins the last two. -/
def categoryLabelModel_swapData
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {J : Type v} {I₀ : Type w} [Fintype I₀] (S : J → C) (star : J ≃ J)
    (D : ∀ j, TraceDual tr (S j) (S (star j)))
    (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c)) :
    (categoryLabelModel tr S B B' hB).SwapData where
  star := star
  d_star j := (D j).tr_id_eq hcyc
  Φ₁ _ _ r := (D r).bendR
  Ψ₁ _ _ r := (D r).unbendR
  Φ₂ p _ _ := (D p).bendL
  Ψ₂ p _ _ := (D p).unbendL
  dual₁ _ _ r _ _ h := (D r).isDualPair_unbendR_bendR hcyc h
  dual₂ p _ _ _ _ h := (D p).isDualPair_unbendL_bendL hcyc h
  s01p a _ _ _ _ _ x0 x2 y1 y3 := negWeight_eq_posWeight_swap01 hcyc (D a) x0 x2 y1 y3
  s01n a _ _ _ _ _ x1 x3 y0 y2 := posWeight_eq_negWeight_swap01 hcyc (D a) x1 x3 y0 y2
  s12p _ _ c _ _ _ x0 x2 y1 y3 := negWeight_eq_posWeight_swap12 (D c) x0 x2 y1 y3
  s12n _ _ c _ _ _ x1 x3 y0 y2 := posWeight_eq_negWeight_swap12 (D c) x1 x3 y0 y2
  s23p _ _ _ d _ _ x0 x2 y1 y3 := negWeight_eq_posWeight_swap23 hcyc (D d) x0 x2 y1 y3
  s23n _ _ _ d _ _ x1 x3 y0 y2 := posWeight_eq_negWeight_swap23 hcyc (D d) x1 x3 y0 y2

end SwapData

end StateSum

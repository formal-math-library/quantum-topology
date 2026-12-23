import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Reading

/-!
# Reading elements of 2-morphisms as morphisms of words

Equations between pasted 2-morphisms of steps are proved between the morphisms of words that they
read: here for their elements in the universal monoid, where the names of their ends are forgotten.

## Main definitions

* `FurtherProofs.EmergentFermions.StepDelooping.CellReads`: the element reads a morphism of words.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat

namespace FurtherProofs.EmergentFermions.StepDelooping

open Cells (cell left right left_cell right_cell)

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C] {K : Type u}
  [Monoid K] {R : StepRelation (SignedWord C) K}

variable (R) in
/-- The element of a 2-morphism between steps from `a` to `b` that reads a morphism of words. -/
def CellReads (a b : K) (c : Cells (StepDelooping R)) {V W : SignedWord C} (φ : V ⟶ W) : Prop :=
  ∃ (f g : (⟨a⟩ : StepDelooping R) ⟶ ⟨b⟩) (η : f ⟶ g), cell η = c ∧ Reads η φ

theorem Reads.cell {x y : StepDelooping R} {f g : x ⟶ y} {η : f ⟶ g} {V W : SignedWord C}
    {φ : V ⟶ W} (h : Reads η φ) : CellReads R x.elt y.elt (cell η) φ :=
  ⟨f, g, η, rfl, h⟩

namespace CellReads

variable {a b d : K} {c c' : Cells (StepDelooping R)} {U V W : SignedWord C} {φ : U ⟶ V}

theorem congr {a' b' : K} {φ' : U ⟶ V} (h : CellReads R a b c φ) (ha : a = a') (hb : b = b')
    (hc : c' = c) (hφ : φ = φ') : CellReads R a' b' c' φ' := by
  subst ha hb hc hφ; exact h

theorem eq (h : CellReads R a b c φ) (h' : CellReads R a b c' φ) : c = c' := by
  obtain ⟨f, g, η, rfl, h⟩ := h
  obtain ⟨f', g', η', rfl, h'⟩ := h'
  obtain rfl : f = f' := Hom.ext (h.left.trans h'.left.symm)
  obtain rfl : g = g' := Hom.ext (h.right.trans h'.right.symm)
  rw [h.eq h']

theorem mul (h : CellReads R a b c φ) {ψ : V ⟶ W} (h' : CellReads R a b c' ψ) :
    CellReads R a b (c * c') (φ ≫ ψ) := by
  obtain ⟨f, g, η, rfl, h⟩ := h
  obtain ⟨f', g', η', rfl, h'⟩ := h'
  obtain rfl : g = f' := Hom.ext (h.right.trans h'.left.symm)
  exact ⟨_, _, η ≫ η', Cells.cell_comp η η', h.comp h'⟩

theorem right (h : CellReads R a b c φ) {x y : StepDelooping R} (hx : x.elt = b) {p : x ⟶ y}
    {P : SignedWord C} (hp : word p = P) :
    CellReads R a y.elt (right p c) (φ ▷ P) := by
  obtain ⟨f, g, η, rfl, h⟩ := h
  subst hx
  exact ⟨_, _, Bicategory.whiskerRight η p, (right_cell p η).symm, h.whiskerRight hp⟩

theorem left (h : CellReads R a b c φ) {x y : StepDelooping R} (hy : y.elt = a) {p : x ⟶ y}
    {P : SignedWord C} (hp : word p = P) :
    CellReads R x.elt b (left p c) (P ◁ φ) := by
  obtain ⟨f, g, η, rfl, h⟩ := h
  subst hy
  exact ⟨_, _, Bicategory.whiskerLeft p η, (left_cell p η).symm, h.whiskerLeft hp⟩

/-- Equal words need not be told apart. -/
theorem comp_eqToHom_comp (h : CellReads R a b c φ) {V' : SignedWord C} (e : V = V') {ψ : V' ⟶ W}
    (h' : CellReads R a b c' ψ) : CellReads R a b (c * c') (φ ≫ eqToHom e ≫ ψ) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact h.mul h'

theorem comp_eqToHom (h : CellReads R a b c φ) {V' : SignedWord C} (e : V = V') :
    CellReads R a b c (φ ≫ eqToHom e) := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

theorem eqToHom_comp (h : CellReads R a b c φ) {U' : SignedWord C} (e : U' = U) :
    CellReads R a b c (eqToHom e ≫ φ) := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

section Gray

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [IsFusion k C] [BraidedCategory C]
  {ι : Type} {i j l : ι}

variable (l) in
theorem tensorLeft (h : CellReads R a b c φ) (z : (gray k R ι).hom i j) :
    CellReads R (z.elt * a) (z.elt * b) (Cells.tensorLeft (l := l) (gray k R ι) z c) φ := by
  obtain ⟨f, g, η, rfl, h⟩ := h
  exact ⟨_, _, _, (Cells.mapFun_cell _ _).symm, Reads.left_map (l := l) z h⟩

variable (i) in
theorem tensorRight (h : CellReads R a b c φ) (z : (gray k R ι).hom j l) :
    CellReads R (a * z.elt) (b * z.elt) (Cells.tensorRight (i := i) (gray k R ι) z c) φ := by
  obtain ⟨f, g, η, rfl, h⟩ := h
  exact ⟨_, _, _, (Cells.mapFun_cell _ _).symm, Reads.right_map (i := i) z h⟩

end Gray

end CellReads

end FurtherProofs.EmergentFermions.StepDelooping

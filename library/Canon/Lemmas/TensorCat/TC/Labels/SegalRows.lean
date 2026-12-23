/-
Bicategories from simplicial diagrams of simplicial sets.
-/
import Canon.CobordismLurie.SegalDiagram
import Canon.Lemmas.HigherFusion.Pants.HomotopyFunctors

/-!
# Bicategories from simplicial diagrams of simplicial sets

Let `R` be a simplicial diagram of simplicial sets with a vertex `ℓ a` of `R₀` for every label `a`.
The simplices of `Rₙ` whose vertices are constant at given labels form a simplicial set, and the
homotopy categories of these are a diagram of categories over the labelled simplices. If the maps to
the spines lift against monomorphisms this diagram has the Segal condition, so that the labels are
the objects of a bicategory.

## Main definitions and results

* `TensorCat.SegalRows.over R ℓ`: the simplicial sets of simplices over given labels.
* `TensorCat.SegalRows.diagram R ℓ`: their homotopy categories.
* `TensorCat.SegalRows.isSegalDiagram_diagram`: the Segal condition.
* `TensorCat.SegalRows.bicategoryOf hP base`: the bicategory of a diagram with the Segal condition.
-/

universe v u' u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite Limits CobordismLurie
open MorphismProperty (monomorphisms)

noncomputable section

namespace TensorCat.SegalRows

section Rows

variable (R : SimplicialObject SSet.{u}) {O : Type u} (ℓ : O → (R _⦋0⦌) _⦋0⦌)

/-- The simplices of `Rₙ` whose vertices are constant at given vertices of `R₀`. -/
def simplices {n : ℕ} (v : Fin (n + 1) → (R _⦋0⦌) _⦋0⦌) : (R _⦋n⦌).Subcomplex where
  obj l := {σ | ∀ i, (R.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op).app l σ =
    (R _⦋0⦌).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (v i)}
  map {l l'} g σ hσ i := by
    refine (NatTrans.naturality_apply (R.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) g σ).trans
      ((congrArg ((R _⦋0⦌).map g) (hσ i)).trans ?_)
    exact (Functor.map_comp_apply _ _ _ _).symm

/-- The simplicial sets of simplices over given labels, as a diagram over the labelled simplices. -/
def over : (LabelledSimplex O)ᵒᵖ ⥤ SSet.{u} where
  obj s := (simplices R fun i => ℓ (s.unop.vert i) : SSet)
  map {s t} f := SSet.Subcomplex.lift
    ((simplices R fun i => ℓ (s.unop.vert i)).ι ≫ R.map f.unop.1.op) fun l => by
      rintro _ ⟨σ, rfl⟩ i
      refine (congrArg (fun g => g.app l σ.1)
        (R.map_comp f.unop.1.op (SimplexCategory.const ⦋0⦌ ⦋t.unop.len⦌ i).op).symm).trans ?_
      refine Eq.trans ?_ ((σ.2 (f.unop.1.toOrderHom i)).trans
        (congrArg (fun a => (R _⦋0⦌).map _ (ℓ a)) (f.unop.2 i)))
      rfl
  map_id s := by
    ext l σ
    exact Subtype.ext (congrArg (fun g => g.app l σ.1) (R.map_id _))
  map_comp f g := by
    ext l σ
    exact Subtype.ext (congrArg (fun h => h.app l σ.1) (R.map_comp f.unop.1.op g.unop.1.op))

/-- The homotopy categories of the simplicial sets of simplices over given labels. -/
def diagram : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u} :=
  over R ℓ ⋙ SSet.hoFunctor

variable {R ℓ}

/-- If the maps to the spines lift against monomorphisms, the diagram has the Segal condition. -/
theorem isSegalDiagram_diagram (h : ∀ s : LabelledSimplex O, (monomorphisms SSet.{u}).rlp
    (Pi.lift fun i : Fin s.len => (over R ℓ).map (s.spineEdge i).op)) :
    IsSegalDiagram (diagram R ℓ) :=
  fun s => HigherFusion.Pants.isEquivalence_pi'_of_rlp _ (h s)

variable (R ℓ) in
/-- The vertex over a single label. -/
def basePoint (a : O) : level (diagram R ℓ) (LabelledSimplex.point a) :=
  (SSet.hoFunctor.obj.equiv _).symm ⟨ℓ a, fun i => by
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
    have h' : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (R.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op).app _ (ℓ a) =
      (R _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (ℓ (![a] i))
    rw [h, h', op_id, R.map_id, (R _⦋0⦌).map_id]
    exact congrArg ℓ (congrArg ![a] (Subsingleton.elim (0 : Fin 1) i))⟩

end Rows

section Bicategory

open LabelledSimplex

variable {O : Type u} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u'}}

/-- The bicategory of a diagram of categories over labelled simplices with the Segal condition and
with an object over every label. -/
@[reducible]
def bicategoryOf (hP : IsSegalDiagram P) (base : ∀ a, level P (point a)) :
    Bicategory.{v, u'} O where
  Hom a b := level P (pair a b)
  id a := IsSegalDiagram.unitObj base a
  comp {a b c} f g := (hP.compFunctor a b c).obj (f, g)
  homCategory a b := inferInstanceAs (Category (level P (pair a b)))
  whiskerLeft {a b c} f _ _ ψ := (hP.compFunctor a b c).map (𝟙 f ×ₘ ψ)
  whiskerRight {a b c} _ _ φ g := (hP.compFunctor a b c).map (φ ×ₘ 𝟙 g)
  associator f g k := hP.assocIso f g k
  leftUnitor f := hP.leftIso base f
  rightUnitor f := hP.rightIso base f
  whiskerLeft_id {a b c} f g := (hP.compFunctor a b c).map_id (f, g)
  whiskerLeft_comp {a b c} f _ _ _ ψ ψ' := by
    rw [← Functor.map_comp]
    exact congrArg _ (CategoryTheory.Prod.hom_ext (Category.id_comp _).symm rfl)
  id_whiskerLeft {a b} f f' ψ := hP.map_unit_left (x := f) (x' := f') base ψ
  comp_whiskerLeft {a b c d} f g k k' χ :=
    hP.map_assoc_left (x := f) (y := g) (z := k) (z' := k') χ
  id_whiskerRight {a b c} f g := (hP.compFunctor a b c).map_id (f, g)
  comp_whiskerRight {a b c} _ _ _ φ φ' g := by
    rw [← Functor.map_comp]
    exact congrArg _ (CategoryTheory.Prod.hom_ext rfl (Category.id_comp _).symm)
  whiskerRight_id {a b} f f' φ := hP.map_unit_right (x := f) (x' := f') base φ
  whiskerRight_comp {a b c d} f f' φ g k :=
    hP.map_assoc_right (x := f) (x' := f') (y := g) (z := k) φ
  whisker_assoc {a b c d} f g g' ψ k :=
    hP.map_assoc_middle (x := f) (y := g) (y' := g') (z := k) ψ
  whisker_exchange {a b c f g h i} φ ψ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (CategoryTheory.Prod.hom_ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  pentagon f g k l := hP.pentagon f g k l
  triangle f g := hP.triangle base f g

end Bicategory

end TensorCat.SegalRows

end

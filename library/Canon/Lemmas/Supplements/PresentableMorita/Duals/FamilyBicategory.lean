import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyDiagram

/-!
# The homotopy bicategory of a simplicial infinity-category

A simplicial infinity-category with the Segal condition has a homotopy bicategory.  Its objects are
those of level `0`, its categories of morphisms the homotopy categories of the infinity-categories
of arrows, and a composite is the long edge of a triangle.

## Main definitions and results

* `Supplements.FamilyBicat hΦ`: the homotopy bicategory, with the morphisms `FamilyBicat.arrow`
  and the 2-morphisms `FamilyBicat.cell`.
* `Supplements.FamilyBicat.triangleIso`: the short edges of a triangle compose to its long edge,
  naturally in the triangle by `Supplements.FamilyBicat.triangleIso_naturality`.
-/

universe v u w

open CategoryTheory CategoryTheory.Prod Simplicial Opposite CobordismLurie LabelledSimplex

noncomputable section

namespace CobordismLurie.IsSegalDiagram

variable {O : Type w} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} (hP : IsSegalDiagram P)
  (base : ∀ a : O, level P (point a))

/-- The bicategory of a diagram of categories with the Segal condition. -/
@[reducible]
def toBicategory : Bicategory.{v, u} O where
  Hom a b := level P (pair a b)
  id a := unitObj base a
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

end CobordismLurie.IsSegalDiagram

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- An object of level `0`, as an object of the homotopy bicategory. -/
def FamilyBicat (_ : IsSegalFamily Φ) : Type u :=
  Φ _⦋0⦌ _⦋0⦌

namespace FamilyBicat

variable {hΦ : IsSegalFamily Φ}

/-- An object, as the only simplex over itself. -/
def base (a : Φ _⦋0⦌ _⦋0⦌) : level (familyDiagram Φ) (point a) :=
  simplexObj ⟨a, mem_simplicesWith_iff.2 fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [vertexOf_zero]
    rfl⟩

/-- The homotopy bicategory: the categories of morphisms are the homotopy categories of the
infinity-categories of arrows. -/
instance : Bicategory.{u, u} (FamilyBicat hΦ) :=
  hΦ.isSegalDiagram.toBicategory base

variable {a b c : Φ _⦋0⦌ _⦋0⦌}

variable (hΦ) in
/-- An arrow, as a morphism of the homotopy bicategory. -/
def arrow (f : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌) :
    (show FamilyBicat hΦ from a) ⟶ (show FamilyBicat hΦ from b) :=
  SSet.hoObj f

variable (hΦ) in
/-- A morphism of arrows, as a 2-morphism of the homotopy bicategory. -/
def cell {f g : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} (e : SSet.Edge f g) :
    arrow hΦ f ⟶ arrow hΦ g :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

/-- The infinity-category of triangles with given vertices. -/
abbrev triangles (a b c : Φ _⦋0⦌ _⦋0⦌) : SSet.{u} := simplicesWith Φ 2 ![a, b, c]

/-- The first edge of a triangle. -/
def firstSide (a b c : Φ _⦋0⦌ _⦋0⦌) : triangles a b c ⟶ (arrowsBetween Φ a b : SSet.{u}) :=
  simplicesWithMap (edge₀₁ a b c)

/-- The second edge of a triangle. -/
def secondSide (a b c : Φ _⦋0⦌ _⦋0⦌) : triangles a b c ⟶ (arrowsBetween Φ b c : SSet.{u}) :=
  simplicesWithMap (edge₁₂ a b c)

/-- The long edge of a triangle. -/
def longSide (a b c : Φ _⦋0⦌ _⦋0⦌) : triangles a b c ⟶ (arrowsBetween Φ a c : SSet.{u}) :=
  simplicesWithMap (edge₀₂ a b c)

variable (hΦ) in
/-- The composite of the short edges of a triangle is its long edge. -/
def triangleIso (t : (triangles a b c) _⦋0⦌) :
    arrow hΦ ((firstSide a b c).app _ t) ≫ arrow hΦ ((secondSide a b c).app _ t) ≅
      arrow hΦ ((longSide a b c).app _ t) :=
  (hΦ.isSegalDiagram.pairIso a b c).app (simplexObj t)

variable (hΦ) in
/-- The comparison is natural in the triangle. -/
theorem triangleIso_naturality {t t' : (triangles a b c) _⦋0⦌} (e : SSet.Edge t t') :
    Bicategory.whiskerRight (cell hΦ (e.map (firstSide a b c))) _ ≫
        Bicategory.whiskerLeft _ (cell hΦ (e.map (secondSide a b c))) ≫ (triangleIso hΦ t').hom =
      (triangleIso hΦ t).hom ≫ cell hΦ (e.map (longSide a b c)) := by
  have h := (hΦ.isSegalDiagram.pairIso a b c).hom.naturality (simplexHom e)
  refine Eq.trans ?_ h
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (triangleIso hΦ t').hom) ?_)
  refine ((hΦ.isSegalDiagram.compFunctor a b c).map_comp _ _).symm.trans (congrArg _ ?_)
  exact CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _)

end FamilyBicat

end Supplements

end

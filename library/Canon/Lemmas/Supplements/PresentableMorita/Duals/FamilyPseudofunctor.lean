import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyBicategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DiagramMap

/-!
# The homotopy bicategory as a functor

A map of simplicial infinity-categories with the Segal condition gives a pseudofunctor of their
homotopy bicategories.

## Main definitions

* `Supplements.simplicesMap`: the map of simplices with given vertices.
* `Supplements.FamilyBicat.map`: the pseudofunctor.
-/

universe v u w v' u' w'

open CategoryTheory CategoryTheory.Prod Simplicial Opposite CobordismLurie LabelledSimplex
open StatementNotions

noncomputable section

namespace StatementNotions.DiagramMap

variable {O : Type w} {O' : Type w'} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
  {Q : (LabelledSimplex O')ᵒᵖ ⥤ Cat.{v', u'}} {r : O → O'} (θ : DiagramMap P Q r)
  (hP : IsSegalDiagram P) (hQ : IsSegalDiagram Q) {baseP : ∀ a : O, level P (point a)}
  {baseQ : ∀ a : O', level Q (point a)} (h : ∀ a, (θ.vertex a).obj (baseP a) = baseQ (r a))

/-- The pseudofunctor of bicategories that a map of diagrams gives. -/
def toPseudofunctor : letI := hP.toBicategory baseP
    letI := hQ.toBicategory baseQ
    Pseudofunctor O O' :=
  letI := hP.toBicategory baseP
  letI := hQ.toBicategory baseQ
  { obj := r
    map {a b} f := (θ.edge a b).obj f
    map₂ {a b} _ _ η := (θ.edge a b).map η
    map₂_id {a b} f := (θ.edge a b).map_id f
    map₂_comp {a b} _ _ _ η ζ := (θ.edge a b).map_comp η ζ
    mapId a := eqToIso (θ.obj_unitObj h a)
    mapComp f g := (θ.compIso hP hQ f g).symm
    map₂_whisker_left f _ _ η := θ.map_compFunctor_left hP hQ f η
    map₂_whisker_right η f := θ.map_compFunctor_right hP hQ η f
    map₂_associator f g k := θ.map_assocIso hP hQ f g k
    map₂_left_unitor f := θ.map_leftIso hP hQ h f
    map₂_right_unitor f := θ.map_rightIso hP hQ h f }

end StatementNotions.DiagramMap

namespace Supplements

variable {Ψ Φ : SimplicialObject SSet.{u}} (π : Ψ ⟶ Φ)

/-- The map of simplices with given vertices. -/
def simplicesMap {n : ℕ} {x : Fin (n + 1) → Ψ _⦋0⦌ _⦋0⦌} {y : Fin (n + 1) → Φ _⦋0⦌ _⦋0⦌}
    (h : ∀ i, (π.app (op ⦋0⦌)).app _ (x i) = y i) :
    (simplicesWith Ψ n x : SSet.{u}) ⟶ simplicesWith Φ n y :=
  SSet.Subcomplex.lift ((simplicesWith Ψ n x).ι ≫ π.app (op ⦋n⦌))
    (range_le_simplicesWith_iff.2 fun j => by
      rw [Category.assoc, vertexOf, ← π.naturality, ← Category.assoc]
      exact (congrArg (· ≫ _) (simplicesWith_ι_vertexOf _ _ _)).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const (h j))))

/-- The maps of simplices with given vertices commute with the operators. -/
theorem simplicesWithMap_simplicesMap {m n : ℕ} {x : Fin (m + 1) → Ψ _⦋0⦌ _⦋0⦌}
    {y : Fin (m + 1) → Φ _⦋0⦌ _⦋0⦌} {x' : Fin (n + 1) → Ψ _⦋0⦌ _⦋0⦌}
    {y' : Fin (n + 1) → Φ _⦋0⦌ _⦋0⦌} (h : ∀ i, (π.app (op ⦋0⦌)).app _ (x i) = y i)
    (h' : ∀ i, (π.app (op ⦋0⦌)).app _ (x' i) = y' i)
    (f : (⟨m, x⟩ : LabelledSimplex (Ψ _⦋0⦌ _⦋0⦌)) ⟶ ⟨n, x'⟩)
    (g : (⟨m, y⟩ : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)) ⟶ ⟨n, y'⟩) (e : f.1 = g.1) :
    simplicesWithMap f ≫ simplicesMap π h = simplicesMap π h' ≫ simplicesWithMap g := by
  refine (cancel_mono (simplicesWith Φ m y).ι).1 ?_
  refine (congrArg ((simplicesWith Ψ n x').ι ≫ ·) (π.naturality f.1.op)).trans ?_
  rw [e]
  rfl

/-- The functors between the homotopy categories of simplices with given vertices. -/
def diagramMap : DiagramMap (familyDiagram Ψ) (familyDiagram Φ) ((π.app (op ⦋0⦌)).app _) :=
  ⟨fun h => (SSet.hoFunctor.map (simplicesMap π h)).toFunctor, fun h h' f g e =>
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun t => (SSet.hoFunctor.map t).toFunctor)
        (simplicesWithMap_simplicesMap π h h' f g e)).trans
          (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)))⟩

/-- The map of arrows with given ends. -/
abbrev arrowsMap (a b : Ψ _⦋0⦌ _⦋0⦌) : (arrowsBetween Ψ a b : SSet.{u}) ⟶
    (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) :=
  simplicesMap π (DiagramMap.image_pair _ a b)

/-- The map of triangles with given vertices. -/
abbrev trianglesMap (a b c : Ψ _⦋0⦌ _⦋0⦌) : FamilyBicat.triangles a b c ⟶
    FamilyBicat.triangles ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b)
      ((π.app (op ⦋0⦌)).app _ c) :=
  simplicesMap π (DiagramMap.image_triple _ a b c)

namespace FamilyBicat

variable (hΨ : IsSegalFamily Ψ) (hΦ : IsSegalFamily Φ)

/-- **The pseudofunctor of homotopy bicategories** of a map: on arrows and on their morphisms it is
the map. -/
def map : Pseudofunctor (FamilyBicat hΨ) (FamilyBicat hΦ) :=
  (diagramMap π).toPseudofunctor hΨ.isSegalDiagram hΦ.isSegalDiagram (baseP := base)
    (baseQ := base) fun _ => rfl

end FamilyBicat

end Supplements

end

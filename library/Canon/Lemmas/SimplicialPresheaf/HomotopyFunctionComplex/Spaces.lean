import Canon.Lemmas.ComparisonTheorems.LocalObject.TargetInvariance
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Right

/-!
# Simplicial spaces of maps

The mapping spaces `Map(Xⁿ, Yₙ)` from a cosimplicial diagram `X` to a simplicial diagram `Y` form a
simplicial space.  Its first column is the simplicial set of the maps from `X` to `Y`; its other
columns are simplicial sets of maps to a cotensor, if `Y` is constant, and from a product with a
simplex, if `X` is constant.

## Main definitions

* `spaces X Y`: this simplicial space.
* `mapsIso`, `columnIsoConst`, `constColumnIso`: its columns.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial HigherCat SimplicialPresheaf
open ComparisonTheorems.LocalObject
open SSet.MappingSpace

noncomputable section

universe u

namespace FurtherNotions.HomotopyFunctionComplex

variable {J : Type u} [SmallCategory J] {A B Z Z' : J ⥤ SSet.{u}} {K : SSet.{u}}

/-! ### Composition in the target -/

/-- Composition in the target, followed by the projection at `j`. -/
theorem postcomp_π (A : J ⥤ SSet.{u}) (g : Z ⟶ Z') (j : J) :
    Export.mappingSpacePostcomp A g ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z' j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z j ≫
        eHomWhiskerLeft SSet.{u} (A.obj j) (g.app j) := by
  have h1 : Enriched.FunctorCategory.enrichedComp SSet.{u} A Z Z' ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z' j =
      (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z j ⊗ₘ
        Enriched.FunctorCategory.enrichedHomπ SSet.{u} Z Z' j) ≫
        eComp SSet.{u} (A.obj j) (Z.obj j) (Z'.obj j) :=
    Enriched.FunctorCategory.enrichedComp_π SSet.{u} A Z Z' j
  have h2 := Enriched.FunctorCategory.homEquiv_apply_π SSet.{u} g j
  change ((ρ_ (mappingSpace A Z)).inv ≫
      mappingSpace A Z ◁ Enriched.FunctorCategory.homEquiv SSet.{u} g ≫
        Enriched.FunctorCategory.enrichedComp SSet.{u} A Z Z') ≫ _ = _
  rw [Category.assoc, Category.assoc, h1, tensorHom_def', Category.assoc,
    ← whiskerLeft_comp_assoc, h2, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
    eHomWhiskerLeft]

/-- Composition in the target of mapping spaces is composition of natural families. -/
theorem homEquiv_postcomp (m : K ⟶ mappingSpace A Z) (g : Z ⟶ Z') :
    homEquiv (m ≫ Export.mappingSpacePostcomp A g) = homEquiv m ≫ g := by
  ext j : 2
  change homObjEquiv _ _ K ((m ≫ _) ≫ _) = homObjEquiv _ _ K _ ≫ g.app j
  rw [Category.assoc, postcomp_π, ← homObjEquiv_whiskerLeft, Category.assoc]

/-! ### Simplicial spaces of maps -/

/-- The simplicial space of mapping spaces from a cosimplicial to a simplicial diagram. -/
def spaces (X : SimplexCategory ⥤ J ⥤ SSet.{u}) (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := mappingSpace (X.obj n.unop) (Y.obj n)
  map {m n} f := mappingSpacePrecomp (X.map f.unop) (Y.obj m) ≫
    Export.mappingSpacePostcomp (X.obj n.unop) (Y.map f)
  map_id n := by
    rw [unop_id, X.map_id, Y.map_id, postcomp_id, SSet.KanHomotopy.mappingSpacePrecomp_id,
      Category.id_comp]
  map_comp f g := by
    rw [unop_comp, X.map_comp, Y.map_comp, postcomp_comp,
      SSet.KanHomotopy.mappingSpacePrecomp_comp, Category.assoc, Category.assoc,
      ← reassoc_of% precomp_postcomp]

/-- Composition with a map of cosimplicial diagrams. -/
def spacesPrecomp {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}} (σ : X ⟶ X')
    (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) : spaces X' Y ⟶ spaces X Y where
  app n := mappingSpacePrecomp (σ.app n.unop) (Y.obj n)
  naturality m n f := by
    have h : (mappingSpacePrecomp (X'.map f.unop) (Y.obj m) ≫
        Export.mappingSpacePostcomp (X'.obj n.unop) (Y.map f)) ≫
          mappingSpacePrecomp (σ.app n.unop) (Y.obj n) =
        mappingSpacePrecomp (σ.app m.unop) (Y.obj m) ≫
          mappingSpacePrecomp (X.map f.unop) (Y.obj m) ≫
          Export.mappingSpacePostcomp (X.obj n.unop) (Y.map f) := by
      rw [Category.assoc, ← precomp_postcomp, ← Category.assoc,
        ← SSet.KanHomotopy.mappingSpacePrecomp_comp, ← σ.naturality,
        SSet.KanHomotopy.mappingSpacePrecomp_comp, Category.assoc]
    exact h

/-- Composition with a map of simplicial diagrams. -/
def spacesPostcomp (X : SimplexCategory ⥤ J ⥤ SSet.{u}) {Y Y' : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (τ : Y ⟶ Y') : spaces X Y ⟶ spaces X Y' where
  app n := Export.mappingSpacePostcomp (X.obj n.unop) (τ.app n)
  naturality m n f := by
    have h : (mappingSpacePrecomp (X.map f.unop) (Y.obj m) ≫
        Export.mappingSpacePostcomp (X.obj n.unop) (Y.map f)) ≫
          Export.mappingSpacePostcomp (X.obj n.unop) (τ.app n) =
        Export.mappingSpacePostcomp (X.obj m.unop) (τ.app m) ≫
          mappingSpacePrecomp (X.map f.unop) (Y'.obj m) ≫
          Export.mappingSpacePostcomp (X.obj n.unop) (Y'.map f) := by
      rw [Category.assoc, ← postcomp_comp, τ.naturality, postcomp_comp,
        ← reassoc_of% precomp_postcomp]
    exact h

/-- The simplicial set of maps is the first column of the simplicial space of maps. -/
def mapsIso (X : SimplexCategory ⥤ J ⥤ SSet.{u}) (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) :
    maps X Y ≅ (spaces X Y).flip.obj (op ⦋0⦌) :=
  NatIso.ofComponents (fun _ ↦ vertex.toIso) fun {m n} f ↦
    ConcreteCategory.hom_ext _ _ fun (φ : X.obj m.unop ⟶ Y.obj m) ↦ by
      change vertex (X.map f.unop ≫ φ ≫ Y.map f) =
        (Export.mappingSpacePostcomp (X.obj n.unop) (Y.map f)).app _
          ((mappingSpacePrecomp (X.map f.unop) (Y.obj m)).app _ (vertex φ))
      rw [precomp_vertex, postcomp_vertex, Category.assoc]

/-- The simplices of a mapping space are the maps from the product with a simplex. -/
def simplexEquiv (q : SimplexCategory) (A Z : J ⥤ SSet.{u}) :
    (mappingSpace A Z).obj (op q) ≃ (A ⋙ tensorRight (SSet.stdSimplex.obj q) ⟶ Z) :=
  SSet.yonedaEquiv.symm.trans homEquiv

/-- The correspondence is natural in the target. -/
theorem simplexEquiv_postcomp {q : SimplexCategory} (g : Z ⟶ Z')
    (x : (mappingSpace A Z).obj (op q)) :
    simplexEquiv q A Z' ((Export.mappingSpacePostcomp A g).app _ x) = simplexEquiv q A Z x ≫ g := by
  refine Eq.trans ?_ (homEquiv_postcomp _ g)
  exact congrArg homEquiv (SSet.yonedaEquiv_symm_comp x _).symm

/-- The correspondence is natural in the simplex. -/
theorem simplexEquiv_map {p q : SimplexCategory} (v : p ⟶ q) (x : (mappingSpace A Z).obj (op q)) :
    simplexEquiv p A Z ((mappingSpace A Z).map v.op x) =
      Functor.whiskerLeft A ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map v)) ≫
        simplexEquiv q A Z x := by
  refine Eq.trans ?_ (homEquiv_comp _ _)
  exact congrArg homEquiv (SSet.yonedaEquiv_symm_naturality_left v _).symm

/-- The columns of the simplicial space of maps to a constant simplicial diagram. -/
def columnIsoConst (X : SimplexCategory ⥤ J ⥤ SSet.{u}) (Z : J ⥤ SSet.{u})
    (q : SimplexCategoryᵒᵖ) : (spaces X ((Functor.const _).obj Z)).flip.obj q ≅
      maps X ((Functor.const _).obj ((simplexPowers Z).obj q)) :=
  NatIso.ofComponents (fun n ↦ (simplexPowersEquiv (X.obj n.unop) Z q).symm.toIso)
    fun {m n} f ↦ ConcreteCategory.hom_ext _ _ fun (x : (mappingSpace (X.obj m.unop) Z).obj q) ↦ by
      change (simplexPowersEquiv (X.obj n.unop) Z q).symm
          ((Export.mappingSpacePostcomp (X.obj n.unop) (𝟙 Z)).app _
            ((mappingSpacePrecomp (X.map f.unop) Z).app _ x)) =
        X.map f.unop ≫ (simplexPowersEquiv (X.obj m.unop) Z q).symm x ≫ 𝟙 _
      obtain ⟨φ, rfl⟩ := (simplexPowersEquiv (X.obj m.unop) Z q).surjective x
      rw [postcomp_id, Category.comp_id, Equiv.symm_apply_eq, Equiv.symm_apply_apply,
        simplexPowersEquiv_precomp]
      rfl

/-- The columns of the simplicial space of maps from a constant cosimplicial diagram. -/
def constColumnIso (A : J ⥤ SSet.{u}) (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u})
    (q : SimplexCategory) :
    (spaces ((Functor.const _).obj A) Y).flip.obj (op q) ≅
      maps ((Functor.const _).obj (A ⋙ tensorRight (SSet.stdSimplex.obj q))) Y :=
  NatIso.ofComponents (fun n ↦ (simplexEquiv q A (Y.obj n)).toIso)
    fun {m n} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change simplexEquiv q A (Y.obj n) ((Export.mappingSpacePostcomp A (Y.map f)).app _
          ((mappingSpacePrecomp (𝟙 A) (Y.obj m)).app _ x)) =
        𝟙 _ ≫ simplexEquiv q A (Y.obj m) x ≫ Y.map f
      rw [SSet.KanHomotopy.mappingSpacePrecomp_id, Category.id_comp]
      exact simplexEquiv_postcomp _ _

end FurtherNotions.HomotopyFunctionComplex

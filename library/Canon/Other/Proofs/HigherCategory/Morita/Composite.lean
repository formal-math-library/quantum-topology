import Canon.Other.Proofs.HigherCategory.EnAlgebra.Algebra
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Composite algebras

An algebra over the maps into a multi-simplex `k` is composite when its value at every map from a
unit cell is exhibited as a relative tensor product of its values at the cellular maps with the
same end points: the colimit of the two-sided bar construction.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- A map of multi-simplices is active if it preserves the first and the last vertex in every
direction. -/
def IsActive {k l : MultiSimplex n} (g : k ⟶ l) : Prop :=
  ∀ i, (g i).toOrderHom 0 = 0 ∧ (g i).toOrderHom (Fin.last _) = Fin.last _

/-- A map of multi-simplices is cellular if in each direction successive vertices go to equal or
successive vertices.

-/
def IsCellular {k l : MultiSimplex n} (g : k ⟶ l) : Prop :=
  ∀ i (j : Fin (k i).len),
    ((g i).toOrderHom j.succ : ℕ) ≤ ((g i).toOrderHom j.castSucc : ℕ) + 1

/-- The map from the unit cell onto the first and last vertices. -/
def endsMap (k : MultiSimplex n) : one n ⟶ k :=
  fun i ↦ SimplexCategory.mkOfLe 0 (Fin.last (k i).len) (Fin.zero_le _)

theorem endsMap_comp {k l : MultiSimplex n} {g : k ⟶ l} (hg : IsActive g) :
    endsMap k ≫ g = endsMap l := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  match x with
  | 0 => exact (hg i).1
  | 1 => exact (hg i).2

theorem endsMap_one : endsMap (one n) = 𝟙 (one n) := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  match x with
  | 0 => rfl
  | 1 => rfl

/-- The active maps over `k`. -/
def activeOver (k : MultiSimplex n) : MorphismProperty (Over k) :=
  fun _ _ g ↦ IsActive g.left

instance (k : MultiSimplex n) : (activeOver k).IsMultiplicative where
  id_mem _ _ := ⟨rfl, rfl⟩
  comp_mem f g hf hg i := by
    refine ⟨?_, ?_⟩
    · change (g.left i).toOrderHom ((f.left i).toOrderHom 0) = 0
      rw [(hf i).1, (hg i).1]
    · change (g.left i).toOrderHom ((f.left i).toOrderHom (Fin.last _)) = Fin.last _
      rw [(hf i).2, (hg i).2]

/-- The category of maps into `k` and active maps between them. -/
abbrev ActiveOver (k : MultiSimplex n) : Type := WideSubcategory (activeOver k)

/-- The cellular maps into `k` with the same end points as `φ`. -/
def barShape {k : MultiSimplex n} (φ : one n ⟶ k) : ObjectProperty (ActiveOver k) :=
  fun ψ ↦ IsCellular ψ.obj.hom ∧ endsMap ψ.obj.left ≫ ψ.obj.hom = φ

/-- The category of cellular maps into `k` with the end points of `φ`, the indexing category of
the bar construction computing the value at `φ`. -/
abbrev BarIndex {k : MultiSimplex n} (φ : one n ⟶ k) : Type := (barShape φ).FullSubcategory

/-- The end points of a cellular map, as a morphism from `φ`. -/
def barHom {k : MultiSimplex n} {φ : one n ⟶ k} (ψ : BarIndex φ) :
    (⟨Over.mk φ⟩ : ActiveOver k) ⟶ ψ.obj :=
  ⟨Over.homMk (endsMap ψ.obj.obj.left) ψ.property.2,
    fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The natural transformation from the constant diagram at `φ` to the bar diagram. -/
def barTransform {k : MultiSimplex n} (φ : one n ⟶ k) :
    (Functor.const (BarIndex φ)).obj (⟨Over.mk φ⟩ : ActiveOver k) ⟶ (barShape φ).ι where
  app ψ := barHom ψ
  naturality ψ ψ' h := by
    refine InducedWideCategory.Hom.ext ?_
    refine Over.OverMorphism.ext ?_
    exact (Category.id_comp _).trans (endsMap_comp h.hom.2).symm

/-- The bar diagram with its cone point, as a functor from the cylinder on the bar index to the
opposite of the category of maps into `k` and active maps. -/
def barCylinder {k : MultiSimplex n} (φ : one n ⟶ k) :
    Fin 2 × (BarIndex φ)ᵒᵖ ⥤ (ActiveOver k)ᵒᵖ :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (NatTrans.op (barTransform φ)))

/-- The underlying arrows of multi-simplices of active maps over `k`. -/
def activeProjection (k : MultiSimplex n) : (ActiveOver k)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ :=
  (wideSubcategoryInclusion (activeOver k) ⋙ Over.forget k).op

/-- The maps onto the end points form a natural transformation to the unit cell. -/
def endsTransform (k : MultiSimplex n) :
    activeProjection k ⟶ (Functor.const _).obj (op (one n)) where
  app x := (endsMap x.unop.obj.left).op
  naturality x y f := by
    refine ((congrArg Quiver.Hom.op ?_).trans (Category.comp_id _).symm)
    exact endsMap_comp f.unop.2

end MultiSimplex

/-- The prism on the nerve of a category as the nerve of its product with an arrow. -/
def nerveCylinder (C : Type) [SmallCategory C] :
    SSet.uliftFunctor.{u, 0}.obj (nerve C) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2 × C)) where
  app m := ↾fun x ↦ ⟨Functor.prod'
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor x.1.down⟩

open MultiSimplex in
/-- The bar construction of a section over the maps into `k` at a map `φ` from a unit cell, with
its map to the value at `φ`: a map from the prism on the nerve of the bar index to the underlying
quasicategory, obtained by pushing forward along active maps. -/
def barMap {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F) (φ : one n ⟶ k) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ) ⊗ Δ[1] ⟶ F.obj (op (one n)) :=
  nerveCylinder _ ≫
    NerveSection.pushforwardNerve (G := barCylinder φ ⋙ activeProjection k)
      (s.pullback (nerveMap (barCylinder φ ⋙ (wideSubcategoryInclusion (activeOver k)).op)))
      (Functor.whiskerLeft (barCylinder φ) (endsTransform k))

open MultiSimplex in
/-- A section over the maps into `k` is composite if, for every map `φ` from a unit cell to `k`,
the bar construction on the cellular maps with the end points of `φ`, pushed forward along active
maps, has the value at `φ` as its colimit, through the given cocone.


-/
def IsCompositeAlgebra {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F) : Prop :=
  ∀ φ : one n ⟶ k, ∃ (x : (F.obj (op (one n))) _⦋0⦌) (H : SSet.Homotopy (SSet.ι₀ ≫ barMap s φ)
      (SSet.const x)), H.h = barMap s φ ∧
    SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H)

end Canon

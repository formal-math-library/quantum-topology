/-
The products of the families of a diagram of finite families of locally presentable categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagram
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Transformation
import Canon.PrTensor.Presentation.PrOp2

/-!
# The products of the families of a diagram

A diagram of finite families of locally presentable linear categories, indexed by the simplices of a
simplicial set, has a diagram of categories: the products of the families.  The transformations of
diagrams of families are transformations of these products, and their modifications are those of the
products when the maps of indices agree.

## Main definitions and results

* `PrTensor.totalDiagram X`: the products of the families of a diagram.
* `PrTensor.totalFunctor`: the transformations of the products.
* `PrTensor.exists_totalFunctor_map_eq`: the modifications.
-/

universe w

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans Diagrams)

namespace PrTensor

variable {k : Type w} [Field k]

/-- The invertible 2-cells of families are natural isomorphisms. -/
@[simps]
def natIso {F G : PrOp2.{w} k} {f g : F ⟶ G} (α : f ≅ g) : f.functor ≅ g.functor where
  hom := α.hom.natTrans
  inv := α.inv.natTrans
  hom_inv_id := congrArg PrOp2.Hom₂.natTrans α.hom_inv_id
  inv_hom_id := congrArg PrOp2.Hom₂.natTrans α.inv_hom_id

/-- The diagram of the products of the families of a diagram in the finite families of locally
presentable categories. -/
def totalDiagram {K : SSet.{w + 2}} (X : Diagram K (PrOp2.{w} k)) :
    CatDiagram.{w + 2, w, w + 1} K where
  obj s := (X.obj s).total
  map e := (X.map e).functor
  comp t := natIso (X.comp t)

variable {K : SSet.{w + 2}} {X Y : Diagrams K (PrOp2.{w} k)}

/-- Isomorphisms are moved to the other side of an equation. -/
theorem eq_inv_comp_inv_comp {C : Type*} [Category C] {x₀ x₁ x₂ y₀ y₁ : C} {a : x₂ ⟶ y₀}
    {c : x₀ ⟶ y₁} (i : x₁ ≅ x₀) (j : x₂ ≅ x₁) (l : y₀ ≅ y₁)
    (h : a ≫ l.hom = 𝟙 _ ≫ j.hom ≫ 𝟙 _ ≫ i.hom ≫ 𝟙 _ ≫ c) : c ≫ l.inv = i.inv ≫ j.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h]
  simp

/-- Isomorphisms are moved to the other side of an equation. -/
theorem comp_inv_eq_inv_comp {C : Type*} [Category C] {x y z t : C} (i : x ≅ y) (j : z ≅ t)
    {a : x ⟶ z} {b : y ⟶ t} (h : a ≫ j.hom = i.hom ≫ b) : b ≫ j.inv = i.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The transformation of the products of families that a transformation of diagrams is. -/
def totalTrans (σ : X ⟶ Y) : CatTrans (totalDiagram X.as) (totalDiagram Y.as) where
  app s := (σ.app s).functor
  naturality e := (natIso (σ.naturality e)).symm
  naturality_comp {x y z e f g} t p := by
    have h : (σ.app z).functor.map ((X.as.comp t).hom.natTrans.app p) ≫
          (σ.naturality g).hom.natTrans.app p =
        𝟙 _ ≫ (σ.naturality f).hom.natTrans.app ((X.as.map e).functor.obj p) ≫ 𝟙 _ ≫
          (Y.as.map f).functor.map ((σ.naturality e).hom.natTrans.app p) ≫ 𝟙 _ ≫
            (Y.as.comp t).hom.natTrans.app ((σ.app x).functor.obj p) :=
      congrArg (fun α => NatTrans.app (PrOp2.Hom₂.natTrans α) p) (σ.naturality_comp t)
    exact eq_inv_comp_inv_comp ((Y.as.map f).functor.mapIso ((natIso (σ.naturality e)).app p))
      ((natIso (σ.naturality f)).app _) ((natIso (σ.naturality g)).app p) h

/-- The products of families, on transformations of diagrams and their modifications. -/
def totalFunctor : (X ⟶ Y) ⥤ CatTrans (totalDiagram X.as) (totalDiagram Y.as) where
  obj := totalTrans
  map {σ τ} α :=
    { app := fun s => (α.app s).natTrans
      naturality := fun {x y} e p => by
        have h : (α.app y).natTrans.app ((X.as.map e).functor.obj p) ≫
              (τ.naturality e).hom.natTrans.app p =
            (σ.naturality e).hom.natTrans.app p ≫
              (Y.as.map e).functor.map ((α.app x).natTrans.app p) :=
          congrArg (fun β => NatTrans.app (PrOp2.Hom₂.natTrans β) p) (α.naturality e)
        exact comp_inv_eq_inv_comp ((natIso (σ.naturality e)).app p)
          ((natIso (τ.naturality e)).app p) h }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (totalFunctor : (X ⟶ Y) ⥤ _).Faithful where
  map_injective {_ _} _ _ h := Diagrams.modification_ext fun s =>
    PrOp2.hom₂_ext (congrArg (fun m => CatTrans.Hom.app m s) h)

/-- A modification of the transformations of the products of families is one of transformations of
the diagrams if the latter have the same maps of indices. -/
theorem exists_totalFunctor_map_eq {σ τ : X ⟶ Y} (h : ∀ s, (σ.app s).index = (τ.app s).index)
    (m : totalFunctor.obj σ ⟶ totalFunctor.obj τ) : ∃ α : σ ⟶ τ, totalFunctor.map α = m := by
  refine ⟨⟨fun s => ⟨m.app s, h s⟩, fun {x y} e =>
    PrOp2.hom₂_ext (NatTrans.ext (funext fun p => ?_))⟩, rfl⟩
  exact comp_inv_eq_inv_comp ((natIso (σ.naturality e)).symm.app p)
    ((natIso (τ.naturality e)).symm.app p) (m.naturality e p)

end PrTensor

import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.PrTensor.PrOp2.Charts
import Canon.Lemmas.PrTensor.Proofs.PrOp2.TotalDiagrams

/-!
# Diagrams of charts

A diagram of charts has a diagram of categories, and it gives a diagram of finite families of
locally presentable categories.  The spines are a transformation from the diagram of categories to
the products of these families, and they are equivalences.

## Main definitions

* `PrTensor.PrOp2.Chart.points X`: the diagram of the categories of a diagram of charts.
* `PrTensor.PrOp2.Chart.spineTrans F X`: the transformation of the spines, for the image `X` of a
  diagram under a normal pseudofunctor `F`.
* `PrTensor.PrOp2.Chart.valueSpines Φ P x`: the case of a diagram of values.
-/

universe w v₁ v₂ u₁

noncomputable section

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans Diagrams mapDiagram pairDiagram valuesAt)

namespace PrTensor.PrOp2.Chart

variable {k : Type w} [Field k] {K : SSet.{w + 2}}

/-- The invertible 2-cells of charts are natural isomorphisms. -/
@[simps]
def functorIso {A B : Chart.{w} k} {F G : A ⟶ B} (α : F ≅ G) : F.functor ≅ G.functor where
  hom := α.hom.natTrans
  inv := α.inv.natTrans
  hom_inv_id := congrArg Hom₂.natTrans α.hom_inv_id
  inv_hom_id := congrArg Hom₂.natTrans α.inv_hom_id

/-- Equalities of 1-cells of charts are equalities of functors. -/
theorem functorIso_eqToIso {A B : Chart.{w} k} {F G : A ⟶ B} (h : F = G) :
    functorIso (eqToIso h) = eqToIso (congrArg Hom.functor h) := by
  subst h
  rfl

/-- The diagram of the categories of a diagram of charts. -/
@[simps]
def points (X : Diagram K (Chart.{w} k)) : CatDiagram.{w + 2, w, w + 1} K where
  obj s := (X.obj s).carrier
  map e := (X.map e).functor
  comp t := functorIso (X.comp t)

/-- If the 2-cells of a diagram of charts are equalities, so are those of its categories. -/
theorem points_comp_eq_eqToIso {X : Diagram K (Chart.{w} k)} {x y z : K _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} {t : Edge.CompStruct e f g} (h : ∃ p, X.comp t = eqToIso p) :
    ∃ p, (points X).comp t = eqToIso p := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, (congrArg functorIso hp).trans (functorIso_eqToIso p)⟩

variable {A B C : Chart.{w} k}

/-- The chosen 1-cells are read as the functors, compatibly with 2-cells. -/
theorem realize₂_app {F G : A ⟶ B} (η : F ⟶ G) (a : A.carrier) :
    (realize₂ η).natTrans.app (A.spine.obj a) ≫ (realization G).reading.hom.app a =
      (realization F).reading.hom.app a ≫ B.spine.map (η.natTrans.app a) :=
  Reading.cell_app _ _ _ _ a

/-- The chosen 1-cells are read as the functors, compatibly with composition. -/
theorem realizeComp_inv_app (F : A ⟶ B) (G : B ⟶ C) (a : A.carrier) :
    (realizeComp F G).inv.natTrans.app (A.spine.obj a) ≫
        (realization (F ≫ G)).reading.hom.app a =
      (realization G).hom.functor.map ((realization F).reading.hom.app a) ≫
        (realization G).reading.hom.app (F.functor.obj a) := by
  refine (Reading.cell_app _ _ _ _ a).trans ?_
  exact (congrArg (_ ≫ ·) (C.spine.map_id _)).trans (Category.comp_id _)

/-- Three successive readings. -/
theorem comp_comp_eq_of_readings {E : Type*} [Category E] {x₀ x₁ x₂ x₃ y₀ y₁ y₂ z : E}
    {r₀ : x₀ ⟶ x₁} {r₁ : x₁ ⟶ x₂} {r₂ : x₂ ⟶ x₃} {s₁ : x₁ ⟶ y₁} {s₂ : x₂ ⟶ y₂} {s₃ : x₃ ⟶ z}
    {u : x₀ ⟶ y₀} {v : y₀ ⟶ y₁} {c₁ : y₁ ⟶ y₂} {c₂ : y₂ ⟶ z} (h₂ : r₂ ≫ s₃ = s₂ ≫ c₂)
    (h₁ : r₁ ≫ s₂ = s₁ ≫ c₁) (h₀ : r₀ ≫ s₁ = u ≫ v) :
    ((r₀ ≫ r₁) ≫ r₂) ≫ s₃ = u ≫ v ≫ c₁ ≫ c₂ := by
  rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁, reassoc_of% h₀]

/-- The spines, as a transformation from the categories of a diagram of charts to the products of
the families of the diagram that it gives. -/
@[simps]
def spineTrans {E : Type u₁} [Bicategory.{v₁, v₂} E]
    (F : StrictlyUnitaryPseudofunctor E (Chart.{w} k)) (X : Diagram K E) :
    CatTrans (points (mapDiagram F X)) (totalDiagram (mapDiagram (F.comp (realize k)) X)) where
  app s := (F.obj (X.obj s)).spine
  naturality e := (realization (F.map (X.map e))).reading
  naturality_comp {_ _ z e f _} t a :=
    (comp_comp_eq_of_readings (realize₂_app (F.map₂ (X.comp t).hom) a)
      (realize₂_app (F.mapComp (X.map e) (X.map f)).inv a)
      (realizeComp_inv_app (F.map (X.map e)) (F.map (X.map f)) a)).trans
        (congrArg (fun t => _ ≫ _ ≫ t) ((F.obj (X.obj z)).spine.map_comp _ _).symm)

/-- The transformation of the spines of a diagram of values. -/
def valueSpines {B : Type u₁} [Bicategory.{v₁, v₂} B] {T : Type (w + 2)} [Category.{0} T]
    (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete T) (Chart.{w} k)) (P : K ⟶ nerve T)
    (x : B) : CatTrans (points (valuesAt Φ P x).as)
      (totalDiagram (valuesAt (Φ.comp (realize k)) P x).as) :=
  spineTrans Φ (pairDiagram (Diagrams.const K x).as P)

end PrTensor.PrOp2.Chart

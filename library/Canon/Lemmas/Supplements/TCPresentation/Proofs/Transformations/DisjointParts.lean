/-
Diagrams on cylinders that are constant over disjoint parts of the shape.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ConstantPart

/-!
# Diagrams on cylinders that are constant over disjoint parts of the shape

A transformation of diagrams that is an identity over disjoint parts of the shape is a diagram on
the cylinder that is constant over these parts.

## Main definitions and results

* `Supplements.disjointUnion`: the disjoint union of simplicial sets.
* `Supplements.restrictMap_desc_eq`: a transformation that is an identity over the parts is one
  over their disjoint union.
* `Supplements.exists_curry_eq_arrowDiagram_of_parts`: the diagram on the cylinder.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams

namespace Supplements

variable {I : Type}

section Union

variable {A : I → SSet.{u}} {K : SSet.{u}}

variable (A) in
/-- The disjoint union of simplicial sets. -/
def disjointUnion : SSet.{u} where
  obj n := Σ i, (A i).obj n
  map f := ↾fun x => ⟨x.1, (A x.1).map f x.2⟩

/-- The map from a disjoint union that maps on the parts give. -/
def disjointUnion.desc (g : ∀ i, A i ⟶ K) : disjointUnion A ⟶ K where
  app n := ↾fun x => (g x.1).app n x.2
  naturality _ _ f := by
    ext x
    exact NatTrans.naturality_apply (g x.1) f x.2

/-- The inclusion of a part of a disjoint union. -/
def disjointUnion.incl (i : I) : A i ⟶ disjointUnion A where
  app n := ↾fun x => ⟨i, x⟩

end Union

/-- An equality of objects is an identity. -/
theorem eqToHom_heq_id {C : Type*} [CategoryStruct C] {X Y : C} (h : X = Y) :
    eqToHom h ≍ 𝟙 X := by
  subst h
  rfl

section Identity

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{u}} {X Y : Diagrams K B} {σ : X ⟶ Y}
  {h : X = Y} (hσ : σ = eqToHom h)

include hσ

/-- The 1-cells of an equality of diagrams are identities. -/
theorem app_heq_id (x : K _⦋0⦌) : σ.app x ≍ 𝟙 (X.as.obj x) := by
  subst h hσ
  rfl

/-- The 2-cells of an equality of diagrams are those of an identity. -/
theorem naturality_heq_id {x y : K _⦋0⦌} (e : Edge x y) :
    σ.naturality e ≍ Trans.naturality (𝟙 X) e := by
  subst h hσ
  rfl

end Identity

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{max v w w'}}
  {A : I → SSet.{max v w w'}} (g : ∀ i, A i ⟶ K) {X Y : Diagrams K B}

/-- Diagrams that are equal over the parts of a disjoint union are equal over it. -/
theorem restrictObj_desc_eq (h : ∀ i, restrictObj (g i) X = restrictObj (g i) Y) :
    restrictObj (disjointUnion.desc g) X = restrictObj (disjointUnion.desc g) Y := by
  refine congrArg Diagrams.mk (Diagram.homEquiv.injective ?_)
  rw [homEquiv_comap, homEquiv_comap]
  ext n ⟨i, x⟩
  have := congrArg (fun W : Diagrams (A i) B => (Diagram.homEquiv W.as).app n x) (h i)
  rwa [homEquiv_comap, homEquiv_comap] at this

variable {σ : X ⟶ Y} (h : ∀ i, restrictObj (g i) X = restrictObj (g i) Y)
  (hσ : ∀ i, restrictMap (g i) σ = eqToHom (h i))

include hσ

/-- A transformation that is an identity over the parts of a disjoint union is one over it. -/
theorem restrictMap_desc_eq :
    restrictMap (disjointUnion.desc g) σ = eqToHom (restrictObj_desc_eq g h) := by
  refine eq_of_heq (HEq.trans ?_ (eqToHom_heq_id _).symm)
  refine trans_heq rfl (restrictObj_desc_eq g h).symm (fun x => ?_) fun {x y} e => ?_
  · exact app_heq_id (hσ x.1) x.2
  · obtain ⟨⟨i, e⟩, rfl, rfl⟩ := e
    exact naturality_heq_id (hσ i) (Edge.mk' e)

/-- A transformation that is an identity over disjoint parts of the shape is a diagram on the
cylinder that is constant over these parts. -/
theorem exists_curry_eq_arrowDiagram_of_parts
    (hg : ∀ n, Function.Injective fun p : Σ i, (A i).obj n => (g p.1).app n p.2) :
    ∃ Z : Diagram (tensorObj K Δ[1]) B, curry Z = arrowDiagram σ ∧
      ∀ i, Z.comap (whiskerRight (g i) Δ[1]) = (X.as.comap (g i)).comap (fst (A i) Δ[1]) := by
  have : Mono (disjointUnion.desc g) :=
    (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 (hg n)
  obtain ⟨Z, hZ, h'⟩ := exists_curry_eq_arrowDiagram (disjointUnion.desc g) _
    (restrictMap_desc_eq g h hσ)
  exact ⟨Z, hZ, fun i => congrArg (Diagram.comap (whiskerRight (disjointUnion.incl i) Δ[1])) h'⟩

end Supplements

import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.InverseCells
import Canon.Lemmas.PrTensor.Proofs.GridCells.OverlappingParts
import Canon.Lemmas.PrTensor.Proofs.GridCells.Parts
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Algebra
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Members
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.LiftBoxes

/-!
# Diagrams of planes

A plane of finite families of locally presentable categories over a product of two ordinals is a
diagram of shape the product of the ordinals.  The morphisms of planes are then the transformations
of these diagrams that keep the indices and are equivalences over the boxes with a constant side,
and their icons are the modifications.  All of this is strictly compatible with restrictions, and
every Segal diagram is equivalent to that of a plane.

## Main definitions

* `PrTensor.planeOn`, `PrTensor.homOn`: the restrictions along maps of pairs of ordinals.
* `PrTensor.PlaneDiagrams`: planes as diagrams.
* `PrTensor.PlaneDiagrams.between`: the transformations between diagrams of planes.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open ComparisonTheorems.TCPresentation.Diagrams
open Supplements (HasInverse)
open PrTensor.AlgebraPoints (shapeMap)

namespace PrTensor

/-- The restriction of a plane along a map of pairs of ordinals. -/
abbrev planeOn {k : Type u} [Field k] {I I' : Fin 2 → SimplexCategory}
    (A : PlaneData k (I 0) (I 1)) (f : I' ⟶ I) : PlaneData k (I' 0) (I' 1) :=
  A.restrict (f 0).toOrderHom (f 1).toOrderHom

section Restrict

variable {k : Type u} [Field k] {I I' I'' : Fin 2 → SimplexCategory} {A B : PlaneData k (I 0) (I 1)}

/-- The restriction of a restriction of a plane. -/
theorem planeOn_planeOn (A : PlaneData k (I 0) (I 1)) (f : I' ⟶ I) (g : I'' ⟶ I') :
    planeOn (planeOn A f) g = planeOn A (g ≫ f) :=
  Plane.restrict_restrict A _ _ _ _

/-- The restriction of a morphism of planes along a map of pairs of ordinals. -/
abbrev homOn (G : PlaneHom A B) (f : I' ⟶ I) : PlaneHom (planeOn A f) (planeOn B f) :=
  G.restrict (f 0).toOrderHom (f 1).toOrderHom

/-- The restriction of a restriction of a morphism of planes. -/
theorem homOn_homOn (G : PlaneHom A B) (f : I' ⟶ I) (g : I'' ⟶ I') :
    homOn (homOn G f) g ≍ homOn G (g ≫ f) :=
  HEq.rfl

variable {I₁ : Fin 2 → SimplexCategory} {f : I' ⟶ I} {g : I'' ⟶ I'} {f' : I₁ ⟶ I} {g' : I'' ⟶ I₁}
  (h : g ≫ f = g' ≫ f')

include h

/-- The restrictions of a plane to a common part of two parts. -/
theorem planeOn_eq_of_comp (A : PlaneData k (I 0) (I 1)) :
    planeOn (planeOn A f) g = planeOn (planeOn A f') g' := by
  rw [planeOn_planeOn, planeOn_planeOn, h]

/-- The restrictions of a morphism of planes to a common part of two parts. -/
theorem homOn_heq_of_comp (G : PlaneHom A B) : homOn (homOn G f) g ≍ homOn (homOn G f') g' := by
  have key {f f' : I'' ⟶ I} (h : f = f') : homOn G f ≍ homOn G f' := by
    subst h
    rfl
  exact (homOn_homOn G f g).trans ((key h).trans (homOn_homOn G f' g').symm)

end Restrict

/-- Planes as diagrams, strictly compatibly with restrictions. -/
structure PlaneDiagrams (k : Type u) [Field k] where
  /-- The diagram of a plane. -/
  obj {I : Fin 2 → SimplexCategory} (A : PlaneData k (I 0) (I 1)) :
    Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)
  /-- The transformations of the morphisms of planes, and the modifications of icons. -/
  hom {I : Fin 2 → SimplexCategory} (A B : PlaneData k (I 0) (I 1)) :
    PlaneHom A B ⥤ (obj A ⟶ obj B)
  full {I : Fin 2 → SimplexCategory} (A B : PlaneData k (I 0) (I 1)) : (hom A B).Full
  faithful {I : Fin 2 → SimplexCategory} (A B : PlaneData k (I 0) (I 1)) : (hom A B).Faithful
  keepsIndices {I : Fin 2 → SimplexCategory} {A B : PlaneData k (I 0) (I 1)} (F : PlaneHom A B) :
    KeepsIndices ((hom A B).obj F)
  exists_iso {I : Fin 2 → SimplexCategory} {A B : PlaneData k (I 0) (I 1)} {σ : obj A ⟶ obj B}
    (hσ : KeepsIndices σ) (h : ∀ s : (NDelta.over.{u + 2} I) _⦋0⦌,
      (∃ i, ∀ a b, gridChain s i a = gridChain s i b) → HasInverse (σ.app s)) :
    ∃ F, Nonempty ((hom A B).obj F ≅ σ)
  nonempty_id_iso {I : Fin 2 → SimplexCategory} (A : PlaneData k (I 0) (I 1)) :
    Nonempty ((hom A A).obj (PlaneHom.id A) ≅ 𝟙 (obj A))
  nonempty_comp_iso {I : Fin 2 → SimplexCategory} {A B C : PlaneData k (I 0) (I 1)}
    (F : PlaneHom A B) (G : PlaneHom B C) :
    Nonempty ((hom A B).obj F ≫ (hom B C).obj G ≅ (hom A C).obj (F.comp G))
  exists_trans {I : Fin 2 → SimplexCategory} {X : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}
    (hX : IsSegalDiagram X.as) : ∃ (A : PlaneData k (I 0) (I 1)) (ψ : X ⟶ obj A),
      KeepsIndices ψ ∧ ∀ s, HasInverse (ψ.app s)
  restrictObj_obj {I I' : Fin 2 → SimplexCategory} (f : I' ⟶ I) (A : PlaneData k (I 0) (I 1)) :
    restrictObj (shapeMap f) (obj A) = obj (planeOn A f)
  hom_restrict {I I' : Fin 2 → SimplexCategory} (f : I' ⟶ I) (A B : PlaneData k (I 0) (I 1)) :
    hom A B ⋙ restrictFunctor (shapeMap f) (obj A) (obj B) ≍
      PlaneHom.restrictFunctor (f 0).toOrderHom (f 1).toOrderHom ⋙ hom (planeOn A f) (planeOn B f)

namespace PlaneDiagrams

variable {k : Type u} [Field k] (W : PlaneDiagrams k) {I I' : Fin 2 → SimplexCategory}

section

variable {A B : PlaneData k (I 0) (I 1)}

/-- The transformations between the diagrams of two planes. -/
def between {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : X = W.obj A)
    (hY : Y = W.obj B) : PlaneHom A B ⥤ (X ⟶ Y) :=
  match X, Y, hX, hY with
  | _, _, rfl, rfl => W.hom A B

variable {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : X = W.obj A)
  (hY : Y = W.obj B)

instance : (W.between hX hY).Full := by
  subst hX hY
  exact W.full A B

instance : (W.between hX hY).Faithful := by
  subst hX hY
  exact W.faithful A B

variable {W} in
include hX in
/-- The restriction of the diagram of a plane is that of its restriction. -/
theorem restrict_eq (f : I' ⟶ I) : restrictObj (shapeMap f) X = W.obj (planeOn A f) := by
  subst hX
  exact W.restrictObj_obj f A

/-- The restrictions of the transformations of morphisms of planes. -/
theorem between_comp_restrictFunctor {f : I' ⟶ I} {q : NDelta.over.{u + 2} I' ⟶ NDelta.over I}
    (hq : shapeMap f = q) (hX' : restrictObj q X = W.obj (planeOn A f))
    (hY' : restrictObj q Y = W.obj (planeOn B f)) : W.between hX hY ⋙ restrictFunctor q X Y =
      PlaneHom.restrictFunctor (f 0).toOrderHom (f 1).toOrderHom ⋙ W.between hX' hY' := by
  subst hX hY hq
  refine eq_of_heq ((W.hom_restrict f A B).trans ?_)
  have key : ∀ {X' Y' : Diagrams (NDelta.over.{u + 2} I') (PrOp2.{u} k)}
      (hX' : X' = W.obj (planeOn A f)) (hY' : Y' = W.obj (planeOn B f)),
      PlaneHom.restrictFunctor (A := A) (B := B) (f 0).toOrderHom (f 1).toOrderHom ⋙
          W.hom (planeOn A f) (planeOn B f) ≍
        PlaneHom.restrictFunctor (f 0).toOrderHom (f 1).toOrderHom ⋙ W.between hX' hY' := by
    rintro _ _ rfl rfl
    rfl
  exact key hX' hY'

end

end PlaneDiagrams

end PrTensor

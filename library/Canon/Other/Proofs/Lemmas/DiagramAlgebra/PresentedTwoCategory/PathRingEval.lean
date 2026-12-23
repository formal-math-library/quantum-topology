import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRing
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Evaluating the ring of 2-arrows

An evaluation of combinations of diagrams between finitely many paths as morphisms between objects
of a linear category, compatible with stacking and zero on the relations, gives an algebra map
from the ring of 2-arrows to the endomorphisms of the formal sum of the objects.

## Main definitions

* `Canon.TwoPresentation.PathEval`: the evaluations.
* `Canon.TwoPresentation.PathEval.hom`: the algebra map.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w v₁ u₁

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

namespace TwoPresentation

variable (S) in
/-- Objects for finitely many paths and compatible morphisms for the combinations of diagrams
between them, zero on the relations. -/
structure PathEval (lam : X) (π : ι → List L) (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] where
  /-- The object of a path. -/
  obj : ι → C
  /-- The morphism of a combination of diagrams. -/
  map : ∀ s t, S.quiver.DiagramAlgebra k →ₗ[k] (obj s ⟶ obj t)
  map_one : ∀ s, map s s 1 = 𝟙 _
  map_mul : ∀ {s r t a b}, a ∈ S.quiver.diagrams k (π s) (π r) →
    b ∈ S.quiver.diagrams k (π r) (π t) → map s t (a * b) = map s r a ≫ map r t b
  map_relations : ∀ {s t a}, a ∈ S.relations lam (π s) (π t) → map s t a = 0

namespace PathEval

attribute [local instance] CategoryTheory.Mat_.linear

variable {lam : X} {π : ι → List L} (E : PathEval S lam π C)

/-- The formal sum of the objects. -/
def total : Mat_ C := ⟨Fin (Fintype.card ι), fun i => E.obj ((Fintype.equivFin ι).symm i)⟩

/-- The matrix of morphisms of a matrix of diagrams, stacking turned into composition. -/
def matrixHom : S.pathMatrices π →ₐ[k] (End E.total)ᵐᵒᵖ :=
  AlgHom.ofLinearMap
    { toFun := fun M => MulOpposite.op (show End E.total from fun i j =>
        E.map ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)
          (M.1 ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)))
      map_add' := fun M N => by
        refine MulOpposite.unop_injective ?_
        funext i j
        exact map_add _ _ _
      map_smul' := fun c M => by
        refine MulOpposite.unop_injective ?_
        funext i j
        exact (E.map _ _).map_smul c _ }
    (by
      refine MulOpposite.unop_injective ?_
      funext i j
      show E.map _ _ ((1 : Matrix ι ι (S.quiver.DiagramAlgebra k)) _ _) =
        (𝟙 E.total : E.total ⟶ E.total) i j
      rcases eq_or_ne i j with rfl | h
      · rw [Matrix.one_apply_eq, E.map_one, Mat_.id_apply_self]
        rfl
      · refine ((congrArg (E.map _ _) (Matrix.one_apply_ne
          fun e => h ((Equiv.injective _) e))).trans (map_zero _)).trans ?_
        exact (Mat_.id_apply_of_ne _ _ _ h).symm)
    fun M N => by
      refine MulOpposite.unop_injective ?_
      funext i j
      refine Eq.trans ?_ (Mat_.comp_apply _ _ i j).symm
      show E.map _ _ ((M.1 * N.1) _ _) = _
      rw [Matrix.mul_apply, map_sum]
      refine (Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun l => ?_).symm
      exact (E.map_mul (M.2 _ _) (N.2 _ _)).symm

lemma matrixHom_apply (M : S.pathMatrices π) (i j : Fin (Fintype.card ι)) :
    (E.matrixHom M).unop i j = E.map ((Fintype.equivFin ι).symm i)
      ((Fintype.equivFin ι).symm j) (M.1 ((Fintype.equivFin ι).symm i)
        ((Fintype.equivFin ι).symm j)) :=
  rfl

/-- The algebra map on the ring of 2-arrows. -/
def hom : S.PathRing lam π →ₐ[k] (End E.total)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (S.pathRelations lam π) E.matrixHom fun M hM => by
    refine MulOpposite.unop_injective ?_
    funext i j
    exact (E.matrixHom_apply M i j).trans (E.map_relations (hM _ _))

lemma hom_mk (M : S.pathMatrices π) : E.hom (PathRing.mk M) = E.matrixHom M :=
  rfl

/-- A single diagram acts in one entry. -/
lemma hom_single_eq_zero {s t : ι} {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (π s) (π t)) (h : E.map s t a = 0) :
    E.hom (PathRing.mk (PathRing.single s t a ha)) = 0 := by
  refine MulOpposite.unop_injective ?_
  funext i j
  refine (E.matrixHom_apply _ i j).trans ?_
  show E.map _ _ (Matrix.single s t a _ _) = 0
  rw [Matrix.single_apply]
  split_ifs with hst
  · obtain ⟨rfl, rfl⟩ := hst
    exact h
  · exact map_zero _

/-- A diagonal matrix whose entries act by one scalar acts by that scalar. -/
lemma hom_eq_algebraMap {M : S.pathMatrices π} {c : k}
    (hne : ∀ s t, s ≠ t → (M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t = 0)
    (h : ∀ s, E.map s s ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s s) = c • 𝟙 _) :
    E.hom (PathRing.mk M) = algebraMap k _ c := by
  refine MulOpposite.unop_injective ?_
  funext i j
  refine (E.matrixHom_apply M i j).trans ?_
  show _ = (c • 𝟙 E.total : E.total ⟶ E.total) i j
  rcases eq_or_ne i j with rfl | hij
  · rw [h]
    show _ = c • (𝟙 E.total : E.total ⟶ E.total) i i
    rw [Mat_.id_apply_self]
    rfl
  · refine ((congrArg (E.map _ _) (hne _ _ fun e => hij ((Equiv.injective _) e))).trans
      (map_zero _)).trans ?_
    show _ = c • (𝟙 E.total : E.total ⟶ E.total) i j
    rw [Mat_.id_apply_of_ne _ _ _ hij]
    exact (smul_zero (A := E.total.X i ⟶ E.total.X j) c).symm

end PathEval

end TwoPresentation

end Canon

end

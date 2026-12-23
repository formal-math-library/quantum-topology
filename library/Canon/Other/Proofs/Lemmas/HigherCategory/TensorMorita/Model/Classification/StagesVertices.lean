import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TwoStages

/-!
# Vertices of morphisms after classifying in two directions

A vertex of morphisms, read as a simplex in the direction of its classification, gives a vertex of
each classified space. The maps of morphisms of the two stages send it to that vertex.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

open MultiSimplex

/-- A vertex read as a simplex in a direction. -/
noncomputable def selfSimplex {n : ℕ} (i : Fin n) {X : MultiSimplicialSpace.{u} n}
    {k : MultiSimplex n} (z : (X.obj (op k)) _⦋0⦌) :
    SSet.stdSimplex.{u}.obj (k i) ⟶ (directionVertices i X).obj (op k) :=
  (SSet.yonedaEquiv (X := (directionVertices i X).obj (op k)) (n := k i)).symm
    ((X.map (GammaSpace.directionSelf i k).op).app (op ⦋0⦌) z)

/-- An object read as a simplex in a direction is the constant one at it. -/
theorem selfSimplex_object {n : ℕ} (i : Fin n) {X : MultiSimplicialSpace.{u} n} (x : X.Object) :
    selfSimplex i (k := MultiSimplex.zero n) x =
      SSet.const (objectVertex i x (op (MultiSimplex.zero n))) := by
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  refine Eq.trans ?_ ((congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
    ((directionVertices i X).obj (op (MultiSimplex.zero n))).map g.op
      (objectVertex i x (op (MultiSimplex.zero n)))) (Subsingleton.elim _ (𝟙 _))).trans
        (Functor.map_id_apply _ _ _)).symm
  exact congrArg (fun g : (directionFunctor i (MultiSimplex.zero n)).obj ⦋0⦌ ⟶ MultiSimplex.zero n ↦
    (X.map g.op).app (op ⦋0⦌) x) (funext fun j ↦ Subsingleton.elim _ _)

section

variable {n : ℕ} (X : MultiSimplicialSpace.{u} (n + 1))

/-- An edge of the slice read in the first direction is itself read there. -/
theorem yonedaEquiv_symm_sliceVerticesIso (k : (MultiSimplex n)ᵒᵖ)
    (e : ((X.slice.obj (op ⦋1⦌)).obj k) _⦋0⦌) :
    (SSet.yonedaEquiv (X := (directionVertices 0 X).obj (edgeIndex k)) (n := ⦋1⦌)).symm
        ((sliceVerticesIso X ⦋1⦌ k).hom.app (op ⦋1⦌) e) =
      selfSimplex 0 (k := (cons n).obj (⦋1⦌, k.unop)) e := by
  refine congrArg (SSet.yonedaEquiv (X := (directionVertices 0 X).obj (edgeIndex k))
    (n := ⦋1⦌)).symm ?_
  refine congrArg (fun g : (directionFunctor 0 ((cons n).obj (⦋1⦌, k.unop))).obj ⦋1⦌ ⟶
    (cons n).obj (⦋1⦌, k.unop) ↦ (X.map g.op).app (op ⦋0⦌) e) (funext fun j ↦ ?_)
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rfl

end

variable {n : ℕ} {X B Y : MultiSimplicialSpace.{u} (n + 2)}
  [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]
  [∀ k, SSet.Quasicategory ((directionVertices 0 B).obj k)]
  (u : classify 1 X ⟶ B) (v : classify 0 B ⟶ Y) (hB : IsInjectivelyFibrant B) {x y : X.Object}

/-- The classified morphism of a vertex of morphisms goes to the vertex it gives in the last
space. -/
theorem stagesClassifiedHom_app_zero {k : MultiSimplex (n + 1)}
    (z : ((classify 0 (Hom x y)).obj (op k)) _⦋0⦌) (e : ((Hom x y).obj (op k)) _⦋0⦌)
    (hz : z.1 = ihomVertex (selfSimplex 0 e))
    (w₁ : ((classify 1 X).obj (op ((cons (n + 1)).obj (⦋1⦌, k)))) _⦋0⦌)
    (h₁ : w₁.1 = ihomVertex (selfSimplex 1 (k := (cons (n + 1)).obj (⦋1⦌, k)) e.1))
    (w₂ : ((classify 0 B).obj (op ((cons (n + 1)).obj (⦋1⦌, k)))) _⦋0⦌)
    (h₂ : w₂.1 = ihomVertex (selfSimplex 0 (k := (cons (n + 1)).obj (⦋1⦌, k))
      ((u.app (op ((cons (n + 1)).obj (⦋1⦌, k)))).app (op ⦋0⦌) w₁))) :
    (((stagesClassifiedHom u v hB x y).app (op k)).app (op ⦋0⦌) z).1 =
      (v.app (op ((cons (n + 1)).obj (⦋1⦌, k)))).app (op ⦋0⦌) w₂ := by
  let K := (cons (n + 1)).obj (⦋1⦌, k)
  have e₁ : (((classifyHomSecond x y).app (op k)).app (op ⦋0⦌) z).1 = w₁ := by
    refine Subtype.ext (Eq.trans ?_ h₁.symm)
    refine (congrArg (((ihom (SSet.stdSimplex.{u}.obj (k 0))).map
      ((secondVertices X x y).app (op k))).app _) hz).trans
      ((ihom_map_app_ihomVertex _ _).trans (congrArg ihomVertex ?_))
    refine (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg (SSet.yonedaEquiv (X := (directionVertices 1 X).obj (op K)) (n := k 0)).symm ?_)
    refine (Functor.map_comp_apply (X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
      _ _ e.1).symm.trans ?_
    refine congrArg (fun g : (directionFunctor 1 K).obj (k 0) ⟶ K ↦
      (X.map g.op).app (op ⦋0⦌) e.1) (funext fun j ↦ ?_)
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => exact Category.id_comp (GammaSpace.directionSelf 0 k 0)
      | succ l => exact Category.id_comp (GammaSpace.directionSelf 0 k l.succ)
  refine congrArg ((v.app (op K)).app (op ⦋0⦌)) (Subtype.ext (Eq.trans ?_ h₂.symm))
  refine (homToClassify_app_zero _ _ hB (op k) _).trans (congrArg ihomVertex ?_)
  refine (yonedaEquiv_symm_sliceVerticesIso B (op k) _).trans
    (congrArg (selfSimplex 0 (k := K)) ?_)
  exact congrArg ((u.app (op K)).app (op ⦋0⦌)) e₁

end Canon.MultiSimplicialSpace

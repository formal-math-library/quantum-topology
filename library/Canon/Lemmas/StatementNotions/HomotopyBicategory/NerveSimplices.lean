/-
Simplices of the nerve of a category in the first of three directions.
-/
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.StatementNotions.SegalTriequivalence.ConstantSpace

/-!
# Simplices of the nerve of a category

In the nerve of a category, in the first of three directions, the objects of the space of simplices
over given objects are the chains of morphisms through these objects.

## Main results

* `StatementNotions.obj_nerve_simplex`, `StatementNotions.existsUnique_nerve_simplex`: the simplices are
  the chains.
* `StatementNotions.nerve_simplexMap`: faces and degeneracies.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie

namespace StatementNotions

/-- Tuples with the same entries are equal. -/
theorem tuplePow_ext {n : ℕ} {M : NUpleSimplicialSpace.{u} n} {K : (Fin n → SimplexCategory)ᵒᵖ} :
    ∀ {N : ℕ} {a b : ((tuplePow M N).obj K) _⦋0⦌}, (∀ i, ((tuplePr M i).app K).app (op ⦋0⦌) a =
      ((tuplePr M i).app K).app (op ⦋0⦌) b) → a = b
  | 0, _, _, h => h 0
  | _ + 1, _, _, h => Prod.ext (h 0) (tuplePow_ext fun i => h i.succ)

variable {C : Type u} [SmallCategory C]

/-- The nerve of a category in the first of three directions is a 3-fold Segal space. -/
theorem isNFoldSegal_nerve_extension (C : Type u) [SmallCategory C] :
    IsNFoldSegal (n := 3) (discreteSpace.obj (nerve C)).extension.extension :=
  isNFoldSegal_extension (fun _ => discrete_kanComplex _)
    (isNFoldSegal_extension (fun _ => discrete_kanComplex _) (discreteSpace.isNFoldSegal_nerve C))

variable {n : ℕ} {x : Fin (n + 1) → (discreteSpace.obj (nerve C)).extension.extension.Obj}

/-- A chain has the vertices `x` exactly when it runs through the objects `x`. -/
theorem vertexTuple_nerve_eq_iff (σ : ComposableArrows C n) :
    ((vertexTuple (n := 2) (discreteSpace.obj (nerve C)).extension.extension n).app
          (op (zeroIndex 2))).app (op ⦋0⦌) σ =
        ((objTuple (n := 2) (discreteSpace.obj (nerve C)).extension.extension x).app
          (op (zeroIndex 2))).app (op ⦋0⦌) pointVertex ↔
      ∀ i, σ.obj i = nerveEquiv (C := C) (x i) := by
  let Y := curry (n := 2) (discreteSpace.obj (nerve C)).extension.extension
  have h₁ : ∀ i, ((tuplePr (Y _⦋0⦌) i).app (op (zeroIndex 2))).app (op ⦋0⦌)
      (((vertexTuple (n := 2) (discreteSpace.obj (nerve C)).extension.extension n).app
        (op (zeroIndex 2))).app (op ⦋0⦌) σ) =
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ := fun i =>
    congrArg (fun φ : Y _⦋n⦌ ⟶ Y _⦋0⦌ => (φ.app (op (zeroIndex 2))).app (op ⦋0⦌) σ)
      (tupleLift_pr _ i)
  have h₂ : ∀ i, ((tuplePr (Y _⦋0⦌) i).app (op (zeroIndex 2))).app (op ⦋0⦌)
      (((objTuple (n := 2) (discreteSpace.obj (nerve C)).extension.extension x).app
        (op (zeroIndex 2))).app (op ⦋0⦌) pointVertex) = x i := fun i => by
    refine (congrArg (fun φ : (Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ Y _⦋0⦌ =>
      (φ.app (op (zeroIndex 2))).app (op ⦋0⦌) pointVertex) (tupleLift_pr _ i)).trans ?_
    change (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (x i) = x i
    rw [SimplexCategory.const_eq_id]
    rfl
  have h₃ : ∀ i, (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ = x i ↔
      σ.obj i = nerveEquiv (C := C) (x i) := fun i => nerveEquiv.apply_eq_iff_eq.symm
  exact ⟨fun h i => (h₃ i).1 ((h₁ i).symm.trans ((congrArg _ h).trans (h₂ i))),
    fun h => tuplePow_ext fun i => (h₁ i).trans (((h₃ i).2 (h i)).trans (h₂ i).symm)⟩

/-- The chain under a simplex runs through its vertices. -/
theorem obj_nerve_simplex
    (u : (simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension x).Obj)
    (i : Fin (n + 1)) :
    (show ComposableArrows C n from objMap (hoPullbackFunctor.fst _ _ :
      simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension x ⟶ _) u).obj i =
        nerveEquiv (C := C) (x i) :=
  (vertexTuple_nerve_eq_iff _).1 (discreteFibre.fst_mem (A := (nerve C) _⦋n⦌)
    (hasConstantPaths_tuplePow (fun _ => hasConstantPaths_discrete _) n _) u) i

/-- Every chain through the objects `x` lies under exactly one simplex. -/
theorem existsUnique_nerve_simplex (σ : ComposableArrows C n)
    (h : ∀ i, σ.obj i = nerveEquiv (C := C) (x i)) :
    ∃! u : (simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension x).Obj,
      objMap (hoPullbackFunctor.fst _ _ :
        simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension x ⟶ _) u = σ := by
  let e := discreteFibre.vertexEquiv (A := (nerve C) _⦋n⦌)
    (hasConstantPaths_tuplePow
      (X := (curry (n := 2) (discreteSpace.obj (nerve C)).extension.extension) _⦋0⦌)
      (fun _ => hasConstantPaths_discrete _) n (op (zeroIndex 2)))
    ((vertexTuple (n := 2) (discreteSpace.obj (nerve C)).extension.extension n).app
      (op (zeroIndex 2)))
    ((objTuple (n := 2) (discreteSpace.obj (nerve C)).extension.extension x).app (op (zeroIndex 2)))
  have h' := (vertexTuple_nerve_eq_iff σ).2 h
  exact ⟨e.symm ⟨σ, h'⟩, discreteFibre.fst_vertexEquiv_symm _ _ _ _, fun u hu =>
    e.injective (Subtype.ext (((discreteFibre.vertexEquiv_val _ _ _ _).trans hu).trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨σ, h'⟩)).symm))⟩

/-- Maps of labelled simplices act on chains by their simplicial operators. -/
theorem nerve_simplexMap
    {s t : LabelledSimplex (discreteSpace.obj (nerve C)).extension.extension.Obj} (e : s ⟶ t)
    (u : (simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension t.vert).Obj) :
    objMap (hoPullbackFunctor.fst _ _ :
        simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension s.vert ⟶ _)
      (objMap (simplexMap (n := 2) _ e) u) =
      (nerve C).map e.1.op (objMap (hoPullbackFunctor.fst _ _ :
        simplexSpace (n := 2) (discreteSpace.obj (nerve C)).extension.extension t.vert ⟶ _) u) := by
  have h : simplexMap (n := 2) (discreteSpace.obj (nerve C)).extension.extension e ≫
        hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫
        (curry (n := 2) (discreteSpace.obj (nerve C)).extension.extension).map e.1.op :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun ψ : simplexSpace (n := 2) _ t.vert ⟶ _ => objMap ψ u) h

end StatementNotions

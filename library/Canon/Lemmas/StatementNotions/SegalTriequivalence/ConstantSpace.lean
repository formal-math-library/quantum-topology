/-
Simplices of a constant discrete space.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.ConstantPathsFibre

/-!
# Simplices of a constant discrete space

In a constant multi-simplicial space on a set there is one simplex over a constant tuple of objects
and none over another tuple. The homotopy 2-category of these simplices is thin.

## Main results

* `StatementNotions.hasConstantPaths_simplexSpace`: spaces of simplices have only constant paths if
  the levels have.
* `StatementNotions.subsingleton_simplexSpace_const`: on a set there is at most one simplex over a
  tuple of objects.
* `StatementNotions.eq_of_simplex`: the objects of a simplex on a set are equal.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace StatementNotions

section Paths

variable {n : ℕ}

/-- Powers of a space with only constant paths have only constant paths. -/
theorem hasConstantPaths_tuplePow {X : NUpleSimplicialSpace.{u} n}
    (h : ∀ K, HasConstantPaths (X.obj K)) :
    ∀ (N : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ), HasConstantPaths ((tuplePow X N).obj K)
  | 0, K => h K
  | N + 1, K => (h K).tensor (hasConstantPaths_tuplePow h N K)

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {N : ℕ}

/-- Spaces of simplices have only constant paths if the levels have. -/
theorem hasConstantPaths_simplexSpace (h : ∀ K, HasConstantPaths (X.obj K))
    (v : Fin (N + 1) → X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((simplexSpace X v).obj K) :=
  HasConstantPaths.hoPullback (h _) hasConstantPaths_point
    (hasConstantPaths_tuplePow (X := X.curry _⦋0⦌) (fun _ => h _) N K) _ _

/-- The simplex of a vertex of a space of simplices. -/
abbrev toSimplex (v : Fin (N + 1) → X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((simplexSpace X v).obj K) _⦋0⦌ → ((X.curry _⦋N⦌).obj K) _⦋0⦌ :=
  ((hoPullbackFunctor.fst (vertexTuple X N) (objTuple X v)).app K).app (op ⦋0⦌)

theorem toSimplex_injective (h : ∀ K, HasConstantPaths (X.obj K)) (v : Fin (N + 1) → X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Function.Injective (toSimplex v K) :=
  hoPullback.fst_app_injective
    (hasConstantPaths_tuplePow (X := X.curry _⦋0⦌) (fun _ => h _) N K) _ _

/-- If each level has at most one vertex and only constant paths, so have spaces of simplices. -/
theorem subsingleton_simplexSpace (h : ∀ K, HasConstantPaths (X.obj K))
    (h' : ∀ K, Subsingleton ((X.obj K) _⦋0⦌)) (v : Fin (N + 1) → X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Subsingleton (((simplexSpace X v).obj K) _⦋0⦌) :=
  ⟨fun _ _ => toSimplex_injective h v K ((h' _).elim _ _)⟩

end Paths

section Constant

variable {S : Type u} {n N : ℕ}

/-- The constant space on a set. -/
abbrev constSpace (n : ℕ) (S : Type u) : NUpleSimplicialSpace.{u} n :=
  NUpleSimplicialSpace.const n (discrete.obj S)

/-- The simplex of a vertex of a space of simplices is each of their vertices. -/
theorem toSimplex_eq (v : Fin (N + 1) → (constSpace (n + 1) S).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : ((simplexSpace (constSpace (n + 1) S) v).obj K) _⦋0⦌)
    (i : Fin (N + 1)) : toSimplex v K p = v i := by
  have hZ := hasConstantPaths_tuplePow (X := (constSpace (n + 1) S).curry _⦋0⦌)
    (fun _ => hasConstantPaths_discrete S) N K
  have h := congrArg (fun φ => (φ ≫ (tuplePr ((constSpace (n + 1) S).curry _⦋0⦌) i).app K).app
    (op ⦋0⦌) p) (hZ.hoPullback_condition ((vertexTuple (constSpace (n + 1) S) N).app K)
      ((objTuple (constSpace (n + 1) S) v).app K))
  have e₁ := congrArg (fun φ => (φ.app K).app (op ⦋0⦌) (toSimplex v K p)) (tupleLift_pr
    (fun i => (constSpace (n + 1) S).curry.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op) i)
  have e₂ := congrArg (fun φ => (φ.app K).app (op ⦋0⦌) ((hoPullback.snd
    ((vertexTuple (constSpace (n + 1) S) N).app K) ((objTuple (constSpace (n + 1) S) v).app K)).app
      (op ⦋0⦌) p)) (tupleLift_pr (fun i => (constSpace (n + 1) S).objPoint (v i)) i)
  exact e₁.symm.trans (h.trans e₂)

/-- Simplices lie only over constant tuples. -/
theorem eq_of_simplex {v : Fin (N + 1) → (constSpace (n + 1) S).Obj}
    {K : (Fin n → SimplexCategory)ᵒᵖ} (p : ((simplexSpace (constSpace (n + 1) S) v).obj K) _⦋0⦌)
    (i j : Fin (N + 1)) : v i = v j :=
  (toSimplex_eq v K p i).symm.trans (toSimplex_eq v K p j)

/-- There is at most one simplex over a tuple. -/
theorem subsingleton_simplexSpace_const (v : Fin (N + 1) → (constSpace (n + 1) S).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Subsingleton (((simplexSpace (constSpace (n + 1) S) v).obj K) _⦋0⦌) :=
  ⟨fun p q => toSimplex_injective (fun _ => hasConstantPaths_discrete S) v K
    ((toSimplex_eq v K p 0).trans (toSimplex_eq v K q 0).symm)⟩

end Constant

section Thin

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {hY : IsNFoldSegal Y}
  (h : ∀ K, HasConstantPaths (Y.obj K)) (h' : ∀ K, Subsingleton ((Y.obj K) _⦋0⦌))

include h'

theorem subsingleton_homotopyBicategory : Subsingleton (HomotopyBicategory Y hY) :=
  ⟨fun a b => congrArg HomotopyBicategory.mk ((h' _).elim a.obj b.obj)⟩

include h

theorem subsingleton_hom (a b : HomotopyBicategory Y hY) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => congrArg FirstHoCat.mk ((subsingleton_simplexSpace h h' _ _).elim f.obj g.obj)⟩

theorem subsingleton_hom₂ {a b : HomotopyBicategory Y hY} (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  ⟨fun u v => by
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
    exact congrArg SSet.π₀.mk ((subsingleton_simplexSpace (hasConstantPaths_simplexSpace h _)
      (subsingleton_simplexSpace h h' _) ![f.obj, g.obj] _).elim u v)⟩

end Thin

end StatementNotions

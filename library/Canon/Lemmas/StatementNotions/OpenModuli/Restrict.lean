/-
Parts of oriented simplicial sets.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.GluingSystem
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Parts of oriented simplicial sets

Simplices that are closed under faces, degeneracies and reversal are an oriented simplicial set.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.restrict`: such a part.
* `StatementNotions.OpenModuli.GluingSystem.part`: the classes of the families with a property.
-/

open CategoryTheory Simplicial ChainFactorization Opposite

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

namespace OrientedSimplicialSet

variable {X Y : OrientedSimplicialSet.{u}}

/-- The simplices in a part that is closed under reversal. -/
abbrev restrict (X : OrientedSimplicialSet.{u}) (A : X.simplices.Subcomplex)
    (hA : ∀ ⦃n : ℕ⦄, ∀ σ ∈ A.obj (op ⦋n⦌), X.reverse σ ∈ A.obj (op ⦋n⦌)) :
    OrientedSimplicialSet.{u} where
  simplices := A
  reverse σ := ⟨X.reverse σ.1, hA σ.1 σ.2⟩
  degree σ := X.degree σ.1
  reverse_reverse σ := Subtype.ext (X.reverse_reverse σ.1)
  map_reverse θ σ := Subtype.ext (X.map_reverse θ σ.1)
  degree_reverse σ := X.degree_reverse σ.1
  degree_map θ σ := X.degree_map θ σ.1

variable {A : X.simplices.Subcomplex}
  {hA : ∀ ⦃n : ℕ⦄, ∀ σ ∈ A.obj (op ⦋n⦌), X.reverse σ ∈ A.obj (op ⦋n⦌)}

/-- The inclusion of a part. -/
def inclusion : (X.restrict A hA).Hom X where
  toFun _ σ := σ.1
  map_toFun _ _ := rfl
  reverse_toFun _ _ := rfl
  degree_toFun _ _ := rfl

/-- Composites of maps. -/
def Hom.comp {Z : OrientedSimplicialSet.{u}} (ψ : Y.Hom Z) (φ : X.Hom Y) : X.Hom Z where
  toFun n σ := ψ.toFun n (φ.toFun n σ)
  map_toFun θ σ := (ψ.map_toFun θ _).trans (congrArg _ (φ.map_toFun θ σ))
  reverse_toFun n σ := (ψ.reverse_toFun n _).trans (congrArg _ (φ.reverse_toFun n σ))
  degree_toFun n σ := (ψ.degree_toFun n _).trans (φ.degree_toFun n σ)

end OrientedSimplicialSet

namespace GluingSystem

variable {L : Type u} (S : GluingSystem.{u, v} SimplexCategory L) {α β : OpenBoundary L}
  {P : ∀ n : ℕ, S.Family α β ⦋n⦌ → Prop}

/-- The classes of the families with a property that is kept by pullbacks. -/
def part (hP : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : S.Family α β ⦋n⦌), P n x → P m (S.pull θ x)) :
    (S.hom α β).simplices.Subcomplex where
  obj d := {σ | ∃ x : S.Family α β ⦋d.unop.len⦌, P _ x ∧ S.cls x = σ}
  map θ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨S.pull θ.unop x, hP _ x hx, (S.map_cls θ.unop x).symm⟩

end GluingSystem

end StatementNotions.OpenModuli

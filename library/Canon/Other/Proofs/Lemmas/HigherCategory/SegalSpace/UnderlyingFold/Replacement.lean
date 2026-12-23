import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerParts
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Inner
import Mathlib.CategoryTheory.Products.Unitor

/-!
# Underlying fold Segal spaces after replacement

An injectively fibrant `n`-uple Segal space has an underlying `n`-fold Segal space. A
`(k + n)`-uple simplicial space with `n`-uple Segal spaces as inner parts has an inner one after an
injectively fibrant replacement, keeping the Segal condition and contractible levels in the first
`k` directions.

## Main results

* `Canon.MultiSimplicialSpace.exists_underlying`
* `Canon.MultiSimplicialSpace.exists_replacement_inner_underlying`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- An injectively fibrant `n`-uple Segal space has an underlying `n`-fold Segal space. -/
theorem exists_underlying (X : MultiSimplicialSpace.{u} n) (hX : IsInjectivelyFibrant X)
    (h : X.IsNUpleSegalSpace) :
    ∃ (U : MultiSimplicialSpace.{u} n) (ι : U ⟶ X), IsUnderlyingNFold ι := by
  let E := prod.leftUnitorEquivalence.{0} (MultiSimplex n)ᵒᵖ
  obtain ⟨U, η, -, hη, -, -⟩ := vertexProducts.exists_underlying (X := E.functor ⋙ X)
    (hX.comp_equivalence E) fun _ ↦ h
  exact ⟨Prod.sectR ⟨⟨⟩⟩ _ ⋙ U, Functor.whiskerLeft (Prod.sectR ⟨⟨⟩⟩ _) η, hη ⟨⟨⟩⟩⟩

/-- The levels of a `(k + n)`-uple simplicial space are Kan complexes when those of its inner
parts are. -/
theorem kanComplex_of_innerPart {k : ℕ} (Y : MultiSimplicialSpace.{u} (k + n))
    (h : ∀ (a : MultiSimplex k) (b : (MultiSimplex n)ᵒᵖ), SSet.KanComplex ((Y.innerPart a).obj b))
    (j : (MultiSimplex (k + n))ᵒᵖ) : SSet.KanComplex (Y.obj j) := by
  have e : j = op ((MultiSimplex.innerIncl fun i ↦ j.unop (Fin.castAdd n i)).obj
      fun i ↦ j.unop (Fin.natAdd k i)) :=
    congrArg op (funext fun i ↦ by
      induction i using Fin.addCases <;>
        simp [MultiSimplex.innerIncl_obj_castAdd, MultiSimplex.innerIncl_obj_natAdd])
  rw [e]
  exact h _ (op _)

/-- A `(k + n)`-uple simplicial space with Segal conditions has, after an injectively fibrant
replacement, an inner underlying fold space keeping the conditions in the first `k` directions. -/
theorem exists_replacement_inner_underlying {k : ℕ} (Y : MultiSimplicialSpace.{u} (k + n))
    (h : ∀ a, (Y.innerPart a).IsNUpleSegalSpace)
    (hs : ∀ (i : Fin k) (m : MultiSimplex (k + n)),
      (Y.direction (Fin.castAdd n i) m).IsSegalSpace)
    (hc : ∀ (i : Fin k) (m : MultiSimplex (k + n)), m (Fin.castAdd n i) = ⦋0⦌ →
      IsWeakEquivalence (terminal.from (Y.obj (op m)))) :
    ∃ (X U : MultiSimplicialSpace.{u} (k + n)) (j : Y ⟶ X) (ι : U ⟶ X),
      IsLevelwiseWeakEquivalence j ∧ IsInnerUnderlyingNFold ι ∧
      (∀ (i : Fin k) (m : MultiSimplex (k + n)),
        (U.direction (Fin.castAdd n i) m).IsSegalSpace) ∧
      ∀ (i : Fin k) (m : MultiSimplex (k + n)), m (Fin.castAdd n i) = ⦋0⦌ →
        IsWeakEquivalence (terminal.from (U.obj (op m))) := by
  obtain ⟨X, j, -, hX, hj⟩ := InjectiveReplacement.exists_replacement
    (kanComplex_of_innerPart Y fun a ↦ (h a).isKan)
  obtain ⟨U, ι, hι, -, hUs, hUc⟩ := exists_inner_underlying X hX
    (fun a ↦ (h a).of_levelwise (F := Functor.whiskerLeft (MultiSimplex.innerIncl a).op j)
      (fun _ ↦ hj _) fun _ ↦ hX.kanComplex_obj _)
    (fun i m ↦ (hs i m).of_levelwise (isLevelwiseWeakEquivalence_direction hj _ m)
      fun _ ↦ hX.kanComplex_obj _)
    fun i m hm ↦ by
      refine (IsWeakEquivalence.comp_iff_right (hj (op m))).1 ?_
      rw [terminal.comp_from]
      exact hc i m hm
  exact ⟨X, U, j, ι, hj, hι, hUs, hUc⟩

end Canon.MultiSimplicialSpace

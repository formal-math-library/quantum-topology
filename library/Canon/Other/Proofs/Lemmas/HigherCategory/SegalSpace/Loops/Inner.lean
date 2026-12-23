import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Peel
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget

/-!
# Loops over a contractible boundary

In an injectively fibrant space which is contractible wherever one of the first indices vanishes
the loops at any object are weakly equivalent to the cells.

## Main results

* `Canon.MultiSimplicialSpace.isWeakEquivalence_loopsSubcomplex_ι`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

/-- In an injectively fibrant space contractible at the indices with a zero among the first ones,
the inclusion of the loops in the cells is a weak equivalence. -/
theorem isWeakEquivalence_loopsSubcomplex_ι : ∀ {k : ℕ} {X : MultiSimplicialSpace.{u} (k + 1)}
    (_ : IsInjectivelyFibrant X)
    (_ : ∀ (v : MultiSimplex (k + 1)) (i : Fin k), v (Fin.castAdd 1 i) = ⦋0⦌ →
      IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (X.obj (op v))))
    (c : X.Object) (j : MultiSimplex 1),
    IsWeakEquivalence (loopsSubcomplex (k := k) (n := 1) X c j).ι := by
  intro k
  induction k with
  | zero =>
    intro X _ _ c j
    exact @IsWeakEquivalence.of_isIso _ _ _ ((loopsZeroIso X c).app (op j)).isIso_hom
  | succ k ih =>
    intro X hX h c j
    let q := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
    have hK : ∀ p, SSet.KanComplex (X.obj p) := IsInjectivelyFibrant.kanComplex_obj hX
    have hom_inner : ∀ p, IsWeakEquivalence
        (SSet.stdSimplex.isTerminalObj₀.from ((X.slice.obj (op ⦋0⦌)).obj p)) :=
      fun p ↦ h _ 0 rfl
    have hι : ∀ p, IsWeakEquivalence ((homι c c).app p) := fun p ↦
      have := fibration_source_target hX p.unop
      isWeakEquivalence_homι_of_contractible_ends hK c c p (hom_inner p)
    have hzero : ∀ (v : MultiSimplex (k + 1)) (i : Fin k), v (Fin.castAdd 1 i) = ⦋0⦌ →
        IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((Hom c c).obj (op v))) :=
      fun v i hi ↦ by
        rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
          ((homι c c).app (op v) ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
        exact (hι (op v)).comp (h ((MultiSimplex.cons (k + 1)).obj (⦋1⦌, v)) i.succ hi)
    have hrec := ih (isInjectivelyFibrant_hom c c hX) hzero (identity c) j
    have := isIso_loopsOfHom X c
    have e : (loopsOfHom X c).app (op j) ≫ (loopsSubcomplex (k := k + 1) (n := 1) X c j).ι =
        (loopsSubcomplex (k := k) (n := 1) (Hom c c) (identity c) j).ι ≫
          (homι c c).app (op q) ≫ X.map ((innerInclSuccIso k).hom.app j).op := rfl
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso ((loopsOfHom X c).app (op j)))).1 ?_
    rw [e]
    exact hrec.comp ((hι _).comp (@IsWeakEquivalence.of_isIso _ _ _
      (X.mapIso ((innerInclSuccIso k).app j).op).isIso_hom))

end Canon.MultiSimplicialSpace

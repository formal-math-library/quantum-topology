import Canon.Lemmas.InfinityCat.Proofs.InitialRestriction
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.PointedMorita.Proofs.CopiesSegal
import Canon.Lemmas.PointedMorita.Proofs.GridComparison
import Canon.Lemmas.PointedMorita.Proofs.StratifiedDiscs

/-!
# Families of open subsets of one copy of `ℝⁿ`

The open subsets of one copy of `ℝⁿ` are those of `ℝⁿ`.  The boxes of a grid in one copy are the
copies of these boxes along the identity of `⟨1⟩`, which is initial under `⟨1⟩`.

## Main results

* `FactorizationHomology.Stratification.atObject_comp_gridsToOpens`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace InfinityCat HigherCat

noncomputable section

namespace FactorizationHomology

/-- Families of open subsets are equal if their members are, up to an equality of numbers. -/
theorem OpenFam.mk_eq {A : Type u} [TopologicalSpace A] {c c' : ℕ} (h : c = c')
    {f : Fin c → Opens A} {g : Fin c' → Opens A} (hfg : ∀ i, f i = g (Fin.cast h i)) :
    OpenFam.mk c f = OpenFam.mk c' g := by
  subst h
  exact congrArg _ (funext hfg)

namespace Stratification

variable {n m : ℕ}

/-- The functor that sends a family of open subsets of `ℝⁿ` to the same family in one copy. -/
abbrev oneCopy (n : ℕ) : OpenFam (ULift.{u} (Fin n → ℝ)) ⥤ OpenFam (Copies.{u} n (1 : ℕ)) :=
  OpenFam.mapOpens (copies Set.univ) (isPreimageMap_copies Set.univ).disjoint

/-- At the identity of `⟨1⟩`, the copies of a family of open subsets are this family. -/
theorem prod'_comp_sheets : Functor.prod' ((Functor.const (OpenFam (ULift.{u} (Fin n → ℝ)))).obj
    (Under.mk (𝟙 (FinPtd.of.{u} 1)))) (𝟭 _) ⋙ sheets _ 1 = oneCopy n := by
  have e (U : OpenFam (ULift.{u} (Fin n → ℝ))) :
      (Functor.prod' ((Functor.const (OpenFam (ULift.{u} (Fin n → ℝ)))).obj
        (Under.mk (𝟙 (FinPtd.of.{u} 1)))) (𝟭 _) ⋙ sheets _ 1).obj U = (oneCopy n).obj U := by
    refine OpenFam.mk_eq (one_mul U.card) fun i => ?_
    have hi : (finProdFinEquiv.symm i).2 = Fin.cast (one_mul U.card) i :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq i.2 (one_mul U.card)))
    rw [← hi]
    exact Opens.ext (Set.ext fun p => and_congr_left fun _ => iff_of_true
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _)) trivial)
  refine CategoryTheory.Functor.hext e fun U V f => OpenFam.hom_heq (e U) (e V) ?_
  have h (W : OpenFam (ULift.{u} (Fin n → ℝ))) :
      FinPtd.smash.obj (FinPtd.of.{u} 1, FinPtd.of W.card) = FinPtd.of W.card :=
    ULift.ext _ _ (one_mul W.card)
  exact (conj_eqToHom_iff_heq _ _ (h U) (h V)).1
    (FinPtd.smash_map_one (a := FinPtd.of.{u} U.card) (b := FinPtd.of V.card) f.1)

/-- **The copies of the boxes of grids at the identity of `⟨1⟩`** are these boxes in one copy. -/
theorem atObject_comp_gridsToOpens (X : Stratification n m) :
    atObject (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))) ((gridNerve n m).obj (op X)) ≫
      (gridsToOpens n m).app (op (((1 : ℕ) : SegalGamma), X)) =
        nerveMap (gridsFam X) ≫ nerveMap (oneCopy.{u} n) :=
  (lift_const_nerveProd_comp (B := Grids.{u} X) _ (copiesFam.{u} (1 : ℕ) X)).trans
    (congrArg (fun F => nerveMap (gridsFam X ⋙ F)) prod'_comp_sheets)

end Stratification

end FactorizationHomology

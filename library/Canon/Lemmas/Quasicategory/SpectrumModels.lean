import Canon.Lemmas.FoundationalLemmas.Spectrification.GridStages
import Canon.Lemmas.Quasicategory.CartesianSquare

/-!
# The two descriptions of spectrum objects on the grid agree

A spectrum object of a quasicategory is a diagram on `ℤ × ℤ` that is terminal off the diagonal and
has pullback squares on it.  The squares can be given as cubes of dimension two or as two triangles.

## Main results

* `SSet.spectrumObjects_eq_stabilization`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

open FoundationalLemmas.Spectrification

/-- The square at `(i, i)` of the grid through the cube of dimension two. -/
theorem squareCube_comp_diagSquare (i : ℤ) :
    squareCube.{u} ≫ nerveMap (diagSquare i).monotone.functor = squareMap i := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun s ↦ gridChain_ext fun l ↦ ?_)
  refine Eq.trans ?_ (stageSquare_obj i s l).symm
  have h : ∀ a b : Fin 2, (i + if (0 : Fin 2) ∈ cornerSet a b then 1 else 0,
      i + if (1 : Fin 2) ∈ cornerSet a b then 1 else 0) = (i + ((a : Fin 2) : ℤ), i + (b : ℤ)) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [cornerSet]
  exact h _ _

/-- **The spectrum objects with cartesian cubes on the diagonal are those with pullback squares made
of two triangles.** -/
theorem spectrumObjects_eq_stabilization (C : SSet.{u}) [Quasicategory C] :
    spectrumObjects C = stabilization C := by
  have h : ∀ Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C,
      (∀ i : ℤ, IsCartesianCube (nerveMap (diagSquare i).monotone.functor ≫ Z)) ↔
        ∀ i : ℤ, IsPullbackSquareOf C
          (Z.app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
          (Z.app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) := fun Z ↦ by
    have e : ∀ i : ℤ, IsCartesianCube (nerveMap (diagSquare i).monotone.functor ≫ Z) ↔
        IsPullbackSquare ((unitSquareTriangle 0 1).map (squareMap i ≫ Z))
          ((unitSquareTriangle 1 0).map (squareMap i ≫ Z)) := fun i ↦ by
      rw [isCartesianCube_iff_isPullbackSquare, ← Category.assoc, squareCube_comp_diagSquare]
    refine ⟨fun h i ↦ (hasPullbackSquaresBelow_iff (i + 1) Z).1 (fun k _ ↦ (e k).1 (h k)) i
      (lt_add_one i), fun h i ↦ (e i).2 ((hasPullbackSquaresBelow_iff (i + 1) Z).2
        (fun k _ ↦ h k) i (lt_add_one i))⟩
  exact congrArg (fullSubcomplex _) (funext fun E ↦ propext (and_congr_right' (h _)))

end SSet

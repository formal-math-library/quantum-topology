import Canon.Lemmas.CobordismProgram.MonotoneSquareHo
import Canon.Lemmas.StandardForms.AnySize.SmallPairs
import Canon.Lemmas.StandardForms.AnySize.SmallValues

/-!
# Two small examples of Calabi–Yau objects

In the 2-category of the unit and `Z`, with its 2-morphisms going upwards, the theory that records
where the bordisms are empty has the value `Z` at the points and gives a Calabi–Yau object.  In the
contractible 2-category with two objects all pairs are counits on the discs.

## Main results

* `StandardForms.AnySize.emptinessPair_mem_calabiYauSpace`
* `StandardForms.AnySize.isCounitOnDiscs_twoPoint`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord Bundle
open CobordismProgram (isCounitLift_emptinessLift twoPointGamma isCounitLift_twoPoint)
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherCat.monotoneSquareHo

noncomputable section

namespace StandardForms.AnySize

/-- In the 2-category of the unit and `Z` all objects are dualizable. -/
theorem isDualizable_monotoneSquare {up : Bool}
    (h : IsSymmetricMonoidal (monotoneSquareGamma up ⋙ truncation 1 1))
    (x : ((monotoneSquareGamma up ⋙ truncation 1 1).obj (1 : ℕ)).Obj) :
    CobordismLow.IsDualizable h x := by
  let _ := (hoSymmMonoidal h).1
  let _ := (hoSymmMonoidal h).2
  have hc := hoSymmMonoidal_nonempty_comparisons h
  by_cases hx : truth x = false
  · exact (nonempty_exactPairing hc (p := hoCat.mk x) hx).map fun P =>
      { rightDual := _, exact := P }
  · obtain rfl : x = (𝟙_ (hoCat (truncTarget up))).as :=
      truth_injective ((Bool.eq_true_of_not_eq_false hx).trans (truth_unit hc).symm)
    have h₁ : Nonempty (HasRightDual (𝟙_ (hoCat (truncTarget up)))) := ⟨hasRightDualUnit⟩
    exact h₁

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- In the contractible 2-category with two objects all pairs are counits on the discs. -/
theorem isCounitOnDiscs_twoPoint (hC : IsSymmetricMonoidalComplete twoPointGamma)
    (x : (fillingPairs E twoPointGamma) _⦋0⦌) : IsCounitOnDiscs hC x.1.1 x.1.2 :=
  (isCounitOnDiscs_pairsSmall_iff _).2 (isCounitLift_twoPoint E hC _)

/-- The theory that records where the bordisms are empty gives a Calabi–Yau object. -/
theorem emptinessPair_mem_calabiYauSpace
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E) :
    (emptinessPair E).1 ∈ (calabiYauSpace hE
      (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌) :=
  (mem_calabiYauSpace_pairsSmall_iff hE _).2 ⟨fun _ _ => isDualizable_monotoneSquare _ _,
    (pairsSmall_emptinessPair E).symm ▸ isCounitLift_emptinessLift E⟩

end StandardForms.AnySize

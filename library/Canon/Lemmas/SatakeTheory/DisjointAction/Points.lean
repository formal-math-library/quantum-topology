import Canon.Lemmas.InfinityCat.UpwardClosed
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Restricted points form a left fibration

Points over one base and another, seen over a third base and restricted by a condition that is kept
along edges, form a left fibration over the third base and the second.

## Main results

* `SatakeTheory.DisjointAction.leftFibrations_pullback_lift`: pulling back along a map of the first
  base.
* `SatakeTheory.DisjointAction.leftFibrations_restrict`: restricting by a condition as well.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace SatakeTheory.DisjointAction

variable {S T W B : SSet.{u}} (a : S ⟶ T) {ω : W ⟶ T} {β : W ⟶ B}

/-- A left fibration over a product, pulled back along a map of the first factor, is a left
fibration over the new product. -/
theorem leftFibrations_pullback_lift (hW : leftFibrations (lift ω β)) :
    leftFibrations (lift (pullback.fst a ω) (pullback.snd a ω ≫ β)) := by
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (f := a ▷ B)
    (g := lift ω β) (f' := pullback.snd a ω) ?_ hW
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift (s.snd ≫ fst _ _) s.fst ?_)
    (fun s => pullback.lift_snd _ _ _) (fun s => ?_) (fun s m hm₁ hm₂ => ?_)⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerRight_fst, lift_fst, lift_fst_assoc, pullback.condition]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
  · simpa using (congrArg (· ≫ fst _ _) s.condition).symm
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (pullback.lift_fst _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
      simpa using congrArg (· ≫ snd _ _) s.condition
  · refine pullback.hom_ext ?_ (by rw [hm₁, pullback.lift_snd])
    rw [pullback.lift_fst, ← hm₂, Category.assoc, lift_fst]

/-- **Restricted points form a left fibration**: a left fibration over a product, pulled back along
a map of the first factor and restricted by a condition that is kept along edges. -/
theorem leftFibrations_restrict (hW : leftFibrations (lift ω β)) (P : Set ((pullback a ω) _⦋0⦌))
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) :
    leftFibrations (lift ((fullSubcomplex _ P).ι ≫ pullback.fst a ω)
      ((fullSubcomplex _ P).ι ≫ pullback.snd a ω ≫ β)) := by
  rw [← comp_lift]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι P hP) (leftFibrations_pullback_lift a hW)

end SatakeTheory.DisjointAction

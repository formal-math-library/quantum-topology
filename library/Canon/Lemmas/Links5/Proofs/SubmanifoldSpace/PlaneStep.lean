import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.PlaneLoops

/-!
# The steps of the two sequences of loops of planes

The loops of the Thom space of the planes of `ℝ^(1+q)` that are values of `θ` map to the loops of
planes with an isomorphism to a value of `θ`: a point of the Thom space is the plane moved by the
vector normal to it. The two suspensions agree under these maps up to homotopy.

## Main definitions

* `Links5.SubmanifoldSpace.thomToPlanes`: the map of loops.

## Main results

* `Links5.SubmanifoldSpace.mk_loopStageSucc_thomToPlanes`: the suspensions agree up to homotopy.
-/

open CategoryTheory CobordismProgram CobordismProgram.Submanifolds HigherCat

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The loops of the Thom space of planes as loops of planes. -/
def thomToPlanes (q : ℕ) : (Published5.planeSeq θ).obj q ⟶ Stages.planeLoops θ q :=
  Stages.stageLoops θ q ≫ thomLoopsHom _ (isPlaneMap_planeMap θ _) q

/-- **The two steps of loops of planes** agree up to homotopy. -/
theorem mk_loopStageSucc_thomToPlanes (q : ℕ) :
    HomotopyClass.mk (TopCat.toSSet.map (loopStageSucc (spectrumShift (madsenTillmann θ) 1) q) ≫
        thomToPlanes θ (q + 1)) =
      HomotopyClass.mk (thomToPlanes θ q ≫ Stages.planeStep θ q) := by
  have h := congrArg (HomotopyClass.precomp (Stages.stageLoops θ q) _)
    (mk_thomSuspend_thomLoopsHom θ q)
  refine Eq.trans (congrArg HomotopyClass.mk ?_) h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Stages.stageLoops_succ θ q)).trans (Category.assoc _ _ _))

end Links5.SubmanifoldSpace

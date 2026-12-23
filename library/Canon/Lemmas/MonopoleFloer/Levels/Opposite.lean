/-
The path of data for the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.MonopoleFloer.Opposite.Tame

/-!
# The opposite path of data

The “from” complexes of an oriented three-manifold are the “to” complexes of the same manifold with
the opposite orientation.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.opposite`: the path of data for the opposite orientation.
-/

open scoped ContDiff Manifold
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The path of data for the opposite orientation. The frames and the fields are turned into their
opposites, and so are the one-forms, whose components stay the same. -/
def opposite (P : DataPath Y) : DataPath Y where
  frame t i y := -P.frame t i y
  isLocalFrameOn t := PropertyP.isLocalFrameOn_neg_fun (P.isLocalFrameOn t)
  contMDiff_frame i j := by
    refine (P.contMDiff_frame i j).congr fun p => ?_
    have h0 := PropertyP.isLocalFrameOn_neg_fun (P.isLocalFrameOn 0)
    have h : h0.coeff j p.2 ∘ₗ (-LinearMap.id) = (P.isLocalFrameOn 0).coeff j p.2 :=
      ((P.isLocalFrameOn 0).toBasisAt (mem_univ p.2)).ext fun k => by
        rw [IsLocalFrameOn.toBasisAt_coe]
        refine Eq.trans ?_ (P.coeff_frame 0 p.2 j k).symm
        have h1 := congrArg (fun v => (h0.toBasisAt (mem_univ p.2)).repr v j)
          (h0.toBasisAt_coe (mem_univ p.2) k)
        exact (h0.coeff_apply_of_mem (mem_univ p.2) (fun y => -P.frame 0 k y) j).trans
          (h1.symm.trans (by rw [Module.Basis.repr_self, Finsupp.single_apply]))
    exact LinearMap.congr_fun h _
  direction := P.direction
  contMDiff_direction := P.contMDiff_direction
  direction_ne_zero := P.direction_ne_zero
  form := P.form
  contMDiff_form := P.contMDiff_form
  isTame t := by
    borelize Y
    have h : AreOpposite (P.frame t) (fun i y => -P.frame t i y)
        (fun y => ∑ k, P.direction y k • P.frame t k y)
        (fun y => ∑ k, P.direction y k • -P.frame t k y) (fun _ => (P.form t, 0))
        fun _ => (P.form t, 0) :=
      ⟨rfl, funext fun y => by simp, fun x => Prod.ext (neg_neg _).symm neg_zero.symm⟩
    exact h.isTame (P.isLocalFrameOn t) (PropertyP.isLocalFrameOn_neg_fun (P.isLocalFrameOn t))
      (P.isTame t)

end FurtherProofs.MonopoleKnot.DataPath

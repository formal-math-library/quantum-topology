/-
The faces in the interior, from the properties of the collapsing graphs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.TwoVertexTotal

/-!
# All faces in the interior cancel

If the faces where more than two vertices collapse vanish and those of two vertices cancel, then the
sum over all graphs and all collapses in the interior is zero.

## Main results

* `BVBFV.HiddenFacesVanishBeyondTwo.interiorFaceSum_eq_zero`
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

/-- **The faces in the interior cancel** over all graphs if those where more than two vertices
collapse vanish and those of two vertices cancel. -/
theorem HiddenFacesVanishBeyondTwo.interiorFaceSum_eq_zero (h : HiddenFacesVanishBeyondTwo V G)
    (h₂ : TwoVertexFacesVanish V G) (hG : IsStokesGaugeData P G) (hcme : V.SatisfiesCME) (K : ℕ)
    (l : List (G.variables ι).Point) : interiorFaceSum V K l = 0 := by
  refine BVBFV.interiorFaceSum_eq_zero hG hcme (fun j => ?_) K l
  cases j with
  | zero => exact (QuantisationTheory.BVBFV.twoVertexFacesVanish_iff hG.smooth_eta hcme).1 h₂
  | succ j => exact fun w x hx q v =>
      QuantisationTheory.BVBFV.hiddenFaceTotal_succ_eq_zero_of_graphs j w x v (h j w x hx q v)

end BVBFV

end

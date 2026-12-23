/-
The index formula of the spin-c Dirac operators of a four-manifold.
-/
import Canon.Lemmas.Manifold.SpincFour.ChernDensity
import Canon.Lemmas.Manifold.SpincFour.Existence.Quaternion
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.CliffordGauge
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedIndex
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.SpinorGauges
import Canon.Lemmas.Riemannian.Weitzenbock.DensityContinuous

/-!
# The index formula in dimension four

The indices of the Dirac operators of the spinors and of the spinors twisted by their dual are
integrals of their densities over the same gauged charts, so eight times the first plus the
second is the square of the first Chern class of the determinant line.

## Main results

* `DeterminantConnection.eight_mul_index_add`: the formula.
-/

open Bundle Matrix Module Set MeasureTheory CliffordFour Riemannian.Weitzenbock
open scoped Manifold ContDiff Matrix Kronecker

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

open Manifold.SpincFour Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

variable [T2Space M] [CompactSpace M] (A : DeterminantConnection S)

/-- **Eight times the index of the Dirac operator plus that of the twisted one is the square of
the first Chern class of the determinant line.** -/
theorem DeterminantConnection.eight_mul_index_add {q : ℝ}
    (hq : A.lineConnection.IsChernSquare o q) :
    8 * ((diracPlusHalf A.isGrading_spinorBundle).index : ℝ)
      + (diracPlusHalf A.isGrading_twistedSpinorBundle).index = q := by
  borelize M
  have hc : IsSpinFrame flatFrame := isCliffordFrameFour_flatFrame.isSpinFrame
  obtain ⟨Gc, hGc⟩ := exists_gaugedCharts_spinorBundle A isCliffordFrameFour_flatFrame
  obtain ⟨t, ρ, hw⟩ := Gc.exists_isChartWeights
  have hcomm : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ε G : Matrix κ κ ℂ},
      εᴴ = ε → Commute ε Gᴴ → Commute ε G := fun {κ _ _ ε G} hε h => by
    have h' := congrArg conjTranspose h.eq
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hε] at h'
    exact h'.symm
  have h₁ := Gc.index_eq_sum_weightIntegral A.isGrading_spinorBundle hc.isCliffordFamily
    (fun a => (star_eq_conjTranspose _).symm.trans (star_spinGamma flatFrame a))
    (by rw [hc.volume_eq, neg_neg])
    (fun x z hz => hcomm A.isGrading_spinorBundle.conjTranspose_eq (hGc x z hz)) hw
  have h₂ : ((diracPlusHalf A.isGrading_twistedSpinorBundle).index : ℝ) =
      ∑ x ∈ t, (Gc.chart x).weightIntegral (ρ x) (frameDensity (twistGrading Spinor)
        (twistOp Spinor flatFrame) ((Gc.twist A.spinorBundle.dual).frame x)) :=
    (Gc.twist A.spinorBundle.dual).index_eq_sum_weightIntegral
    A.isGrading_twistedSpinorBundle hc.isCliffordFamily_twist
    (fun a => (star_eq_conjTranspose _).symm.trans (star_twistGamma flatFrame a))
    (by
      have e : CliffordFour.volume (twistGamma Spinor flatFrame) =
          CliffordFour.volume (spinGamma flatFrame) ⊗ₖ (1 : Matrix Spinor Spinor ℂ) := by
        simp [CliffordFour.volume, twistGamma, ← mul_kronecker_mul]
      show grading ⊗ₖ (1 : Matrix Spinor Spinor ℂ) = -CliffordFour.volume (twistGamma Spinor flatFrame)
      rw [e, hc.volume_eq, ← neg_one_smul ℂ grading, smul_kronecker, neg_one_smul, neg_neg])
    (fun x z hz => hcomm A.isGrading_twistedSpinorBundle.conjTranspose_eq
      (Gc.commute_twist _ (hGc x z hz))) hw
  rw [h₁, h₂, ((A.isChernSquare_iff_chernDensity q).1 hq), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← hw.sum_weightIntegral A.continuous_chernDensity
      (δ := fun x z => A.chernDensity ((Gc.chart x).point z)) fun _ _ _ _ => rfl]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Gc.chart x).weightIntegral_smul_add (hw.continuous x hx) (hw.tsupport_subset x hx) 8
    ((Gc.isDiracFrame_frame x).continuousOn_frameDensity _ _)
    (((Gc.twist A.spinorBundle.dual).isDiracFrame_frame x).continuousOn_frameDensity _ _)]
  obtain ⟨hK, hKC, -⟩ := (Gc.chart x).isCompact_image_tsupport (hw.tsupport_subset x hx)
  refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
  exact congrArg (fun r => ρ x ((Gc.chart x).point z) * (Gc.chart x).volumeElement z * r)
    (Gc.eight_mul_frameDensity_add hc (hKC hz) (hGc x z (hKC hz)))

end Manifold.SpincStructureFour

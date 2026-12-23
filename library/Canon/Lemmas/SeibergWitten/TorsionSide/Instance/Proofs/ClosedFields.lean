/-
Every Euler structure of a closed piece has a smooth field.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Winding
import Canon.Lemmas.SeibergWitten.HalfClassFibre.SmoothLift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedChamber
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel

/-!
# The fields of a closed piece

On a closed piece with a datum every Euler structure has a smooth field: approximate the
coordinates of a field in the frame of the datum.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_isEndField_mk_eq`: smooth fields.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module
open FloerAnalysis.SpinClass

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **Every Euler structure of a closed piece has a smooth field**: approximate the coordinates
of a field in the frame. -/
theorem exists_isEndField_mk_eq [CompactSpace P.carrier] (hP : P.numEnds = 0)
    (S : SmoothEulerStructure (𝓡 3) P.carrier) :
    ∃ (v : P.Field) (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      IsEndField d.isFrame d.endField v ∧ SmoothEulerStructure.mk v hv = S := by
  induction S using Quotient.inductionOn with | _ v₀ => ?_
  obtain ⟨v₀, hv₀⟩ := v₀
  have hn := continuous_frameCoord d.isFrame hv₀.1
  have hn0 : ∀ x, frameCoord d.isFrame x (v₀ x) ≠ 0 := fun x =>
    frameCoord_ne_zero d.isFrame (hv₀.2.1 x)
  obtain ⟨g, hg, hgn⟩ := exists_contMDiff_near (I := 𝓡 3) isClosed_univ hn.continuousOn
    (fun x _ => hn0 x) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      frameCoord d.isFrame x (v₀ x) + t • (g x - frameCoord d.isFrame x (v₀ x)) ≠ 0 := by
    intro t ht x h0
    have h1 : 0 < ‖frameCoord d.isFrame x (v₀ x)‖ := norm_pos_iff.2 (hn0 x)
    have h2 : ‖frameCoord d.isFrame x (v₀ x)‖ ≤ ‖g x - frameCoord d.isFrame x (v₀ x)‖ :=
      calc _ = ‖t • (g x - frameCoord d.isFrame x (v₀ x))‖ :=
            (congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h0)).trans (norm_neg _)
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg (g x - frameCoord d.isFrame x (v₀ x))) ht.2
    linarith [hgn x (mem_univ x)]
  let v : P.Field := fun x => frameVector d.frame x (g x)
  have hc : ∀ i x, d.isFrame.coeff i x (v x) = ![(g x).1, (g x).2.re, (g x).2.im] i := fun i x => by
    have h := frameCoord_frameVector d.isFrame x (g x)
    simp only [frameCoord, Prod.ext_iff, Complex.ext_iff] at h
    fin_cases i <;> simp [h, v]
  have hvs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier) := by
    refine contMDiffOn_univ.1 (d.isFrame.contMDiffOn_of_coeff fun i => ?_)
    refine (ContMDiff.contMDiffOn ?_)
    show ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => d.isFrame.coeff i x (v x)
    simp only [hc]
    fin_cases i
    · exact (ContinuousLinearMap.fst ℝ ℝ ℂ).contDiff.comp_contMDiff hg
    · exact (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.comp_contMDiff hg
    · exact (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.comp_contMDiff hg
  have hv0 : ∀ x, v x ≠ 0 := fun x => frameVector_ne_zero d.isFrame (by
    simpa using hne 1 (right_mem_Icc.2 zero_le_one) x)
  have hrel := isRelativeVectorField_of_contMDiff hvs hv0
  refine ⟨v, hrel, d.isEndField_of_numEnds_eq_zero hP hvs hv0, Eq.symm (Quotient.sound ?_)⟩
  refine homologous_of_homotopy_off_finite hv₀ hrel finite_empty
    (H := fun t x => frameVector d.frame x
      (frameCoord d.isFrame x (v₀ x) + t • (g x - frameCoord d.isFrame x (v₀ x))))
    (continuousOn_frameVector d.isFrame continuousOn_snd ?_) (fun t ht x _ =>
      frameVector_ne_zero d.isFrame (hne t ht x)) fun x _ => ⟨?_, ?_⟩
  · exact ((hn.comp continuous_snd).add (continuous_fst.smul
      ((hg.continuous.comp continuous_snd).sub (hn.comp continuous_snd)))).continuousOn
  · simp [frameVector_frameCoord]
  · simp [v]

end SeibergWitten.TorsionSide.TorusManifold.Data

end

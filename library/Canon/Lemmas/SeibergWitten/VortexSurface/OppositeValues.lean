/-
The values of variations which are read backwards, as paths of sections.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositePaths
import Canon.Lemmas.SeibergWitten.VortexSurface.PathValues

/-!
# The values of variations in the opposite frame

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_coeFn_oppositePath`: the value at a time is that
  of the variation at this time.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot Set UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The path of a variation** in the opposite frame has at each time the value that belongs to the
variation at this time. -/
theorem exists_coeFn_oppositePath {D : SliceDatum} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ ι : (D.Slice → SpinorPair) → Completion (SmoothSection D.pairs),
      (∀ V, IsTestField univ V → D.oppositePath g V =ᵐ[volume] fun t => ι (V t)) ∧
        ∀ (x : ℝ) (V : D.Slice → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
          ι (x • V) = x • ι V := by
  obtain ⟨ι, h1, h2⟩ := D.exists_coeFn_squarePath
  let n := direction D.isLocalFrameOn D.field
  refine ⟨fun V => ι fun y => gaugePair (n y) (g y) (flipPair (V y)), fun V hV => h1 _ ?_,
    fun x V hV => ?_⟩
  · have h3 : IsTestField univ fun t y => flipPair (V t y) :=
      ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV.1,
        hV.2.1.comp_left (map_zero flipPair), subset_univ _⟩
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Prod.snd : ℝ × D.Slice → D.Slice) :=
      contMDiff_snd
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × D.Slice =>
        gaugePair (n p.2) (g p.2) (flipPair (V p.1 p.2)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h3.1).prodMk_space
          (contDiff_spinorSMul.comp_contMDiff (((contMDiff_direction D.isLocalFrameOn D.field
            D.contMDiff_field D.field_ne_zero).comp h5).prodMk_space
              ((hg.1.comp h5).prodMk_space
                ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h3.1)))))
    exact ⟨h4, h3.2.1.mono fun p hp => Function.mem_support.2 fun h => Function.mem_support.1 hp
      ((congrArg (fun v => gaugePair (n p.2) (g p.2) v) h).trans
        (map_zero (gaugePair (n p.2) (g p.2)))), subset_univ _⟩
  · have h3 := flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV
    have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y =>
        gaugePair (n y) (g y) (flipPair (V y)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h3).prodMk_space
          (contDiff_spinorSMul.comp_contMDiff ((contMDiff_direction D.isLocalFrameOn D.field
            D.contMDiff_field D.field_ne_zero).prodMk_space (hg.1.prodMk_space
              ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h3)))))
    rw [← h2 x _ h4]
    exact congrArg ι (funext fun y => by simp)

end FurtherProofs.MonopoleKnot.SliceDatum

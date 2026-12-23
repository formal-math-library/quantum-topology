/-
Smooth one-forms split into co-closed ones and differentials.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# Co-closed one-forms

On a closed three-manifold with a frame a smooth one-form is a smooth co-closed one plus a
differential.

## Main result

* `SeibergWitten.exists_coclosed_add_gradient`: the splitting.
-/

open MeasureTheory Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The smooth splitting**: a smooth one-form is a smooth co-closed one plus a differential. -/
theorem exists_coclosed_add_gradient (he : IsLocalFrameOn I E ∞ e univ) {c : M → Fin 3 → ℝ}
    (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c) :
    ∃ (g : M → ℝ) (c' : M → Fin 3 → ℝ), ContMDiff I 𝓘(ℝ) ∞ g ∧
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c' ∧ (∀ x i, c x i = frameDeriv e i g x + c' x i) ∧
      ∀ x, ∑ i, (frameDeriv e i (fun y => c' y i) x + frameDivergence he i x * c' x i) = 0 := by
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ := FrameHodge.exists_signature_decomposition_smooth he
    (FrameHodge.contMDiff_imQCLM hc)
  have hb := FrameHodge.imCoords.contMDiff.comp hp
  set d : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => FrameHodge.imCoord i (p y)) k x
  have hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d := FrameHodge.contMDiff_frameCurl_pi he hb
  have hqi := FrameHodge.imCoords.contMDiff.comp hq
  refine ⟨fun x => FrameHodge.reCoord (p x), fun x => d x + FrameHodge.imCoords (q x),
    FrameHodge.reCoord.contMDiff.comp hp, hd.add hqi, fun x i => ?_, fun x => ?_⟩
  · have h := congrArg (FrameHodge.imCoord i) (hpq x)
    rw [map_add, FrameHodge.signature_eq_mk he (hp.mdifferentiableAt (by simp)),
      FrameHodge.imCoord_mk, FrameHodge.imQCLM_eq_mk, FrameHodge.imCoord_mk] at h
    rw [← h]
    simp [d, FrameHodge.imCoords_apply]
    ring
  · have h1 : ∑ i, (frameDeriv e i (fun y => d y i) x + frameDivergence he i x * d x i) = 0 :=
      neg_eq_zero.1 (FrameHodge.codifferential_frameCurl he hb x)
    have h2 : ∑ i, (frameDeriv e i (fun y => FrameHodge.imCoord i (q y)) x
        + frameDivergence he i x * FrameHodge.imCoord i (q x)) = 0 := by
      have h := congrArg FrameHodge.reCoord (hSq x)
      rw [FrameHodge.reCoord_signature he (hq.mdifferentiableAt (by simp)), map_zero] at h
      exact neg_eq_zero.1 h
    rw [← add_zero (0 : ℝ)]
    nth_rewrite 1 [← h1]
    rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadd : frameDeriv e i (fun y => d y i + FrameHodge.imCoord i (q y)) x =
        frameDeriv e i (fun y => d y i) x
          + frameDeriv e i (fun y => FrameHodge.imCoord i (q y)) x := by
      have h := mfderiv_add ((contMDiff_pi_space.1 hd i).mdifferentiableAt (x := x) (by simp))
        (((FrameHodge.imCoord i).contMDiff.comp hq).mdifferentiableAt (x := x) (by simp))
      exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h
    simp only [Pi.add_apply, FrameHodge.imCoords_apply, hadd]
    ring

end SeibergWitten

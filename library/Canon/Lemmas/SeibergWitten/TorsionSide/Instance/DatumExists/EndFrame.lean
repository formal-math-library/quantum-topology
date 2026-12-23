/-
Frames and fields of data on pieces with ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndField
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.TorusEnd
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndPush
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Cut

/-!
# The frame and the field on the ends

Given positive linear coordinates of the ends there are a positive frame adapted to them and a
field without zeros which on the ends above height `-1/8` is the first coordinate field: it is
turned into the last field of the frame behind the ends.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_endFrame`: the frame and the field.
-/

open scoped Manifold ContDiff
open Set Function Manifold Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable (P : TorusManifold)

/-- **The frame and the field of data on a piece with ends.** -/
theorem exists_endFrame {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {C : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hC2 : ∀ i y, C i y 2 = y 2)
    (hdet : ∀ i, ∀ y ∈ slab 1, 0 < (collarMatrix he (P.endMap i (C i)) y).det) :
    ∃ (e' : Fin 3 → P.Field)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (u : P.Field),
      (∀ x, 0 < (frameMatrix he e' x).det) ∧
      IsEndField he' u u ∧
      IsRotatedFlatRegion he' u {x | ∃ i p, -(1 / 8) < p.2 ∧ P.torusEnd i p = x} ∧
      ∀ i (y : Fin 3 → ℝ), -(1 / 8) < y 2 → ∀ k,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (C i)) y (Pi.single k 1) =
          flatField he' u k (P.endMap i (C i) y) := by
  set Φ : Fin P.numEnds → (Fin 3 → ℝ) → P.carrier := fun i => P.endMap i (C i)
  have hcol := fun i ℓ => P.isTorusCollar_endMap i (C i) (hC2 i) ℓ
  have hrange : ∀ i, range (Φ i) = range (P.torusEnd i) := fun i => by
    show range (P.endCollar i ∘ C i) = _
    rw [(C i).surjective.range_comp, P.range_endCollar i]
  have himage : ∀ i c, Φ i '' {y | c ≤ y 2} = P.torusEnd i '' {p | c ≤ p.2} := fun i c => by
    rw [← P.image_endCollar i c]
    show (P.endCollar i ∘ C i) '' _ = _
    rw [image_comp]
    congr 1
    ext z
    refine ⟨?_, fun hz => ⟨(C i).symm z, ?_, (C i).apply_symm_apply z⟩⟩
    · rintro ⟨y, hy, rfl⟩
      show c ≤ C i y 2
      rwa [hC2]
    · show c ≤ (C i).symm z 2
      rw [← hC2 i ((C i).symm z), ContinuousLinearEquiv.apply_symm_apply]
      exact hz
  have hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)) := fun i j hij => by
    show Disjoint _ _
    rw [hrange, hrange]
    exact P.disjoint_torusEnd hij
  have hclosed : ∀ i (c : ℝ), IsClosed (Φ i '' {y | c ≤ y 2}) := fun i c => by
    rw [himage]
    exact P.isClosed_image_torusEnd_of_le i (isClosed_Ici.preimage continuous_snd) fun _ hp => hp
  obtain ⟨e', he', hpos, -, had⟩ := exists_isAdaptedFrame_end hcol hdisj (fun i => hclosed i 0)
    he hdet
  choose φ hφ2 hφL hφe using had
  obtain ⟨u, hu, hreg, hflat⟩ := exists_field_of_isAdaptedEnd he' hcol hdisj
    (fun i => hclosed i _) hφ2 hφL hφe
  have hU : {x | ∃ i p, -(1 / 8) < p.2 ∧ P.torusEnd i p = x} = ⋃ i, Φ i '' {y | -(1 / 8) < y 2} := by
    ext x
    rw [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, rfl⟩ := surjective_torusCover p
      refine ⟨(C i).symm z, ?_, by simp [Φ, endMap, endCollar]⟩
      show -(1 / 8) < (C i).symm z 2
      rw [← hC2 i ((C i).symm z), ContinuousLinearEquiv.apply_symm_apply]
      exact hp
    · rintro ⟨y, hy, rfl⟩
      exact ⟨torusCover (C i y), by show -(1 / 8) < C i y 2; rwa [hC2], rfl⟩
  exact ⟨e', he', u, hpos, hu, hU ▸ hreg, hflat⟩

end SeibergWitten.TorsionSide.TorusManifold

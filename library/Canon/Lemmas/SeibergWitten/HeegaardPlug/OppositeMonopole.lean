/-
Nondegenerate monopoles for a multiple of an exact field, in the opposite frame.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData

/-!
# Nondegenerate monopoles in the opposite frame

The official data of an exact field have the opposite frame. A monopole for a multiple of the field
is nondegenerate if and only if it is nondegenerate in the opposite frame.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_isNondegenerate_iff`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace MonopoleFloer.AreOpposite

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {u u' : (y : Y) → TangentSpace (𝓡 3) y}
  {q q' : Field Y → Field Y} (h : AreOpposite e e' u u' q q')
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {x : Field Y}
include h

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Stationary pairs** in the opposite frame. -/
theorem isStationary (hx : IsStationary he u q x) : IsStationary he' u' q' (oppositeField x) := by
  refine ⟨⟨hx.smooth.1.neg, hx.smooth.2⟩, ?_⟩
  rw [h.gradient he he', hx.gradient_eq_zero]
  exact Prod.ext (neg_neg _) neg_zero

/-- **Nondegenerate monopoles** in the opposite frame. -/
theorem isNondegenerate_blowUp [CompactSpace Y] [T2Space Y] (hx : IsStationary he u q x)
    (hn : IsNondegenerate he u q (blowUp e x)) :
    FurtherProofs.MonopoleKnot.IsMonopole he' u' q' (oppositeField x) ∧
      IsNondegenerate he' u' q' (blowUp e' (oppositeField x)) := by
  have h1 : blowUp e' (oppositeField x) = oppositePoint (blowUp e x) := by
    simp only [blowUp, h.frameVolume he]
    rfl
  refine ⟨⟨h.isStationary he he' hx, fun h2 => ?_⟩, h1 ▸ h.isNondegenerate he he' hn⟩
  have h3 := hn.1.1.2.2
  simp [blowUp, show x.2 = 0 from h2] at h3

end MonopoleFloer.AreOpposite

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Nondegenerate monopoles** in the opposite frame. -/
theorem exists_isNondegenerate_iff {Q : DataPath M V} {v : V}
    (hQ : Q.frame v = fun k y => -G.frame k y) {r : ℝ} {x : MonopoleFloer.Field M} :
    (∃ h, ((Q.datum v).perturb (q := fun _ => (r • G.field, 0)) h).IsNondegenerate
      (oppositeField x)) ↔
    IsStationary G.isFrame (fun y => G.vector (Q.direction y) y) (fun _ => (r • G.field, 0)) x ∧
      MonopoleFloer.IsNondegenerate G.isFrame (fun y => G.vector (Q.direction y) y)
        (fun _ => (r • G.field, 0)) (blowUp G.frame x) := by
  borelize M
  have ho := areOpposite_smul hQ Q.direction r
  constructor
  · rintro ⟨h, h1, h2⟩
    have h3 := ho.isNondegenerate_blowUp (Q.isLocalFrameOn v) G.isFrame h1.toIsStationary h2
    have h0 : oppositeField (oppositeField x) = x := Prod.ext (neg_neg _) rfl
    exact h0 ▸ ⟨h3.1.toIsStationary, h3.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨isTame_opposite (Q.isLocalFrameOn v) hQ _ r,
      ho.symm.isNondegenerate_blowUp G.isFrame (Q.isLocalFrameOn v) h1 h2⟩

end SeibergWitten.HeegaardPlug.ExactField

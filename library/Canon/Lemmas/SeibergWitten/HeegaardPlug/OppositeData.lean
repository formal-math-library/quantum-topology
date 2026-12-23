/-
The frame and the field of the monopole equations for the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields

/-!
# Data for the opposite orientation

The official signs of monopoles belong to the data for the opposite orientation. Their frame is
opposite to that of the field of the plug, and so is their vector field, up to its length.

## Main results

* `SeibergWitten.HeegaardPlug.IsFieldPath.exists_areOpposite`: data for an exact field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStar.exists_areOpposite`: **data for the field of a
  plug.**
-/

open Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The data for the opposite orientation have the opposite frame, and the opposite of a field with
the given direction. -/
theorem IsFieldPath.exists_areOpposite {Q : DataPath M} {G₀ : ExactField o} (hQ : IsFieldPath Q G₀)
    (hQ1 : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hG₀ : G₀.frame = e)
    {v : (y : M) → TangentSpace (𝓡 3) y} (hv : Q.direction = direction he v) (r : ℝ) :
    ∃ u : (y : M) → TangentSpace (𝓡 3) y, direction he u = direction he v ∧
      AreOpposite e (Q.opposite.datum r).frame u (Q.opposite.datum r).field 0 0 := by
  refine ⟨fun y => ∑ j, Q.direction y j • e j y, hv ▸ funext fun y =>
    direction_sum_smul he ((Finset.sum_congr rfl fun j _ => sq _).trans (hQ1 y)),
    funext fun j => funext fun (y : M) => ?_, funext fun (y : M) => ?_,
    fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  · show -Q.frame r j y = -e j y
    rw [hQ.frame_eq, hG₀]
  · show ∑ j, Q.direction y j • -Q.frame r j y = -∑ j, Q.direction y j • e j y
    simp only [hQ.frame_eq, hG₀, smul_neg, Finset.sum_neg_distrib]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The data for the opposite orientation** of a plug have the opposite frame, and the opposite of
a field with the given direction. -/
theorem AlignedField.IsStar.exists_areOpposite {J : Type*} {η : ℝ} {x' : J → Fin g ⊕ Fin g → ℝ}
    {G : J → ExactField o} {G₀ : ExactField o} {Q : DataPath M} (h : N.IsStar η x' G G₀ Q)
    {v : (y : M) → TangentSpace (𝓡 3) y} (hv : Q.direction = direction N.isFrame v) (r : ℝ) :
    ∃ u : (y : M) → TangentSpace (𝓡 3) y, direction N.isFrame u = direction N.isFrame v ∧
      AreOpposite N.frame (Q.opposite.datum r).frame u (Q.opposite.datum r).field 0 0 :=
  h.isFieldPath.exists_areOpposite h.isFitting.dotProduct_self h.frame_eq hv r

end SeibergWitten.HeegaardPlug

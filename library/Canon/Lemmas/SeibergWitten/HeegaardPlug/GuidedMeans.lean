/-
Means of the values of guided fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MeanField

/-!
# Means of the values of guided fields

A guided field follows a holomorphic disc. We compare means of its values with the aligned field.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eq_and_le_of_mem`: means of a guided field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.stoppedField_and`: stopped guided fields.
-/

open Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (h : N.IsGuided K κ ℓ η q G ξ V)

include h

/-- The means of a guided field do not move near the zeros, and they are nearly as long as the
aligned field. -/
theorem AlignedField.IsGuided.eq_and_le_of_mem {x : M} {v : Fin 3 → ℝ}
    (hv : v ∈ closedConvexHull ℝ (range fun s => (G s).field x)) :
    (N.field x ⬝ᵥ N.field x < 1 / 2 → v = N.field x) ∧ N.field x ⬝ᵥ N.field x ≤ 2 * (v ⬝ᵥ v) := by
  have h1 := le_dotProduct_of_mem (u := N.field x) (k := 15 / 16 * (N.field x ⬝ᵥ N.field x))
    (fun s => ?_) hv
  · refine ⟨fun hx => eq_of_mem (fun s => (h.field_eq_or s x).resolve_right fun h2 => ?_) hv, ?_⟩
    · linarith [h2.1]
    · have h2 : 0 ≤ (v - N.field x) ⬝ᵥ (v - N.field x) := Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _
      have h3 : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v (N.field x)] at h2
      linarith
  · have h3 : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    obtain h2 | h2 := h.field_eq_or s x
    · rw [h2]
      linarith
    · rw [h2.1, dotProduct_comm]
      linarith [h2.2]

/-- A stopped guided field does not move near the zeros, and is nearly as long as the aligned
field. -/
theorem AlignedField.IsGuided.stoppedField_and [T2Space M] [CompactSpace M] {G₁ G₂ : ExactField o}
    (hG : IsMovingField G A G₁ G₂) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) (x : M) :
    let v := stoppedField G G₁ G₂ R t x
    (N.field x ⬝ᵥ N.field x < 1 / 2 → v = N.field x) ∧ N.field x ⬝ᵥ N.field x ≤ 2 * (v ⬝ᵥ v) :=
  h.eq_and_le_of_mem (hG.stoppedField_mem convex_closedConvexHull isClosed_closedConvexHull
    (fun s => subset_closedConvexHull (mem_range_self s)) hR t)

end SeibergWitten.HeegaardPlug

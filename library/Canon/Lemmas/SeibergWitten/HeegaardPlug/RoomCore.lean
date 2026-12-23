/-
Where an exchange is not complete, the set where nothing moves lies in the core.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom

/-!
# Exchanges and the core of a still set

The set where nothing moves along a surface consists of its core and of boxes about the rays of the
handles. In these boxes the exchange of two copies of the manifold is complete.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.carrier_subset`: the boxes in the
  coordinates of the handles.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.mem_interior_core`: the other
  points lie in the core.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} (h : R.HasRoom s) (hμ : 0 < μ)
include h hμ

/-- The set where nothing moves consists of its core and of boxes about the rays of the handles, in
which the exchange is complete. -/
theorem AlignedField.SolvableSurface.HasRoom.carrier_subset :
    R.still.carrier ⊆ interior R.still.core ∪ ⋃ j, N.handle j '' {p |
      p 0 ∈ Ico (-1 / 8) (s.right + s.room / 2) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 100} := by
  have hs := s.hasLongRay
  refine h.hasBoxes.carrier_subset.trans (union_subset_union_right _ (iUnion_mono fun j => ?_))
  rw [(h.isRayChart j).image_closure_rayBox (by cases j; exacts [.inl rfl, .inr rfl]) hμ
    (by linarith [hs.one_le, s.room_pos]) (by norm_num)]
  refine image_mono fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt ?_⟩, hp.2.trans (by norm_num)⟩
  linarith [hs.add_le, hs.lt, s.nine_le_room]

/-- **Where the exchange is not complete**, the set where nothing moves lies in its core. -/
theorem AlignedField.SolvableSurface.HasRoom.mem_interior_core (hB : s.right + s.room ≤ B) {y : M}
    (hy : y ∈ R.still.carrier) (h0 : N.exchangeAngle s y ≠ 0) : y ∈ interior R.still.core :=
  (h.carrier_subset hμ hy).resolve_right fun h1 => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h1
    exact h0 (N.eventually_exchangeAngle_eq_zero s j hB hp.1 hp.2).self_of_nhds

end SeibergWitten.HeegaardPlug

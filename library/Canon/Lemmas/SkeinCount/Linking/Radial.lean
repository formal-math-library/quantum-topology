/-
Linking numbers with radial branes.
-/
import Canon.Geometry.SkeinCount.Brane.Linking

/-!
# Linking numbers with radial branes

The chain of a radial brane does not come back to the Lagrangian.  So its film is empty, and the
linking numbers count the points of a curve on the chain alone.

## Main results

* `SkeinsOnBranes.RadialBraneFamily.isTransverse_iff`: transversality.
* `SkeinsOnBranes.RadialBraneFamily.linkingNumber_film`: the linking numbers.
-/

open Module Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.RadialBraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- Transversality to a radial brane is `SkeinsOnBranes.NodalMap.IsTransverse`. -/
theorem isTransverse_iff (B : RadialBraneFamily σ IM M) (s : ℝ) (u : NodalMap E X) :
    B.toBraneFamily.IsTransverse s u ↔ u.IsTransverse B.toBraneFamily s := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact NodalMap.isTransverseOff_of_radial ⟨h1, fun p hp => ⟨(h2 p hp.1).1, fun m hm =>
      ((h2 p hp.1).2 m hm).1⟩, fun p hp => h3 p hp.1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun p hp => ?_, fun p hp => h3 p ⟨hp, notMem_empty p⟩⟩
    obtain ⟨⟨h4, -⟩, h5⟩ := h2 p ⟨hp, notMem_empty p⟩
    exact ⟨h4, fun m hm => ⟨h5 m hm, fun w hw => by
      rw [B.crossing_eq_empty] at hw
      exact hw⟩⟩

/-- A radial brane has the linking numbers `SkeinsOnBranes.NodalMap.linkingNumber`. -/
theorem linkingNumber_film (B : RadialBraneFamily σ IM M) (s : ℝ) (u : NodalMap E X) :
    B.film.linkingNumber s u = u.linkingNumber B s := by
  have h : ∀ N, B.film.IsBoundaryNumber s u N → N = 0 := by
    rintro N ⟨n, c, h, -, -, -, rfl⟩
    have : IsEmpty B.film.carrier := inferInstanceAs (IsEmpty Empty)
    exact Finset.sum_eq_zero fun k _ => finsum_of_isEmpty _
  unfold BraneFamily.Film.linkingNumber
  split_ifs with hN
  · rw [h _ hN.choose_spec, add_zero]
    rfl
  · rw [add_zero]
    rfl

end SkeinsOnBranes.RadialBraneFamily

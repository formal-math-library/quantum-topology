/-
The dimension of a moduli space of trajectories and its formal dimension.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Dimension
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension
import Canon.Lemmas.MonopoleFloer.Reducible.Ends

/-!
# The dimension of a moduli space and its formal dimension

For an admissible perturbation the dimension of the moduli space at a trajectory is the relative
index of the terms of its ends, and one more in the boundary obstructed case, from a boundary stable
to a boundary unstable class.

## Main result

* `MonopoleFloer.hasDimension_iff_eq_relativeIndex`
-/

open scoped Manifold ContDiff
open Set Manifold Filter UniformSpace FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)
open SemilinearFlow

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

open Classical in
/-- **The dimension of a moduli space** at a trajectory is the relative index of the ends, and one
more from a boundary stable to a boundary unstable class. -/
theorem hasDimension_iff_eq_relativeIndex
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c c' : BlownUp Y}
    {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') (hB : IsPointTerm hn q c B)
    (hB' : IsPointTerm hn q c' B') (ha : IsAdmissiblePerturbation he u q) {n : ℕ} :
    HasDimension he u q γ n ↔ (n : ℤ) = relativeIndex (freeOperator hn) B B' +
      if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then 1 else 0 := by
  have key {n : ℕ} (h : HasDimension he u q γ n) :
      (n : ℤ) = relativeIndex (freeOperator hn) B B' +
        if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then 1 else 0 := by
    by_cases hab : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
    · have hr := radius_eq_zero_of_isTrajectory hu hu0 hq (.inl hab.1) hγ
      rw [((hasDimension_iff_hasReducibleDimension hu hu0 hq hγ hr
        (.inl hab.1)).1 h).relativeIndex_eq hu hu0 hq hγ h₀ h₁ hB hB' ha hr, if_pos hab,
        boundaryShift, if_neg (notMem_unstableClasses hu hu0 hq hab.1), boundaryShift,
        if_pos hab.2]
      ring
    · rw [h.relativeIndex_eq hu hu0 hq hγ h₀ h₁ hB hB' ha hab, if_neg hab, add_zero]
  refine ⟨key, fun h => ?_⟩
  obtain ⟨m, hm⟩ := (exists_hasDimension hu hu0 hq hγ ha.1).1
  exact Nat.cast_injective (R := ℤ) ((key hm).trans h.symm) ▸ hm

end MonopoleFloer

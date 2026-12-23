/-
The trajectories near a crossing.
-/
import Canon.Lemmas.Supplements.Monopole.CrossingDegrees

/-!
# Trajectories near a crossing

Near a crossing there is one irreducible class, and no counted trajectory leaves it for an irreducible
or a boundary stable class.  The map `U` reaches it only through a boundary unstable class, that is
by the correction terms of the “to” complex.

## Main results

* `Supplements.Monopole.IsCrossed.rigidTrajectories_eq_empty`,
  `Supplements.Monopole.IsCrossed.rigidReducibleTrajectories_eq_empty`,
  `Supplements.Monopole.IsCrossed.cutTrajectories_eq_empty`,
  `Supplements.Monopole.IsCrossed.cutReducibleTrajectories_eq_empty`: no trajectories.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace Supplements.Monopole

namespace IsCrossed

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {b : CriticalClass he u q} {M : ℤ → CriticalClass he u q} {deg : CriticalClass he u q → ℤ}
  (h : IsCrossed he u q b M deg)
include h

/-- The degree of the irreducible class is not higher than that of any generator. -/
private theorem deg_sub_le {y : CriticalClass he u q}
    (hy : y ∈ irreducibleClasses he u q ∪ stableClasses he u q) : deg b - deg y ≤ 0 := by
  rw [h.irreducibleClasses_eq, h.stableClasses_eq] at hy
  obtain rfl | ⟨j, hj, rfl⟩ := hy
  · simp
  · rw [h.deg_irreducible, h.deg_stable j hj]
    have : 0 < j := hj
    omega

private theorem notMem_stableClasses : b ∉ stableClasses he u q := by
  rw [h.stableClasses_eq]
  rintro ⟨j, hj, rfl⟩
  have h1 : 0 < j := hj
  have h2 := (h.deg_stable j h1).symm.trans h.deg_irreducible
  omega

/-- No rigid trajectory leaves the irreducible class for a generator. -/
theorem rigidTrajectories_eq_empty {y : CriticalClass he u q}
    (hy : y ∈ irreducibleClasses he u q ∪ stableClasses he u q) :
    rigidTrajectories he u q b y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨γ, hγ, -, hm, -⟩
  have h1 := h.sub_eq hγ (fun h' => h.notMem_stableClasses h'.1) hm
  have h2 := h.deg_sub_le hy
  omega

/-- No cut trajectory leaves the irreducible class for a generator. -/
theorem cutTrajectories_eq_empty (σ : BlownUp Y → ℂ) {y : CriticalClass he u q}
    (hy : y ∈ irreducibleClasses he u q ∪ stableClasses he u q) :
    cutTrajectories he u q σ b y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨γ, hγ, hm, -⟩
  have h1 := h.sub_eq hγ (fun h' => h.notMem_stableClasses h'.1) hm
  have h2 := h.deg_sub_le hy
  omega

/-- The dimensions of the moduli spaces inside the boundary. -/
private theorem two_mul_sub_eq {i j : ℤ} {γ : ℝ → BlownUp Y} {m : ℕ}
    (hγ : IsTrajectory he u q (M i) (M j) γ) (hr : ∀ t, (γ t).radius = 0)
    (hm : HasReducibleDimension he u q γ m) : 2 * (i - j) = m := by
  have h1 (i : ℤ) : deg (M i) = 2 * i + boundaryShift he u q (M i) := by
    rw [boundaryShift, h.unstableClasses_eq, h.injective.mem_set_image]
    obtain hi | hi := le_or_gt i 0
    · rw [h.deg_unstable i hi, if_pos (mem_Iic.2 hi)]
    · rw [h.deg_stable i hi, if_neg (notMem_Iic.2 hi), add_zero]
  linarith [h.sub_eq_of_radius_eq_zero hγ hr hm, h1 i, h1 j]

/-- There are no rigid trajectories inside the boundary. -/
theorem rigidReducibleTrajectories_eq_empty (i j : ℤ) :
    rigidReducibleTrajectories he u q (M i) (M j) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨γ, hγ, -, hr, hm, -⟩
  have h1 := h.two_mul_sub_eq hγ hr hm
  omega

/-- The cut trajectories inside the boundary join neighbours. -/
theorem cutReducibleTrajectories_eq_empty (σ : BlownUp Y → ℂ) {i j : ℤ} (hij : i ≠ j + 1) :
    cutReducibleTrajectories he u q σ (M i) (M j) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨γ, hγ, hr, hm, -⟩
  have h1 := h.two_mul_sub_eq hγ hr hm
  omega

end IsCrossed

end Supplements.Monopole

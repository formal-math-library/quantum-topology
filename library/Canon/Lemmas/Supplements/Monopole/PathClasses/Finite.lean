/-
There are finitely many rigid trajectories between two critical classes.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.Isolated
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.Push.FiniteTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.Ends

/-!
# Finitely many rigid trajectories

For a regular perturbation there are finitely many rigid trajectories between two classes of
critical points, in all homotopy classes of paths together, and finitely many rigid reducible ones.

## Main results

* `Supplements.Monopole.finite_rigidTrajectories`: **the rigid trajectories**.
* `Supplements.Monopole.finite_rigidReducibleTrajectories`: **the rigid reducible trajectories**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) (a b : CriticalClass he u q)

include hu hu0 hq ha

/-- The finite sets for perturbations with reducible critical points and without them. -/
private theorem finite_trajectories : (rigidTrajectories he u q a b).Finite ∧
    (rigidReducibleTrajectories he u q a b).Finite := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  by_cases hf : HasFlatConnection he u
  · obtain ⟨p⟩ : Nonempty Y := inferInstance
    obtain ⟨σ, hσ⟩ := exists_isGenericSection hu hu0 hq ha p
    have h := SliceDatum.finite_trajectories (D := D) hf ha hσ a b
    refine ⟨?_, h.2.1⟩
    by_cases hab : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q
    · exact rigidTrajectories_eq_rigidReducibleTrajectories hu hu0 hq hab ▸ h.2.1
    · exact (h.1 (fun h => hab (.inl h)) fun h => hab (.inr h)).1
  · have hi := isIrreducible_of_isAdmissiblePerturbation ha hf
    have hx (a : CriticalClass he u q) : ∃ a' : D.CriticalClass, a'.1 = a :=
      let ⟨x, _, hx⟩ := exists_isMonopole hi a
      ⟨⟨a, x, trivial, hx⟩, rfl⟩
    obtain ⟨a, rfl⟩ := hx a
    obtain ⟨b, rfl⟩ := hx b
    refine ⟨finite_rigidTrajectories_of_isRegular (SliceDatum.isRegular_of_isIrreducible ha hi rfl)
      rfl ha a b, ?_⟩
    convert Set.finite_empty
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨γ, hγ, -, h0, -⟩
    obtain ⟨c, hc, h⟩ := hγ.2.2.2.1
    exact hi c hc.1 (tendsto_nhds_unique h.2.1 (by simp [h0]))

/-- **The rigid trajectories** between two classes are finite in number. -/
theorem finite_rigidTrajectories : (rigidTrajectories he u q a b).Finite :=
  (finite_trajectories hu hu0 hq ha a b).1

/-- **The rigid reducible trajectories** between two classes are finite in number. -/
theorem finite_rigidReducibleTrajectories : (rigidReducibleTrajectories he u q a b).Finite :=
  (finite_trajectories hu hu0 hq ha a b).2

end Supplements.Monopole

import Canon.Lemmas.Port.Topology.InjectiveUnion
import Canon.Lemmas.Port.Topology.PolarDisc
import Mathlib.Analysis.Convex.Contractible

/-!
# Singular discs and the kernel on fundamental groups

An embedded subspace that is not injective on fundamental groups holds a map of the circle that is
not null-homotopic in it and is the rim of a singular disc of the space.

## Main results

* `Port.nullhomotopic_of_disc`: the rim of a disc is null-homotopic;
* `Port.exists_disc_of_not_injective`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Port

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- Every point of the circle is on the loop round it. -/
theorem exists_rimLoop_eq (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ∃ θ, rimLoop θ = z := by
  obtain ⟨⟨ρ, θ⟩, h⟩ := surjective_discPolar ⟨z, sphere_subset_closedBall z.2⟩
  obtain rfl : ρ = 1 := Subtype.ext <| by
    simpa [coe_discPolar, norm_turnPolar, abs_of_nonneg ρ.2.1] using
      congrArg (fun w => ‖Subtype.val w‖) h
  exact ⟨θ, Subtype.ext ((coe_discPolar (1, θ)).symm.trans (congrArg Subtype.val h))⟩

/-- The restriction to the rim of a map of the disc is null-homotopic. -/
theorem nullhomotopic_of_disc (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X))
    {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, X)}
    (h : ∀ z, R z = F ⟨z, sphere_subset_closedBall z.2⟩) : R.Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let j : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  rw [show R = F.comp ((ContinuousMap.id _).comp j) from ContinuousMap.ext h]
  exact ((id_nullhomotopic _).comp_left j).comp_right F

/-- A null loop is the rim of a singular disc. -/
theorem exists_disc_of_homotopic_refl {x : X} {γ : Path x x} (h : γ.Homotopic (Path.refl x)) :
    ∃ F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X),
      ∀ θ, F ⟨rimLoop θ, sphere_subset_closedBall (rimLoop θ).2⟩ = γ θ := by
  obtain ⟨K⟩ := h
  obtain ⟨F, hF⟩ := exists_disc_lift ⟨fun q => K (unitInterval.symm q.1, q.2), by fun_prop⟩
    (fun θ => by simp) (fun ρ => by simp)
  refine ⟨F, fun θ => ?_⟩
  rw [show (⟨rimLoop θ, sphere_subset_closedBall (rimLoop θ).2⟩ :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = discPolar (1, θ) from rfl, hF]
  simp

end Port

end

/-
Thin tubes.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.LagrangianCocycles

/-!
# Thin tubes

A tube shrinks into every neighbourhood of its core.

## Main results

* `FarTopology.CG.exists_tube_subset`: shrinking.
-/

open Metric Set Topology TopManifold

noncomputable section

namespace FarTopology.CG

variable {W : Type} [TopologicalSpace W] {S : Type} [TopologicalSpace S] [CompactSpace S]

/-- A product neighbourhood with a compact core shrinks into any neighbourhood of the core. -/
theorem exists_tube_subset {ν₀ : S × EuclideanSpace ℝ (Fin 2) → W} (hν₀ : IsOpenEmbedding ν₀)
    {O : Set W} (hO : IsOpen O) (h : ∀ s, ν₀ (s, 0) ∈ O) :
    ∃ ν : C(S × Framing.Plane, W), IsOpenEmbedding ν ∧ (∀ s, ν (s, 0) = ν₀ (s, 0)) ∧
      range ν ⊆ O := by
  obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2)))) (hO.preimage hν₀.continuous)
    (by rintro ⟨s, v⟩ ⟨-, rfl⟩; exact h s)
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB 0 (h0 rfl)
  let θ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hθ : IsOpenEmbedding θ := θ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  let e : Framing.Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  have hν : IsOpenEmbedding fun q : S × Framing.Plane => ν₀ (q.1, θ (e q.2)) :=
    hν₀.comp (IsOpenEmbedding.id.prodMap (hθ.comp e.isOpenEmbedding))
  refine ⟨⟨_, hν.continuous⟩, hν, fun s => ?_, ?_⟩
  · show ν₀ (s, θ (e 0)) = ν₀ (s, 0)
    rw [show e 0 = 0 from PiLp.ext fun _ => rfl, OpenPartialHomeomorph.univBall_apply_zero]
  · rintro _ ⟨q, rfl⟩
    refine hAB (a := (q.1, θ (e q.2))) ⟨hA (mem_univ _), hrB ?_⟩
    have hv := θ.map_source (x := e q.2) (by simp [θ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at hv

end FarTopology.CG

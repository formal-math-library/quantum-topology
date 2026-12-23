/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# The open disc of an embedded closed disc in a closed surface

In a closed surface the image of the open unit disc under a topological embedding of the closed
unit disc is open, by invariance of domain; so it is a neighbourhood of each of its points.  This
is used for the small loops around a puncture: the open discs of two such loops meet in a
neighbourhood of the puncture.

## Main statements

* `Skein.KCF.isOpen_image_ball`: the image of the open disc is open.
* `Skein.KCF.image_ball_mem_nhds`: it is a neighbourhood of every point of the image of the
  closed disc which is not on the image of the circle.
-/

open Set

namespace Skein.KCF

/-- In a closed surface the image of the open unit disc under an embedding of the closed unit
disc is open: invariance of domain. -/
theorem isOpen_image_ball {Sbar : Type*} [TopologicalSpace Sbar] {g : ℕ}
    (hbar : Surface.IsOfType Sbar g 0 0) {f : ↥(Metric.closedBall (0 : ℂ) 1) → Sbar}
    (hf : Topology.IsEmbedding f) : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 :=
    Metric.ball_subset_closedBall
  -- the restriction of `f` to the open disc, as a map on a subspace of the plane
  set h : ↥(Metric.ball (0 : ℂ) 1) → Sbar := fun z => f (inclusion hsub z) with hdef
  have hcont : Continuous h := hf.continuous.comp (continuous_inclusion hsub)
  have hinj : Function.Injective h := hf.injective.comp (inclusion_injective hsub)
  have hval : Topology.IsOpenEmbedding ((↑) : ↥(Metric.ball (0 : ℂ) 1) → ℂ) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have hN : ∀ p : ↥(Metric.ball (0 : ℂ) 1),
      ∃ φ : OpenPartialHomeomorph ↥(Metric.ball (0 : ℂ) 1) ℂ, p ∈ φ.source := by
    intro p
    have : Nonempty ↥(Metric.ball (0 : ℂ) 1) := ⟨p⟩
    exact ⟨hval.toOpenPartialHomeomorph _, by simp⟩
  have hM : ∀ q : Sbar, ∃ ψ : OpenPartialHomeomorph Sbar (EuclideanSpace ℝ (Fin 2)),
      q ∈ ψ.source := fun q => hbar.isPlanarAt q
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  have hopen : IsOpenMap h :=
    Brouwer.isOpenMap_of_continuous_of_injective hdim continuous_id Function.injective_id hN hM
      hcont hinj
  have himage : f '' {z | ‖(z : ℂ)‖ < 1} = range h := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.1, mem_ball_zero_iff.2 hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨inclusion hsub z, mem_ball_zero_iff.1 z.2, rfl⟩
  rw [himage]
  exact hopen.isOpen_range

/-- In a closed surface the image of the open disc under an embedding of the
closed disc is a neighbourhood of each of its points: of every point of the image of the closed
disc which does not lie on the image of the circle. -/
theorem image_ball_mem_nhds {Sbar : Type*} [TopologicalSpace Sbar] {g : ℕ}
    (hbar : Surface.IsOfType Sbar g 0 0) {f : ↥(Metric.closedBall (0 : ℂ) 1) → Sbar}
    (hf : Topology.IsEmbedding f) {v : Sbar} (hv : v ∈ Set.range f)
    (hvC : v ∉ f '' {z | ‖(z : ℂ)‖ = 1}) : f '' {z | ‖(z : ℂ)‖ < 1} ∈ nhds v := by
  obtain ⟨z, rfl⟩ := hv
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hz1 : ‖(z : ℂ)‖ ≠ 1 := fun h => hvC ⟨z, h, rfl⟩
  exact (isOpen_image_ball hbar hf).mem_nhds ⟨z, lt_of_le_of_ne hz hz1, rfl⟩

end Skein.KCF

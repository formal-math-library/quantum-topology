/-
Properties of the maps that exhibit the interior of a handlebody.
-/
import Canon.Models.Published5.OpenHandlebody.Presented

/-!
# Properties of embeddings of open handlebodies

* `Published5.StandardDiagram.IsOpenHandlebodyEmbedding.isOpen_handlebodyImage`,
  `Published5.StandardDiagram.IsOpenHandlebodyEmbedding.nonempty_homeomorph`: the handlebody fills an
  open set homeomorphic to its interior.
* `Published5.StandardDiagram.IsOpenHandlebodyEmbedding.apply_attachingMap`: the maps agree on the
  attaching regions.
* `Published5.StandardDiagram.IsOpenHandlebodyEmbedding.handlebodyImage_ne_univ`: the interior of the
  handlebody is not all of a compact space.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

variable {X : StandardDiagram}

/-- A point of the sphere off all removed discs. -/
theorem exists_pole (X : StandardDiagram) {t : ℝ} (ht : t < 1) :
    ∃ s : ℝ, t < s ∧ 0 ≤ s ∧ s < 1 ∧ ∀ r ∈ Icc s 1, ∀ a ∈ range X.centre,
      X.radius < ‖Kirby.secondCoord (r • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) - a‖ := by
  have h : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ a ∈ range X.centre,
      X.radius < ‖Kirby.secondCoord (r • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) - a‖ := by
    rw [Filter.eventually_all_finite X.isDotConfiguration.1]
    intro a ha
    refine (continuousAt_const.eventually_lt (ContinuousAt.norm (((Kirby.continuous_secondCoord.comp
      (continuous_id.smul continuous_const)).sub continuous_const).continuousAt)) ?_)
    simp only [one_smul, Kirby.secondCoord_single_two]
    exact X.isDotConfiguration.lt_norm_one_sub ha
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨max (max t 0) (1 - δ / 2) / 2 + 1 / 2, ?_, ?_, ?_, fun r hr a ha => hb ?_ a ha⟩
  · linarith [le_max_left (max t 0) (1 - δ / 2), le_max_left t 0]
  · linarith [le_max_left (max t 0) (1 - δ / 2), le_max_right t 0]
  · have : max (max t 0) (1 - δ / 2) < 1 := max_lt (max_lt ht one_pos) (by linarith)
    linarith
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, le_max_right (max t 0) (1 - δ / 2)]

variable {W : Type*} [TopologicalSpace W] {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W}

/-- The interior of the handlebody fills an open set. -/
theorem IsOpenHandlebodyEmbedding.isOpen_handlebodyImage (h : X.IsOpenHandlebodyEmbedding g η) :
    IsOpen (X.handlebodyImage g η) := by
  obtain ⟨φ, hφ, hg, hη⟩ := h
  rw [X.handlebodyImage_eq_range hg hη]
  exact hφ.isOpen_range

/-- The part of the space that the interior of the handlebody fills is homeomorphic to it. -/
theorem IsOpenHandlebodyEmbedding.nonempty_homeomorph (h : X.IsOpenHandlebodyEmbedding g η) :
    Nonempty (X.openHandlebody ≃ₜ X.handlebodyImage g η) := by
  obtain ⟨φ, hφ, hg, hη⟩ := h
  rw [X.handlebodyImage_eq_range hg hη]
  exact ⟨hφ.isEmbedding.toHomeomorph⟩

/-- The maps of the ball and of a 2-handle agree on the open attaching region. -/
theorem IsOpenHandlebodyEmbedding.apply_attachingMap (h : X.IsOpenHandlebodyEmbedding g η)
    (j : Fin X.numHandles) (a : Circle) {b : closedBall (0 : ℂ) 1} (hb : ‖(b : ℂ)‖ < 1) :
    g (X.attachingMap j (a, b)) = η j (a, b) := by
  obtain ⟨φ, -, hg, hη⟩ := h
  have hx := (X.handle_mem_openHandlebody_iff j (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b)).2 hb
  exact (hg ⟨_, hx⟩ ⟨_, sphere_subset_closedBall (X.attachingMap j (a, b)).2⟩
    (Kirby.Trace.ball_tube X.attachingMap j a b)).trans (hη ⟨_, hx⟩ j _ rfl).symm

/-- A curve that lies in a closed set until its end ends in it. -/
theorem mem_of_forall_lt {Y : Type*} [TopologicalSpace Y] {C : Set Y} (hC : IsClosed C) {s : ℝ}
    (hs : s < 1) {γ : Icc s 1 → Y} (hγ : Continuous γ) (h : ∀ r : Icc s 1, (r : ℝ) < 1 → γ r ∈ C) :
    γ ⟨1, hs.le, le_rfl⟩ ∈ C := by
  by_contra h1
  have heq : γ ⁻¹' C = {r : Icc s 1 | (r : ℝ) < 1} := by
    ext r
    refine ⟨fun hr => lt_of_le_of_ne r.2.2 fun e => h1 ?_, h r⟩
    rwa [show (⟨1, hs.le, le_rfl⟩ : Icc s 1) = r from Subtype.ext e.symm]
  have hcl : IsClopen (γ ⁻¹' C) :=
    ⟨hC.preimage hγ, heq ▸ isOpen_lt continuous_subtype_val continuous_const⟩
  have : PreconnectedSpace (Icc s 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hu := hcl.eq_univ ⟨⟨s, le_rfl, hs.le⟩, h _ hs⟩
  exact h1 (hu.symm.subset (mem_univ _))

/-- The interior of the handlebody is not compact. -/
theorem not_isCompact_openHandlebody (X : StandardDiagram) : ¬ IsCompact X.openHandlebody := by
  intro hc
  have := Kirby.Trace.t2Space X.attachingMap X.continuous_attachingMap
  rcases Nat.eq_zero_or_pos X.numHandles with h0 | hpos
  · have he : IsEmpty (Fin X.numHandles) := h0 ▸ Fin.isEmpty'
    obtain ⟨s, -, hs0, hs1, hs⟩ := X.exists_pole (t := 0) one_pos
    have hn : ∀ r ∈ Icc s 1, ‖r • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ = r := fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg (hs0.trans hr.1)]
      simp
    let γ : Icc s 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun r =>
      ⟨(r : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ),
        mem_closedBall_zero_iff.2 ((hn r r.2).trans_le r.2.2)⟩
    have hγ : Continuous γ := by fun_prop
    have h1 := mem_of_forall_lt hc.isClosed hs1 ((Kirby.Trace.continuous_ball _).comp hγ)
      fun r hr => (X.ball_mem_openHandlebody_iff _).2 ⟨hs r r.2, Or.inl ((hn r r.2).trans_lt hr)⟩
    have h2 := ((X.ball_mem_openHandlebody_iff _).1 h1).2
    simp only [IsEmpty.exists_iff, or_false] at h2
    exact absurd ((hn 1 ⟨hs1.le, le_rfl⟩).symm.trans_lt h2) (lt_irrefl _)
  · have hn : ∀ r ∈ Icc (0 : ℝ) 1, ‖(r : ℂ)‖ = r := fun r hr => by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
    let γ : Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 := fun r =>
      (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨((r : ℝ) : ℂ), mem_closedBall_zero_iff.2 ((hn r r.2).trans_le r.2.2)⟩)
    have hγ : Continuous γ := by fun_prop
    have h1 := mem_of_forall_lt hc.isClosed one_pos
      ((Kirby.Trace.continuous_handle X.attachingMap ⟨0, hpos⟩).comp hγ)
      fun r hr => (X.handle_mem_openHandlebody_iff _ _).2 ((hn r r.2).trans_lt hr)
    have h2 := (X.handle_mem_openHandlebody_iff _ _).1 h1
    exact absurd ((hn 1 ⟨zero_le_one, le_rfl⟩).symm.trans_lt h2) (lt_irrefl _)

/-- The interior of the handlebody does not fill a compact space. -/
theorem IsOpenHandlebodyEmbedding.handlebodyImage_ne_univ [CompactSpace W]
    (h : X.IsOpenHandlebodyEmbedding g η) : X.handlebodyImage g η ≠ univ := by
  intro hu
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have h1 : CompactSpace (X.handlebodyImage g η) := by
    rw [hu]
    exact isCompact_iff_compactSpace.1 isCompact_univ
  exact X.not_isCompact_openHandlebody (isCompact_iff_compactSpace.2 e.symm.compactSpace)

end Published5.StandardDiagram

end

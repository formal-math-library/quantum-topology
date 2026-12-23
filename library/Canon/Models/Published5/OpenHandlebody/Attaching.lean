/-
The solid tori of a diagram in standard position.
-/
import Canon.Models.Published5.OpenHandlebody.Properties

/-!
# The solid tori of a diagram in standard position

* `Published5.StandardDiagram.two_mul_radius_lt`: the discs of different dotted circles are disjoint.
* `Published5.StandardDiagram.exists_sphereLinkingNumber_eq`: a component and the curve to which its
  2-handle attaches `S¹ × {1}` have linking number the framing.
* `Published5.StandardDiagram.exists_isOpenHandlebodyEmbedding_self`: the interior of the handlebody
  is exhibited in itself.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

variable (X : StandardDiagram)

/-- A dotted circle runs in its round solid torus. -/
theorem norm_secondCoord_sub_centre_le (i : X.dotted) (t : ℝ) :
    ‖Kirby.secondCoord (X.link.toLink i t) - X.centre i‖ ≤ X.radius :=
  (X.tube_dotted i).subset ⟨(t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, X.tube.core i t⟩

/-- The discs of different dotted circles are disjoint. -/
theorem two_mul_radius_lt {i j : X.dotted} (hij : i ≠ j) :
    2 * X.radius < ‖X.centre i - X.centre j‖ := by
  refine X.isDotConfiguration.2.2.2 _ (mem_range_self i) _ (mem_range_self j) fun h => ?_
  have h1 := X.norm_secondCoord_sub_centre_le i 0
  rw [h] at h1
  obtain ⟨⟨s, w⟩, -, hs⟩ := (X.tube_dotted j).symm.subset h1
  rw [← X.tube.core i 0] at hs
  exact hij (Subtype.ext (X.tube.injective hs).1.symm)

/-- The attaching map on a point of the circle given by its angle. -/
theorem attachingMap_exp (j : Fin X.numHandles) (t : ℝ) (w : closedBall (0 : ℂ) 1) :
    X.attachingMap j (Circle.exp t, w) = X.tube (X.component j) (t, w) := by
  rw [attachingMap, Kirby.attachingMap, Circle.coe_exp]
  exact X.tube.apply_arg_exp _ t w

/-- A component and the curve to which its 2-handle attaches `S¹ × {1}` have linking number the
framing. -/
theorem exists_sphereLinkingNumber_eq (j : Fin X.numHandles) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, K 0 t = X.link.toLink (X.component j) t) ∧
      (∀ t, K 1 t = X.attachingMap j (Circle.exp t, ⟨1, by simp⟩)) ∧
      K.sphereLinkingNumber 0 1 = X.link.framing (X.component j) := by
  refine ⟨X.tube.corePair (X.component j), fun t => X.tube.corePair_zero _ t, fun t => ?_,
    X.linkingNumber_tube _ (X.component_notMem j)⟩
  rw [X.attachingMap_exp, Knot.Tube.corePair_one]
  rfl

/-- The interior of the handlebody is not empty. -/
theorem nonempty_openHandlebody : X.openHandlebody.Nonempty := by
  obtain ⟨s, -, hs0, hs1, hs⟩ := X.exists_pole (t := 0) one_pos
  have hn : ‖s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    simp
  exact ⟨Kirby.Trace.ball _ ⟨s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ),
    mem_closedBall_zero_iff.2 (hn.trans_le hs1.le)⟩,
    (X.ball_mem_openHandlebody_iff _).2 ⟨hs s ⟨le_rfl, hs1.le⟩, Or.inl (hn.trans_lt hs1)⟩⟩

/-- The interior of the handlebody is exhibited in itself. -/
theorem exists_isOpenHandlebodyEmbedding_self :
    ∃ (g : EuclideanSpace ℝ (Fin 4) → X.openHandlebody)
      (η : Fin X.numHandles → ℂ × ℂ → X.openHandlebody),
      X.IsOpenHandlebodyEmbedding g η ∧ X.handlebodyImage g η = univ := by
  classical
  obtain ⟨x₀, hx₀⟩ := X.nonempty_openHandlebody
  let g : EuclideanSpace ℝ (Fin 4) → X.openHandlebody := fun p =>
    if h : ∃ hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Kirby.Trace.ball X.attachingMap ⟨p, hp⟩ ∈ X.openHandlebody then ⟨_, h.choose_spec⟩
    else ⟨x₀, hx₀⟩
  let η : Fin X.numHandles → ℂ × ℂ → X.openHandlebody := fun j q =>
    if h : ∃ (h1 : q.1 ∈ closedBall (0 : ℂ) 1) (h2 : q.2 ∈ closedBall (0 : ℂ) 1),
      Kirby.Trace.handle X.attachingMap j (⟨q.1, h1⟩, ⟨q.2, h2⟩) ∈ X.openHandlebody then
      ⟨_, h.choose_spec.choose_spec⟩
    else ⟨x₀, hx₀⟩
  have hg : ∀ (x : X.openHandlebody) (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Kirby.Trace.ball X.attachingMap p = x → g p = id x := by
    intro x p hp
    have h : ∃ hp : (p : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Kirby.Trace.ball X.attachingMap ⟨p, hp⟩ ∈ X.openHandlebody := ⟨p.2, hp ▸ x.2⟩
    exact (dif_pos h).trans (Subtype.ext hp)
  have hη : ∀ (x : X.openHandlebody) (j : Fin X.numHandles)
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      Kirby.Trace.handle X.attachingMap j q = x → η j (q.1, q.2) = id x := by
    intro x j q hq
    have h : ∃ (h1 : ((q.1 : ℂ), (q.2 : ℂ)).1 ∈ closedBall (0 : ℂ) 1)
      (h2 : ((q.1 : ℂ), (q.2 : ℂ)).2 ∈ closedBall (0 : ℂ) 1),
      Kirby.Trace.handle X.attachingMap j (⟨q.1, h1⟩, ⟨q.2, h2⟩) ∈ X.openHandlebody :=
      ⟨q.1.2, q.2.2, hq ▸ x.2⟩
    exact (dif_pos h).trans (Subtype.ext hq)
  exact ⟨g, η, ⟨id, IsOpenEmbedding.id, hg, hη⟩, (X.handlebodyImage_eq_range hg hη).trans range_id⟩

end Published5.StandardDiagram

end

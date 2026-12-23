/-
The points of the interior of a handlebody with dotted circles.
-/
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Published5.OpenHandlebody

/-!
# The points of the interior of a handlebody

* `Published5.StandardDiagram.ball_mem_openHandlebody_iff`: the points of the ball that lie in the
  interior of the handlebody.
* `Published5.StandardDiagram.handle_mem_openHandlebody_iff`: the same for the 2-handles.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

variable (X : StandardDiagram)

/-- The 2-handles are attached along components without a dot. -/
theorem component_notMem (j : Fin X.numHandles) : X.component j ∉ X.dotted :=
  X.range_component.subset (mem_range_self j)

/-- The attaching maps are injective and have disjoint images. -/
theorem attachingMap_injective (i j : Fin X.numHandles) (p q : Circle × closedBall (0 : ℂ) 1)
    (h : X.attachingMap i p = X.attachingMap j q) : i = j ∧ p = q := by
  obtain ⟨h1, h2⟩ := Kirby.attachingMap_injective X.tube _ _ p q h
  exact ⟨X.component.injective h1, h2⟩

/-- The attaching maps are continuous. -/
theorem continuous_attachingMap (j : Fin X.numHandles) : Continuous (X.attachingMap j) :=
  Kirby.continuous_attachingMap X.tube _

/-- The attaching regions lie outside the removed neighbourhoods of the discs. -/
theorem radius_lt_norm_attachingMap (j : Fin X.numHandles) (p : Circle × closedBall (0 : ℂ) 1)
    {a : ℂ} (ha : a ∈ range X.centre) :
    X.radius < ‖Kirby.secondCoord (X.attachingMap j p : EuclideanSpace ℝ (Fin 4)) - a‖ := by
  obtain ⟨i, rfl⟩ := ha
  by_contra hle
  obtain ⟨⟨s, b⟩, -, hsb⟩ := (X.tube_dotted i).symm.subset
    (show ‖Kirby.secondCoord (X.attachingMap j p : EuclideanSpace ℝ (Fin 4)) - X.centre i‖ ≤
      X.radius from not_lt.1 hle)
  exact X.component_notMem j ((X.tube.injective hsb).1 ▸ i.2)

/-- The attaching regions lie in the hollow ball. -/
theorem attachingMap_mem_hollowBall (j : Fin X.numHandles) (p : Circle × closedBall (0 : ℂ) 1) :
    (X.attachingMap j p : EuclideanSpace ℝ (Fin 4)) ∈
      Kirby.hollowBall (range X.centre) X.radius :=
  ⟨(mem_sphere_zero_iff_norm.1 (X.attachingMap j p).2).le,
    fun _ ha => (X.radius_lt_norm_attachingMap j p ha).le⟩

/-- A point of the ball lies in the handlebody when it lies in the hollow ball. -/
theorem ball_mem_hollow_iff (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Kirby.Trace.ball X.attachingMap p ∈
        Kirby.Trace.hollow X.attachingMap (range X.centre) X.radius ↔
      (p : EuclideanSpace ℝ (Fin 4)) ∈ Kirby.hollowBall (range X.centre) X.radius :=
  ⟨fun h => h p rfl, fun h _ hq => Kirby.Trace.ball_injective _ hq ▸ h⟩

/-- The 2-handles lie in the handlebody. -/
theorem handle_mem_hollow (j : Fin X.numHandles) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    Kirby.Trace.handle X.attachingMap j q ∈
      Kirby.Trace.hollow X.attachingMap (range X.centre) X.radius := by
  intro p hp
  obtain ⟨h, hpq⟩ := (Kirby.Trace.ball_eq_handle_iff_exists _).1 hp
  exact hpq ▸ X.attachingMap_mem_hollowBall _ _

/-- A point of the ball lies in the interior of the handlebody when it keeps off the removed
neighbourhoods of the discs and lies inside the ball or in an open attaching region. -/
theorem ball_mem_openHandlebody_iff (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody ↔
      (∀ a ∈ range X.centre, X.radius < ‖Kirby.secondCoord p - a‖) ∧
        (‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 ∨ ∃ (j : Fin X.numHandles) (a : Circle)
          (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 ∧
            (X.attachingMap j (a, b) : EuclideanSpace ℝ (Fin 4)) = p) := by
  have hinj := X.attachingMap_injective
  have hsurg : Kirby.Trace.ball X.attachingMap p ∈ Kirby.Trace.surgeredSphere X.attachingMap ↔
      ¬ (‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 ∨ ∃ (j : Fin X.numHandles) (a : Circle)
          (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 ∧
            (X.attachingMap j (a, b) : EuclideanSpace ℝ (Fin 4)) = p) := by
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hp | hp
    · simp only [hp, true_or, not_true, iff_false]
      exact Kirby.Trace.ball_notMem_boundary_of_norm_lt _ hp
    · obtain ⟨x, hx⟩ : ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          p = ⟨x, sphere_subset_closedBall x.2⟩ := ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩
      subst hx
      rw [Kirby.Trace.ball_mem_boundary_iff _ hinj]
      simp only [hp, lt_irrefl, false_or, not_exists, not_and]
      exact ⟨fun h j a b hb e => h j a b hb (Subtype.ext e),
        fun h j a b hb e => h j a b hb (congrArg Subtype.val e)⟩
  have hdot : Kirby.Trace.ball X.attachingMap p ∈ Kirby.Trace.ball X.attachingMap '' {p |
        ∃ a ∈ range X.centre,
          ‖Kirby.secondCoord (p : EuclideanSpace ℝ (Fin 4)) - a‖ = X.radius} ↔
      ∃ a ∈ range X.centre,
        ‖Kirby.secondCoord (p : EuclideanSpace ℝ (Fin 4)) - a‖ = X.radius :=
    (Kirby.Trace.ball_injective _).mem_set_image
  rw [openHandlebody, Kirby.Trace.hollowBoundary, mem_sdiff, mem_inter_iff, mem_union, hsurg, hdot,
    X.ball_mem_hollow_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => lt_of_le_of_ne (h1.2 a ha) fun e => h2 ⟨h1, Or.inr ⟨a, ha, e.symm⟩⟩,
      by_contra fun h => h2 ⟨h1, Or.inl h⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨mem_closedBall_zero_iff.1 p.2, fun a ha => (h1 a ha).le⟩, ?_⟩
    rintro ⟨-, h | ⟨a, ha, e⟩⟩
    · exact h h2
    · exact (h1 a ha).ne' e

/-- A point `(a, b)` of a 2-handle lies in the interior of the handlebody when `‖b‖ < 1`. -/
theorem handle_mem_openHandlebody_iff (j : Fin X.numHandles)
    (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    Kirby.Trace.handle X.attachingMap j q ∈ X.openHandlebody ↔ ‖(q.2 : ℂ)‖ < 1 := by
  have hle : ‖(q.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
  rw [openHandlebody, Kirby.Trace.hollowBoundary, mem_sdiff, mem_inter_iff, mem_union,
    Kirby.Trace.handle_mem_boundary_iff _ X.attachingMap_injective]
  constructor
  · rintro ⟨h1, h2⟩
    exact hle.lt_of_ne fun e => h2 ⟨h1, Or.inl e⟩
  · refine fun h => ⟨X.handle_mem_hollow j q, ?_⟩
    rintro ⟨-, h1 | ⟨p, ⟨a, ha, e⟩, hp⟩⟩
    · exact h.ne h1
    · obtain ⟨h', hpq⟩ := (Kirby.Trace.ball_eq_handle_iff_exists _).1 hp
      rw [hpq] at e
      exact (X.radius_lt_norm_attachingMap _ _ ha).ne' e

end Published5.StandardDiagram

end

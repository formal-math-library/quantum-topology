/-
Other framings of the ribbons of a ribbon diagram, in the same classes.
-/
import Canon.Lemmas.RibbonGraph.LegDirection
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Reframing a ribbon diagram

The figure of a ribbon diagram sees the framing vector at a point of a ribbon only up to a
positive factor and up to adding a multiple of the velocity. This file shows that the framings
of a diagram may be replaced by any other smooth vector fields that have this form along the
ribbons and are kept at the free ends: the result is a ribbon diagram with the same figure.

* `RibbonGraphB.Diagram.Reframing`: other framings of the ribbons of a diagram in the same
  classes.
* `RibbonGraphB.Diagram.Reframing.diagram`, `RibbonGraphB.Diagram.Reframing.figure_diagram`: they
  form a diagram with the same figure.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-- The determinant of two vectors and a third one does not change when a combination of the
two vectors is added to the third one, and it is multiplied by the factor of the third one. -/
theorem det3_smul_add_smul_combination (a b ν : ℝ × ℝ × ℝ) (β κ x y : ℝ) :
    det3 a b (β • ν + κ • (x • a + y • b)) = β * det3 a b ν := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  obtain ⟨ν₁, ν₂, ν₃⟩ := ν
  simp only [det3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ring

/-- Two vectors stay independent when the second is multiplied by a number that is not zero
and a multiple of the first is added to it. -/
theorem linearIndependent_smul_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {v w : E}
    {β : ℝ} (hβ : β ≠ 0) (κ : ℝ) (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![v, β • w + κ • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have h1 : (s + t * κ) • v + (t * β) • w = 0 := by
    rw [← hst, smul_add, smul_smul, smul_smul, add_smul]
    abel
  obtain ⟨h2, h3⟩ := h _ _ h1
  have ht : t = 0 := (mul_eq_zero.1 h3).resolve_right hβ
  rw [ht, zero_mul, add_zero] at h2
  exact ⟨h2, ht⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Other framings of the ribbons of a diagram in the same classes: smooth vector fields that
are, along every ribbon, a positive multiple of the framing vector plus a multiple of the
velocity, that are periodic on the annuli, and that are still constant near the free ends. -/
structure Diagram.Reframing (D : Diagram A B) where
  /-- The new framings. -/
  framing : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  framing_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
    framing r s = b • D.framing r s + c • deriv (D.strand r) s
  periodic : ∀ r, D.graph.annular r = true → Function.Periodic (framing r) 1
  vertical : ∀ b, D.graph.IsFree b → ∀ top p v,
    IsVerticalEnd (D.strand b.1) (D.framing b.1) b.2 top p v →
      IsVerticalEnd (D.strand b.1) (framing b.1) b.2 top p v

namespace Diagram.Reframing

variable {D : Diagram A B} (Q : D.Reframing)

/-- The diagram with the new framings. -/
def diagram : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand := D.strand
  framing := Q.framing
  plaque := D.plaque
  boundary_covered := D.boundary_covered
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := Q.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := by
    obtain ⟨b, hb, c, h⟩ := Q.framing_eq r s hs
    rw [h]
    exact linearIndependent_smul_add_smul hb.ne' c (D.framing_independent r s hs)
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr := ⟨(D.annular_periodic r hr).1, Q.periodic r hr⟩
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp ?_⟩
    rintro b x ⟨e1, ⟨a, bb, hbb, e2⟩, e3⟩
    obtain ⟨β, hβ, κ, hf⟩ := Q.framing_eq b.1 _ (level_mem b.2)
    refine ⟨e1, ⟨a, bb, hbb, e2⟩, ?_⟩
    have hv : deriv (D.strand b.1) (level b.2) =
        (-outward b.2 * a) • fderiv ℝ (D.plaque c) (x, level top) (1, 0) +
          (-outward b.2 * (bb * outward top)) • fderiv ℝ (D.plaque c) (x, level top) (0, 1) := by
      have h4 := congrArg (fun w => -outward b.2 • w) e2
      simp only [smul_smul, smul_add] at h4
      rw [show -outward b.2 * -outward b.2 = 1 by cases b.2 <;> simp [outward], one_smul] at h4
      exact h4
    rw [hf, hv, det3_smul_add_smul_combination]
    exact mul_pos hβ e3
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    exact ⟨top, a, ha, h1, h2, Q.vertical b hb top a.1 a.2.1 h3⟩

/-- The diagram with the new framings has the graph of the given diagram. -/
@[simp]
theorem diagram_graph : Q.diagram.graph = D.graph :=
  rfl

/-- The diagram with the new framings has the colouring of the given diagram. -/
@[simp]
theorem diagram_colouring : Q.diagram.colouring = D.colouring :=
  rfl

/-- The diagram with the new framings has the curves of the ribbons of the given diagram. -/
@[simp]
theorem diagram_strand : Q.diagram.strand = D.strand :=
  rfl

/-- The framings of the diagram with the new framings are the new framings. -/
@[simp]
theorem diagram_framing : Q.diagram.framing = Q.framing :=
  rfl

/-- The diagram with the new framings has the squares of the coupons of the given diagram. -/
@[simp]
theorem diagram_plaque : Q.diagram.plaque = D.plaque :=
  rfl

/-- **The diagram with the new framings has the same figure.** -/
theorem figure_diagram : Q.diagram.figure = D.figure := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨β, hβ, κ, hf⟩ := Q.framing_eq r s hs
    refine ⟨r, s, hs, a, ha, b * β, mul_pos hb hβ, b * κ + c, ?_⟩
    show (D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
      b • Q.framing r s + c • deriv (D.strand r) s, D.colouring.ribbon r) = _
    rw [hf, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨β, hβ, κ, hf⟩ := Q.framing_eq r s hs
    refine ⟨r, s, hs, a, ha, b / β, div_pos hb hβ, c - b / β * κ, ?_⟩
    show _ = (D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (b / β) • Q.framing r s + (c - b / β * κ) • deriv (D.strand r) s, D.colouring.ribbon r)
    rw [hf, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, div_mul_cancel₀ _ hβ.ne',
      show b / β * κ + (c - b / β * κ) = c by ring]

end Diagram.Reframing

end RibbonGraphB

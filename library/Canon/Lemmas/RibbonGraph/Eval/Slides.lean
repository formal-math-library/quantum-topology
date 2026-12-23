/-
Diagrams of ribbons in the centre plane of the cube without horizontal tangents: the vertical
ribbons over a centred object and the slides of the associator and of the unitors.
-/
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Slides of centred objects

A diagram is *upright in the centre plane* when it has no coupon, its ribbons lie in the plane
`x = 1 / 2`, their framing vectors point to the side of the viewer and their tangents are
nowhere horizontal. This file shows that the diagrams of vertical ribbons over a centred object
are of this kind, and so are the ribbons over centred objects carried along a path of blocks
that keeps the first coordinate: the slides of the associator and of the unitors.

## Main results

* `RibbonGraphB.Diagram.upright_of_figure`: the condition read from the figure of a diagram.
* `RibbonGraphB.Boundary.IsCentred.upright_cylinder`,
  `RibbonGraphB.Boundary.IsCentred.upright_tubeFigure`: the vertical ribbons over a centred
  object, and these ribbons carried along a path of blocks that keeps the first coordinate.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- A convex combination of two blocks that keep the first coordinate keeps it. -/
theorem app_fst_combo {m m' : Block} (hm : ∀ p, (m.app p).1 = p.1)
    (hm' : ∀ p, (m'.app p).1 = p.1) (u : ℝ) (p : ℝ × ℝ) :
    (((1 - u) • m + u • m').app p).1 = p.1 := by
  have h : ((1 - u) • m + u • m').app p = (1 - u) • m.app p + u • m'.app p := by
    rw [← appL_apply, map_add, map_smul, map_smul, appL_apply, appL_apply]
  rw [h, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hm, hm', smul_eq_mul, smul_eq_mul]
  ring

/-- A straight path between two blocks that keep the first coordinate keeps it. -/
theorem app_fst_slide {m m' : Block} (hm : ∀ p, (m.app p).1 = p.1)
    (hm' : ∀ p, (m'.app p).1 = p.1) (t : ℝ) (p : ℝ × ℝ) : ((slide m m' t).app p).1 = p.1 :=
  app_fst_combo hm hm' _ p

/-- The composite of two blocks that keep the first coordinate keeps it. -/
theorem app_fst_comp {m m' : Block} (hm : ∀ p, (m.app p).1 = p.1)
    (hm' : ∀ p, (m'.app p).1 = p.1) (p : ℝ × ℝ) : ((m.comp m').app p).1 = p.1 := by
  rw [app_comp, hm, hm']

/-- The retraction onto the half `y < 1 / 2` keeps the first coordinate. -/
theorem app_fst_lHalf (p : ℝ × ℝ) : (lHalf.app p).1 = p.1 := by
  simp [lHalf, app_rect]

/-- The retraction onto the half `y > 1 / 2` keeps the first coordinate. -/
theorem app_fst_rHalf (p : ℝ × ℝ) : (rHalf.app p).1 = p.1 := by
  simp [rHalf, app_rect]

/-- The map of space of a path of blocks that keep the first coordinate keeps it. -/
theorem tube_fst {P : ℝ → Block} (hx : ∀ t p, ((P t).app p).1 = p.1) (p : ℝ × ℝ × ℝ) :
    (tube P p).1 = p.1 :=
  hx p.2.2 (p.1, p.2.1)

/-- The derivative of the map of space of a smooth path of blocks that keep the first
coordinate keeps the first component of a vector. -/
theorem fderiv_tube_fst {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hx : ∀ t p, ((P t).app p).1 = p.1) (p d : ℝ × ℝ × ℝ) : (fderiv ℝ (tube P) p d).1 = d.1 := by
  have hd : DifferentiableAt ℝ (tube P) p :=
    ((contDiff_tube hP).differentiable (by simp)).differentiableAt
  have h1 : (fun q : ℝ × ℝ × ℝ => (tube P q).1) = fun q => q.1 := funext (tube_fst hx)
  have h2 := fderiv.fst hd
  rw [h1] at h2
  have h3 : (fderiv ℝ (tube P) p d).1 =
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ (tube P) p)) d := rfl
  rw [h3, ← h2]
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L d)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).fderiv

end Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Reading uprightness from the figure.** If every point of the figure of a diagram lies in
the centre plane `x = 1 / 2`, with a tangent vector that is not horizontal and a framing vector
with positive first component, then the diagram has no coupon if its figure has none, its
ribbons lie in the centre plane, their framing vectors have positive first component and their
velocities are nowhere horizontal. -/
theorem Diagram.upright_of_figure {A B : Boundary C} (E : Diagram A B)
    (h : ∀ z ∈ E.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1)
    (r : Fin E.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (E.strand r s).1 = 1 / 2 ∧ 0 < (E.framing r s).1 ∧ (deriv (E.strand r) s).2.2 ≠ 0 := by
  have hz : (E.strand r s, (1 * outward (E.graph.dir r)) • deriv (E.strand r) s,
      (1 : ℝ) • E.framing r s + (0 : ℝ) • deriv (E.strand r) s, E.colouring.ribbon r) ∈
      E.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h _ hz
  refine ⟨h1, ?_, ?_⟩
  · simpa using h3
  · intro h0
    apply h2
    simp [h0]

/-- A diagram whose figure has no coupon has no coupon. -/
theorem Diagram.coupons_eq_zero_of_figure {A B : Boundary C} (E : Diagram A B)
    (h : E.figure.2 = ∅) : E.graph.coupons = 0 := by
  have := E.isEmpty_coupons_of_figure h
  exact Nat.eq_zero_of_not_pos fun hpos => this.elim ⟨0, hpos⟩

namespace Boundary

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the associator has no coupon. -/
theorem assocFigure_snd (A B D : Boundary C) : (Boundary.assocFigure A B D).2 = ∅ := by
  show ((A.tubeFigure _).2 ∪ (B.tubeFigure _).2) ∪ (D.tubeFigure _).2 = ∅
  rw [tubeFigure_snd, tubeFigure_snd, tubeFigure_snd, Set.union_empty, Set.union_empty]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a centred object lie in the centre plane, are nowhere horizontal
and are framed towards the viewer. -/
theorem IsCentred.upright_cylinder {A : Boundary C} (hA : A.IsCentred) :
    ∀ z ∈ A.cylinder.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
  rintro _ ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩
  obtain ⟨h1, h2⟩ := hA a ha
  refine ⟨h1, ?_, ?_⟩
  · show x * outward a.2.2.2 ≠ 0
    cases a.2.2.2 <;> simp [outward, hx.ne']
  · show 0 < y * a.2.1.1
    rw [h2]
    simpa using hy

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a centred object, carried along a smooth path of blocks that
keep the first coordinate, lie in the centre plane, are nowhere horizontal and are framed
towards the viewer. -/
theorem IsCentred.upright_tubeFigure {A : Boundary C} (hA : A.IsCentred) {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) (hx : ∀ t p, ((P t).app p).1 = p.1) :
    ∀ z ∈ (A.tubeFigure P).1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hA.upright_cylinder z hz
  refine ⟨?_, ?_, ?_⟩
  · show (Block.tube P z.1).1 = 1 / 2
    rw [Block.tube_fst hx, h1]
  · show (fderiv ℝ (Block.tube P) z.1 z.2.1).2.2 ≠ 0
    rw [Block.fderiv_tube_height hP]
    exact h2
  · show 0 < (fderiv ℝ (Block.tube P) z.1 z.2.2.1).1
    rw [Block.fderiv_tube_fst hP hx]
    exact h3

end Boundary

end RibbonGraphB

end

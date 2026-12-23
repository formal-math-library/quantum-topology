/-
Ribbon diagrams of finitely many closed ribbons in the cube.
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Diagrams of closed ribbons

Finitely many framed closed curves in the open cube, smooth of period `1`, without double points
and with the framings nowhere tangent, form a ribbon diagram of annuli; a smooth family of such
systems gives diagrams deformable into each other.

## Main definitions

* `RibbonGraphB.IsLoopSystem γ ν`: the conditions on the curves and the framings.
* `RibbonGraphB.Diagram.ofLoops`: the diagram, every annulus directed along its parametrisation.

## Main results

* `RibbonGraphB.Diagram.figure_ofLoops`: its figure is the union of the figures of the curves.
* `RibbonGraphB.Diagram.isDeformableTo_ofLoops`: the ends of a smooth family are deformable into
  each other.
* `RibbonGraphB.Diagram.exists_ofLoops_figure_eq`: every closed diagram without coupons has the
  figure of such a diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The graph of `n` annuli, each directed along its parametrisation. -/
def loopsGraph (n : ℕ) : RibbonGraphB where
  ribbons := n
  coupons := 0
  dir _ := true
  annular _ := true
  legs c _ := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- The curves `γ r` with the vector fields `ν r` are framed closed curves in the open cube, of
period `1`, without double points and without common points. -/
structure IsLoopSystem {n : ℕ} (γ ν : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (γ r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (ν r)
  periodic : ∀ r, Function.Periodic (γ r) 1 ∧ Function.Periodic (ν r) 1
  independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ r) s, ν r s]
  injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ r s = γ r' s' →
    r = r' ∧ (s = s' ∨ |s - s'| = 1)
  mem_openCube : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s ∈ openCube

/-- Changing the framing of a curve by positive multiples and multiples of the velocity does not
change its figure. -/
theorem curveFigure_congr_framing {C : Type u} [Category.{v} C] {γ ν ν' : ℝ → ℝ × ℝ × ℝ}
    {σ : ℝ} {X : C}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ∃ η : ℝ, ν' s = β • ν s + η • deriv γ s) :
    curveFigure γ ν' σ X = curveFigure γ ν σ X := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    obtain ⟨β, hβ, η, hn⟩ := h s hs
    refine ⟨s, hs, a, ha, b * β, mul_pos hb hβ, b * η + e, ?_⟩
    simp [hn, smul_smul, add_smul, add_assoc]
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    obtain ⟨β, hβ, η, hn⟩ := h s hs
    refine ⟨s, hs, a, ha, b / β, div_pos hb hβ, e - b / β * η, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show b • ν s + e • deriv γ s = (b / β) • ν' s + (e - b / β * η) • deriv γ s
    rw [hn, smul_add, smul_smul, smul_smul, div_mul_cancel₀ b hβ.ne', sub_smul]
    abel

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The diagram of the annuli along the curves `γ r`, framed by `ν r` and coloured by `col r`. -/
def ofLoops {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν) (col : Fin n → C) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := loopsGraph n
  colouring := ⟨col, fun c => c.elim0⟩
  strand := γ
  framing := ν
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := h.strand_contDiff
  framing_contDiff := h.framing_contDiff
  plaque_contDiff := fun c => c.elim0
  framing_independent := h.independent
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r _ => h.periodic r
  strand_injective := fun r r' s s' hs hs' e =>
    ⟨(h.injective r r' s hs s' hs' e).1, (h.injective r r' s hs s' hs' e).2.imp id
      fun h1 => ⟨rfl, h1⟩⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun r s hs _ => h.mem_openCube r s hs
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [loopsGraph])

/-- The figure of the diagram of annuli is the union of the figures of its curves. -/
theorem figure_ofLoops {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν) (col : Fin n → C) :
    (ofLoops h col).figure = (⋃ r, (curveFigure (γ r) (ν r) 1 (col r)).1, ∅) := by
  refine Prod.ext (Set.ext fun z => ?_) (eq_empty_of_forall_notMem ?_)
  · simp only [figure, strandFigure, ofLoops, curveFigure, curveFigureOn, loopsGraph, outward,
      mem_iUnion, mem_ofPred_eq, if_true, mul_one]
  · rintro _ ⟨c, -⟩
    exact c.elim0

/-- The two ends of a smooth family of systems of framed closed curves are deformable into each
other. -/
theorem isDeformableTo_ofLoops {γ ν : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiff ℝ ∞ (γ r)) (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      IsLoopSystem (fun r s => γ r (t, s)) fun r s => ν r (t, s))
    (col : Fin n → C) :
    (ofLoops (h 0 (left_mem_Icc.2 zero_le_one)) col).IsDeformableTo
      (ofLoops (h 1 (right_mem_Icc.2 zero_le_one)) col) :=
  Relation.EqvGen.rel _ _ (Or.inr (isDeformationStep_iff_exists_family.2
    ⟨⟨loopsGraph n, ⟨col, fun c => c.elim0⟩, γ, ν, fun c => c.elim0,
      fun r => (hγ r).contDiffOn, fun r => (hν r).contDiffOn, fun c => c.elim0,
      fun t ht => ⟨ofLoops (h t ht) col, congrArg (Shape.mk _ _ _ _) (funext fun c => c.elim0)⟩⟩,
      congrArg (Shape.mk _ _ _ _) (funext fun c => c.elim0),
      congrArg (Shape.mk _ _ _ _) (funext fun c => c.elim0)⟩))

/-- A closed diagram without coupons has the figure of a diagram of annuli directed along their
parametrisations. -/
theorem exists_ofLoops_figure_eq (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hD : D.figure.2 = ∅) :
    ∃ (m : ℕ) (γ ν : Fin m → ℝ → ℝ × ℝ × ℝ) (h : IsLoopSystem γ ν) (col : Fin m → C),
      (ofLoops h col).figure = D.figure := by
  have hann : ∀ r, D.graph.annular r = true := fun r => D.annular_of_closed hD r
  set σ : Fin D.graph.ribbons → ℝ := fun r => outward (D.graph.dir r) with hσdef
  have hσ : ∀ r, σ r = 1 ∨ σ r = -1 := fun r => by
    cases h : D.graph.dir r <;> simp [hσdef, h, outward]
  have hd := fun r => (D.strand_contDiff r).differentiable (by simp)
  have hderiv : ∀ r s, deriv (fun s => D.strand r (σ r * s)) s =
      σ r • deriv (D.strand r) (σ r * s) := fun r s =>
    ((hd r _).hasDerivAt.scomp s (by simpa using (hasDerivAt_id s).const_mul (σ r))).deriv
  -- parameters in the unit interval
  have hpar : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
      D.strand r (σ r * s) = D.strand r u ∧ deriv (D.strand r) (σ r * s) = deriv (D.strand r) u ∧
        D.framing r (σ r * s) = D.framing r u ∧ (σ r = 1 → u = s) ∧ (σ r = -1 → u = 1 - s) := by
    intro r s hs
    rcases hσ r with e | e
    · refine ⟨s, hs, ?_⟩
      norm_num [e]
    · obtain ⟨h1, h2⟩ := D.annular_periodic r (hann r)
      have h1' : Function.Periodic (deriv (D.strand r)) 1 := fun x => by
        conv_rhs => rw [← show (fun y => D.strand r (y + 1)) = D.strand r from funext h1]
        exact (deriv_comp_add_const (D.strand r) 1 x).symm
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      norm_num [e]
      rw [show -s = 1 - s - 1 by ring, h1.sub_eq, h1'.sub_eq, h2.sub_eq]
      exact ⟨rfl, rfl, rfl⟩
  have hsys : IsLoopSystem (fun r s => D.strand r (σ r * s))
      fun r s => D.framing r (σ r * s) := by
    refine ⟨fun r => (D.strand_contDiff r).comp (contDiff_const.mul contDiff_id),
      fun r => (D.framing_contDiff r).comp (contDiff_const.mul contDiff_id), fun r => ?_,
      fun r s hs => ?_, fun r r' s hs s' hs' e => ?_, fun r s hs => ?_⟩
    · obtain ⟨h1, h2⟩ := D.annular_periodic r (hann r)
      rcases hσ r with e | e
      · simp only [e, one_mul]
        exact ⟨h1, h2⟩
      · refine ⟨fun s => ?_, fun s => ?_⟩ <;>
          simp only [e, show (-1 : ℝ) * (s + 1) = -1 * s - 1 by ring, h1.sub_eq, h2.sub_eq]
    · obtain ⟨u, hu, e1, e2, e3, -⟩ := hpar r s hs
      rw [hderiv, e2, e3]
      obtain h := LinearIndependent.pair_iff.1 (D.framing_independent r u hu)
      rw [LinearIndependent.pair_iff]
      intro x y hxy
      rw [smul_smul] at hxy
      obtain ⟨h1, h2⟩ := h _ _ hxy
      exact ⟨(mul_eq_zero.1 h1).resolve_right (by rcases hσ r with e | e <;> norm_num [e]), h2⟩
    · obtain ⟨u, hu, e1, -, -, hu1, hu2⟩ := hpar r s hs
      obtain ⟨u', hu', e1', -, -, hu1', hu2'⟩ := hpar r' s' hs'
      obtain ⟨rfl, h⟩ := D.strand_injective r r' u u' hu hu' (e1.symm.trans (e.trans e1'))
      refine ⟨rfl, ?_⟩
      rcases hσ r with e0 | e0
      · rw [hu1 e0, hu1' e0] at h
        exact h.imp (fun h => h) And.right
      · rw [hu2 e0, hu2' e0] at h
        rcases h with h | ⟨-, h⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by rwa [show (1 - s) - (1 - s') = -(s - s') by ring, abs_neg] at h)
    · obtain ⟨u, hu, e1, -⟩ := hpar r s hs
      show D.strand r (σ r * s) ∈ openCube
      rw [e1]
      exact D.strand_mem_openCube r u hu fun e he => by simp [RibbonGraphB.IsFree, hann r] at he
  refine ⟨_, _, _, hsys, D.colouring.ribbon, ?_⟩
  rw [figure_ofLoops]
  refine Prod.ext (Set.ext fun z => ?_) hD.symm
  simp only [mem_iUnion]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨u, hu, e1, e2, e3, -⟩ := hpar r s hs
    refine ⟨r, u, hu, a, ha, b, hb, c * σ r, ?_⟩
    simp only [hderiv, e1, e2, e3, smul_smul, mul_one]
    rfl
  · rintro ⟨r, u, hu, a, ha, b, hb, c, rfl⟩
    obtain ⟨s, hs, hsu⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (σ r = 1 → s = u) ∧ (σ r = -1 → s = 1 - u) := by
      rcases hσ r with e | e
      · exact ⟨u, hu, fun _ => rfl, fun h => by norm_num [e] at h⟩
      · exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun h => by norm_num [e] at h,
          fun _ => rfl⟩
    obtain ⟨u', -, e1, e2, e3, hu1, hu2⟩ := hpar r s hs
    obtain rfl : u' = u := by
      rcases hσ r with e | e
      · rw [hu1 e, hsu.1 e]
      · rw [hu2 e, hsu.2 e]; ring
    refine ⟨r, s, hs, a, ha, b, hb, c * σ r, ?_⟩
    have h2 : σ r * σ r = 1 := by rcases hσ r with e | e <;> norm_num [e]
    simp only [hderiv, e1, e2, e3, smul_smul, mul_one, mul_assoc, h2]
    rfl

end Diagram

end RibbonGraphB

end

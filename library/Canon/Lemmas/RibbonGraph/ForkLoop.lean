/-
Two more explicit coloured ribbon diagrams over the square: a coupon with two ribbons attached
to its bottom base, and a closed ribbon.
-/
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.ForkWitness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# A coupon with two inputs, and a closed ribbon

* `RibbonGraphB.Diagram.fork`: the diagram of a morphism `f : X ⊗ Y ⟶ 𝟙_ C`, a coupon whose
  bottom base carries a ribbon of colour `X` and, to the right of it, a ribbon of colour `Y`.
* `RibbonGraphB.Diagram.loop`: the diagram of one annulus, a circle in the plane of first
  coordinate `1 / 2` framed towards the viewer.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Each ribbon below the coupon, framed towards the viewer, is attached by its top base to the
bottom base of the coupon. -/
theorem isLegAt_fork (r : Fin 2) :
    IsLegAt (forkStrand r) (fun _ => (1, 0, 0)) forkPlaque true false (forkX r) := by
  refine ⟨forkStrand_one r, forkStrand_leaves r, ?_⟩
  rw [det3_fderiv_forkPlaque]
  norm_num

/-- A ribbon below the coupon ends vertically on the bottom face by its bottom base. -/
theorem isVerticalEnd_forkStrand (r : Fin 2) (σ : ℝ) :
    IsVerticalEnd (forkStrand r) (fun _ => (σ, 0, 0)) false false (1 / 2, forkY r) (σ, 0) :=
  ⟨forkStrand_zero r, rfl, Filter.Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩⟩

namespace Diagram

/-- The diagram of a morphism `f : X ⊗ Y ⟶ 𝟙_ C` with two inputs: one coupon coloured by `f`,
and two ribbons of direction `+` from the bottom face to the bottom base of the coupon, the
ribbon of colour `X` attached to the left of the ribbon of colour `Y`. Everything lies in the
plane of first coordinate `1 / 2`, and both ribbons are framed by the first coordinate
direction. -/
def fork {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) {B : Boundary C} (hB : B.pts = ∅) :
    Diagram (forkBoundary X Y 1 one_ne_zero) B where
  graph := forkGraph false
  colouring := ⟨![X, Y], fun _ => f⟩
  strand := forkStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun _ => forkPlaque
  boundary_covered := by
    intro top a ha
    cases top
    · exact fork_boundary_covered false X Y one_ne_zero a ha
    · simp [hB] at ha
  plaque_upward := fun _ q _ => forkPlaque_upward q
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := fun r s _ => linearIndependent_forkStrand r s one_ne_zero
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := fun r r' s s' _ _ h =>
    ⟨(forkStrand_injective h).1, Or.inl (forkStrand_injective h).2⟩
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := fun r c _ _ hs hq h => fork_strand_plaque false r c hs hq h
  legs_attached := by
    intro c top
    cases top
    · refine ⟨[1 / 3, 2 / 3], by simp [List.sortedLT_iff_pairwise]; norm_num, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num
      · show List.Forall₂ _ [((0 : Fin 2), true), ((1 : Fin 2), true)] [(1 / 3 : ℝ), 2 / 3]
        exact List.Forall₂.cons (isLegAt_fork 0)
          (List.Forall₂.cons (isLegAt_fork 1) List.Forall₂.nil)
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
  strand_mem_openCube := by
    intro r s hs h
    have h0 : s ≠ 0 := h false ((forkGraph_isFree_iff _ _).2 rfl)
    exact forkStrand_mem_openCube r ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), hs.2⟩
  plaque_mem_openCube := fun _ _ hq => forkPlaque_mem_openCube hq
  free_end := by
    rintro ⟨r, e⟩ hb
    have he : e = false := (forkGraph_isFree_iff _ _).1 hb
    subst he
    exact ⟨false, ((1 / 2, forkY r), (1, 0), ![X, Y] r, true),
      fork_mem_boundary X Y one_ne_zero r, rfl, rfl, isVerticalEnd_forkStrand r 1⟩

/-- The circle of radius `1 / 4` around the centre of the plane of first coordinate `1 / 2`,
run through once by the parameters in `[0, 1]`. -/
def loopStrand (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s), 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s))

theorem contDiff_loopStrand : ContDiff ℝ ∞ loopStrand := by
  unfold loopStrand
  fun_prop

theorem hasDerivAt_loopStrand (s : ℝ) :
    HasDerivAt loopStrand
      (0, -(Real.pi / 2 * Real.sin (2 * Real.pi * s)), Real.pi / 2 * Real.cos (2 * Real.pi * s))
      s := by
  have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ => 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s))
      (-(Real.pi / 2 * Real.sin (2 * Real.pi * s))) s := by
    have h := (((Real.hasDerivAt_cos _).comp s hl).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
    exact h.congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s))
      (Real.pi / 2 * Real.cos (2 * Real.pi * s)) s := by
    have h := (((Real.hasDerivAt_sin _).comp s hl).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
    exact h.congr_deriv (by ring)
  exact (hasDerivAt_const s (1 / 2 : ℝ)).prodMk (h2.prodMk h3)

theorem loopStrand_periodic : Function.Periodic loopStrand 1 := by
  intro s
  simp only [loopStrand, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The circle is run through once: two parameters of `[0, 1]` give the same point only when
they are equal or are the two ends of the interval. -/
theorem loopStrand_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : loopStrand s = loopStrand s') : s = s' ∨ |s - s'| = 1 := by
  have h2 : 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s) =
      1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s') := congrArg (fun z => z.2.1) h
  have h3 : 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s) =
      1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s') := congrArg (fun z => z.2.2) h
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by linarith
  have hsn : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by linarith
  have ha : ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * s' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj hc hsn
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk' : s - s' = k := by
    have : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hk1 : (-1 : ℝ) ≤ k := by linarith [hs.1, hs'.2]
  have hk2 : (k : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
  have hk1' : (-1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hk2' : k ≤ 1 := by exact_mod_cast hk2
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right
    rw [hk']
    norm_num
  · left
    have : s - s' = 0 := by simpa using hk'
    linarith
  · right
    rw [hk']
    norm_num

theorem loopStrand_mem_openCube (s : ℝ) : loopStrand s ∈ openCube := by
  have h1 := Real.neg_one_le_cos (2 * Real.pi * s)
  have h2 := Real.cos_le_one (2 * Real.pi * s)
  have h3 := Real.neg_one_le_sin (2 * Real.pi * s)
  have h4 := Real.sin_le_one (2 * Real.pi * s)
  simp only [loopStrand, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The velocity of the circle and the direction towards the viewer are independent. -/
theorem linearIndependent_loopStrand (s : ℝ) :
    LinearIndependent ℝ ![deriv loopStrand s, ((1, 0, 0) : ℝ × ℝ × ℝ)] := by
  rw [(hasDerivAt_loopStrand s).deriv, LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add, add_zero,
    Prod.mk_eq_zero] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha : a = 0 := by
    have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have h2' : a * Real.sin (2 * Real.pi * s) = 0 := by
      have : Real.pi / 2 * (a * Real.sin (2 * Real.pi * s)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have h3' : a * Real.cos (2 * Real.pi * s) = 0 := by
      have : Real.pi / 2 * (a * Real.cos (2 * Real.pi * s)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have : a * (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) = 0 := by
      linear_combination Real.sin (2 * Real.pi * s) * h2' + Real.cos (2 * Real.pi * s) * h3'
    rwa [e, mul_one] at this
  exact ⟨ha, h1⟩

/-- The ribbon graph with one ribbon of direction `ε`, which is an annulus, and no coupon. -/
abbrev loopGraph (ε : Bool) : RibbonGraphB where
  ribbons := 1
  coupons := 0
  dir := fun _ => ε
  annular := fun _ => true
  legs := fun c => c.elim0
  legs_nodup := fun c => c.elim0
  legs_disjoint := fun c => c.elim0
  annular_not_leg := fun _ _ c => c.elim0

/-- The diagram of one annulus of colour `X` and direction `ε`, between two boundaries without
points: the circle of radius `1 / 4` around the centre of the plane of first coordinate
`1 / 2`, framed towards the viewer. -/
def loop {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    Diagram A B where
  graph := loopGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => loopStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_loopStrand
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun _ s _ => linearIndependent_loopStrand s
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ _ => ⟨loopStrand_periodic, fun _ => rfl⟩
  strand_injective := by
    intro r r' s s' hs hs' h
    refine ⟨Subsingleton.elim (α := Fin 1) r r', ?_⟩
    rcases loopStrand_eq_iff hs hs' h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun _ s _ _ => loopStrand_mem_openCube s
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro b ⟨hb, -⟩
    exact absurd hb (by simp)

end Diagram

end RibbonGraphB

end

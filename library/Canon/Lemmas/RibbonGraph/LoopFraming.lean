/-
The closed ribbon over the square with its two framings, and its figure.
-/
import Canon.Lemmas.RibbonGraph.ForkLoop

/-!
# A closed ribbon framed away from the viewer

* `RibbonGraphB.Diagram.loopBack`: the diagram of one annulus on the same circle as
  `RibbonGraphB.Diagram.loop`, framed away from the viewer.
* The figures of the two annuli have the same points, tangent directions and colours, and are
  different: they differ in the framing only. The figures of the annulus with its two directions
  have the same points, framings and colours, and are different.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The velocity of the circle and the direction away from the viewer are independent. -/
theorem linearIndependent_loopStrand_neg (s : ℝ) :
    LinearIndependent ℝ ![deriv loopStrand s, ((-1, 0, 0) : ℝ × ℝ × ℝ)] := by
  have h := linearIndependent_loopStrand s
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  have h1 := h a (-b) (by
    rw [← hab]
    congr 1
    simp [Prod.smul_mk])
  exact ⟨h1.1, by simpa using h1.2⟩

/-- The diagram of one annulus of colour `X` and direction `ε`, between two boundaries without
points: the circle of radius `1 / 4` around the centre of the plane of first coordinate
`1 / 2`, framed away from the viewer. -/
def loopBack {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    Diagram A B where
  graph := loopGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => loopStrand
  framing := fun _ _ => (-1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_loopStrand
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun _ s _ => linearIndependent_loopStrand_neg s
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

variable {A B : Boundary C}

/-- The points of the figure of the annulus framed towards the viewer. -/
theorem mem_figure_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (loop hA hB X ε : Diagram A B).figure.1 ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (loopStrand s, (a * outward ε) • deriv loopStrand s,
          b • ((1, 0, 0) : ℝ × ℝ × ℝ) + c • deriv loopStrand s, X) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- The points of the figure of the annulus framed away from the viewer. -/
theorem mem_figure_loopBack (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (loopBack hA hB X ε : Diagram A B).figure.1 ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (loopStrand s, (a * outward ε) • deriv loopStrand s,
          b • ((-1, 0, 0) : ℝ × ℝ × ℝ) + c • deriv loopStrand s, X) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- The two annuli have no coupon. -/
theorem loopBack_figure_snd (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    (loopBack hA hB X ε : Diagram A B).figure.2 = (loop hA hB X ε : Diagram A B).figure.2 := by
  ext w
  constructor
  · rintro ⟨c, -⟩
    exact c.elim0
  · rintro ⟨c, -⟩
    exact c.elim0

/-- Framings aside, the two annuli have the same figure: the same points with the same tangent
directions and the same colours. -/
theorem image_loopBack_figure (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (z.1, z.2.1, z.2.2.2)) ''
        (loopBack hA hB X ε : Diagram A B).figure.1 =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (z.1, z.2.1, z.2.2.2)) ''
        (loop hA hB X ε : Diagram A B).figure.1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, a, ha, b, hb, c, rfl⟩ := (mem_figure_loopBack hA hB X ε z).1 hz
    exact ⟨_, (mem_figure_loop hA hB X ε _).2 ⟨s, hs, a, ha, 1, one_pos, 0, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, a, ha, b, hb, c, rfl⟩ := (mem_figure_loop hA hB X ε z).1 hz
    exact ⟨_, (mem_figure_loopBack hA hB X ε _).2 ⟨s, hs, a, ha, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The velocity of the circle has no component towards the viewer. -/
theorem deriv_loopStrand_fst (s : ℝ) : (deriv loopStrand s).1 = 0 := by
  rw [(hasDerivAt_loopStrand s).deriv]

/-- The annulus framed away from the viewer and the annulus framed towards the viewer have
different figures. -/
theorem loopBack_figure_ne (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    (loopBack hA hB X ε : Diagram A B).figure ≠ (loop hA hB X ε : Diagram A B).figure := by
  intro h
  have h1 : (loopStrand 0, (1 * outward ε) • deriv loopStrand 0,
      (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (0 : ℝ) • deriv loopStrand 0, X) ∈
      (loop hA hB X ε : Diagram A B).figure.1 :=
    (mem_figure_loop hA hB X ε _).2 ⟨0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [← h] at h1
  obtain ⟨s, -, a, -, b, hb, c, e⟩ := (mem_figure_loopBack hA hB X ε _).1 h1
  have e1 := congrArg (fun z => z.2.2.1.1) e
  simp only [Prod.fst_add, Prod.smul_fst, deriv_loopStrand_fst, smul_eq_mul, mul_one, mul_zero,
    add_zero, mul_neg] at e1
  linarith

/-- The annulus with its two directions has two different figures. -/
theorem loop_figure_ne_of_dir (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) :
    (loop hA hB X true : Diagram A B).figure ≠ (loop hA hB X false : Diagram A B).figure := by
  intro h
  have h1 : (loopStrand 0, (1 * outward true) • deriv loopStrand 0,
      (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (0 : ℝ) • deriv loopStrand 0, X) ∈
      (loop hA hB X true : Diagram A B).figure.1 :=
    (mem_figure_loop hA hB X true _).2 ⟨0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [h] at h1
  obtain ⟨s, hs, a, ha, b, -, c, e⟩ := (mem_figure_loop hA hB X false _).1 h1
  have e0 : loopStrand 0 = loopStrand s := congrArg (fun z => z.1) e
  have e1 : (1 * outward true) • deriv loopStrand 0 = (a * outward false) • deriv loopStrand s :=
    congrArg (fun z => z.2.1) e
  have hd : deriv loopStrand s = deriv loopStrand 0 := by
    rcases loopStrand_eq_iff (by simp) hs e0 with h0 | h0
    · rw [← h0]
    · have hs1 : s = 1 := by
        rw [zero_sub, abs_neg, abs_of_nonneg hs.1] at h0
        exact h0
      rw [hs1, (hasDerivAt_loopStrand 1).deriv, (hasDerivAt_loopStrand 0).deriv]
      simp
  rw [hd, (hasDerivAt_loopStrand 0).deriv] at e1
  have e2 := congrArg (fun z => z.2.2) e1
  simp only [outward, Prod.smul_snd, smul_eq_mul, mul_zero, Real.cos_zero, mul_one, if_true,
    Bool.false_eq_true, if_false, mul_neg] at e2
  nlinarith [Real.pi_pos]

end Diagram

end RibbonGraphB

end

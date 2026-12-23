/-
An explicit ribbon diagram: a vertical ribbon whose framing makes one full turn.
-/
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A vertical ribbon twisted by a full turn

The diagram `RibbonGraphB.Diagram.fullTwist` is the vertical ribbon over the centre of the square
whose framing vector makes one full turn about the ribbon between the heights `4 / 9` and
`5 / 9`. It has the points, the tangent vectors and the colour of the vertical ribbon with
constant framing, and differs from it only in the framing.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The angle of the framing of the twisted ribbon: it grows from `0` to a full turn between
the heights `4 / 9` and `5 / 9`. -/
def twistAngle (s : ℝ) : ℝ :=
  2 * Real.pi * smoothStep (4 / 9) (5 / 9) s

/-- The framing of the twisted ribbon: the horizontal unit vector at the angle `twistAngle`,
measured from the first coordinate direction towards the second. -/
def twistFraming (s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (twistAngle s), Real.sin (twistAngle s), 0)

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul (contDiff_smoothStep _ _)

theorem contDiff_twistFraming : ContDiff ℝ ∞ twistFraming :=
  (Real.contDiff_cos.comp contDiff_twistAngle).prodMk
    ((Real.contDiff_sin.comp contDiff_twistAngle).prodMk contDiff_const)

/-- Below the height `4 / 9` the framing of the twisted ribbon is the first coordinate
direction. -/
theorem twistFraming_of_le {s : ℝ} (h : s ≤ 4 / 9) : twistFraming s = (1, 0, 0) := by
  simp [twistFraming, twistAngle, smoothStep_of_le (by norm_num : (4 / 9 : ℝ) < 5 / 9) h]

/-- Above the height `5 / 9` the framing of the twisted ribbon is the first coordinate
direction again. -/
theorem twistFraming_of_ge {s : ℝ} (h : 5 / 9 ≤ s) : twistFraming s = (1, 0, 0) := by
  simp [twistFraming, twistAngle, smoothStep_of_ge (by norm_num : (4 / 9 : ℝ) < 5 / 9) h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The vertical ribbon over the centre of the square, coloured by `X` and directed upwards
exactly when `ε = true`, whose framing starts and ends at the first coordinate direction and
makes one full turn in between, from the first coordinate direction towards the second. -/
def fullTwist (X : C) (ε : Bool) :
    Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε) where
  graph := strandGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => vsegment (1 / 2, 1 / 2) 0 1
  framing := fun _ => twistFraming
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    have ha' : a = ((1 / 2, 1 / 2), (1, 0), X, ε) := by cases top <;> exact ha
    subst ha'
    refine ⟨((0 : Fin 1), top), strandGraph_isFree ε _, ?_⟩
    show vsegment (1 / 2, 1 / 2) 0 1 (level top) = _
    rw [vsegment_level]
    cases top <;> rfl
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_vsegment _ 0 1
  framing_contDiff := fun _ => contDiff_twistFraming
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    rw [deriv_vsegment]
    refine linearIndependent_vertical (v := (Real.cos (twistAngle s), Real.sin (twistAngle s)))
      (fun h => ?_) (by norm_num)
    have h1 := Real.cos_sq_add_sin_sq (twistAngle s)
    rw [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at h1
    norm_num at h1
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    exact ⟨Subsingleton.elim (α := Fin 1) r r', Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs h
    have h0 : s ≠ 0 := h false (strandGraph_isFree ε _)
    have h1 : s ≠ 1 := h true (strandGraph_isFree ε _)
    exact vsegment_mem_openCube half_mem_openSquare (by simp) (by simp) (by norm_num)
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    refine ⟨e, ((1 / 2, 1 / 2), (1, 0), X, ε), by cases e <;> rfl, rfl, ?_, ?_⟩
    · cases e <;> cases ε <;> rfl
    · refine ⟨?_, ?_, ?_⟩
      · show vsegment (1 / 2, 1 / 2) 0 1 (level e) = _
        rw [vsegment_level]
        cases e <;> rfl
      · show twistFraming (level e) = _
        cases e
        · exact twistFraming_of_le (by norm_num [level])
        · exact twistFraming_of_ge (by norm_num [level])
      · show ∀ᶠ s in 𝓝[Icc 0 1] (level e), (vsegment (1 / 2, 1 / 2) 0 1 s).1 = _ ∧
          (vsegment (1 / 2, 1 / 2) 0 1 s).2.1 = _ ∧ twistFraming s = twistFraming (level e)
        cases e
        · have h : Iio (4 / 9 : ℝ) ∈ 𝓝[Icc 0 1] (level false) :=
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num [level]))
          filter_upwards [h] with s hs
          exact ⟨rfl, rfl, by
            rw [twistFraming_of_le (le_of_lt hs), twistFraming_of_le (by norm_num [level])]⟩
        · have h : Ioi (5 / 9 : ℝ) ∈ 𝓝[Icc 0 1] (level true) :=
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num [level]))
          filter_upwards [h] with s hs
          exact ⟨rfl, rfl, by
            rw [twistFraming_of_ge (le_of_lt hs), twistFraming_of_ge (by norm_num [level])]⟩

/-- The figure of the ribbon twisted by a full turn: the points of the vertical segment over the
centre, with vertical tangent vectors along the direction of the ribbon and, as framing vectors,
the positive multiples of the turning horizontal unit vector, up to vertical vectors. -/
theorem mem_fullTwist_figure (X : C) (ε : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (fullTwist X ε).figure.1 ↔ ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      z = ((1 / 2, 1 / 2, s), (0, 0, a * outward ε),
        (b * Real.cos (twistAngle s), b * Real.sin (twistAngle s), e), X) := by
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
    show (vsegment (1 / 2, 1 / 2) 0 1 s, (a * outward ε) • deriv (vsegment (1 / 2, 1 / 2) 0 1) s,
      b • twistFraming s + c • deriv (vsegment (1 / 2, 1 / 2) 0 1) s, X) = _
    rw [deriv_vsegment]
    simp [vsegment, twistFraming]
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨(0 : Fin 1), s, hs, a, ha, b, hb, e, ?_⟩
    show _ = (vsegment (1 / 2, 1 / 2) 0 1 s,
      (a * outward ε) • deriv (vsegment (1 / 2, 1 / 2) 0 1) s,
      b • twistFraming s + e • deriv (vsegment (1 / 2, 1 / 2) 0 1) s, X)
    rw [deriv_vsegment]
    simp [vsegment, twistFraming]

/-- The ribbon twisted by a full turn has no coupons. -/
theorem fullTwist_figure_snd (X : C) (ε : Bool) : (fullTwist X ε).figure.2 = ∅ := by
  ext w
  simp only [figure, couponFigure, mem_range, mem_empty_iff_false, iff_false]
  rintro ⟨c, -⟩
  exact c.elim0

/-- The ribbon twisted by a full turn has the points, the tangent vectors and the colour of the
vertical ribbon over the centre of the square: the two differ only in the framing. -/
theorem image_fullTwist_figure (X : C) (ε : Bool) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (z.1, z.2.1, z.2.2.2)) ''
        (fullTwist X ε).figure.1 =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (z.1, z.2.1, z.2.2.2)) ''
        (vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).figure.1 := by
  rw [vertical_figure]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, a, ha, b, hb, e, rfl⟩ := (mem_fullTwist_figure X ε z).1 hz
    exact ⟨_, ⟨s, hs, a, ha, 1, one_pos, 0, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨_, (mem_fullTwist_figure X ε _).2 ⟨t, ht, x, hx, 1, one_pos, 0, rfl⟩, rfl⟩

end Diagram

end RibbonGraphB

end

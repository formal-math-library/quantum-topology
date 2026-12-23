/-
The framed tangle of a ribbon diagram without coupons between centred boundaries.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Param

/-!
# The framed tangle of a diagram without coupons

A ribbon diagram without coupons whose bottom and top are centred is a framed tangle in the box
of width and height `1`, after the rotation `RibbonGraphB.toBox`: the ribbons that are not annuli
are the arcs, the annuli are the closed curves, each run against its direction, and the framing
vectors are rotated.

## Main definitions

* `RibbonGraphB.Diagram.course`, `RibbonGraphB.Diagram.courseFrame`: a ribbon run in its
  direction and rotated into the box, with its framing.
* `RibbonGraphB.numArcs`, `RibbonGraphB.numCircles`: the numbers of ribbons of a ribbon graph
  that are not annuli and of annuli.
* `RibbonGraphB.Diagram.tangleVia`, `RibbonGraphB.Diagram.tangle`: the framed tangle of a
  diagram without coupons between centred boundaries, for a numbering of its ribbons and for the
  standard numbering.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The number of ribbons of a ribbon graph that are not annuli. -/
def numArcs (Γ : RibbonGraphB) : ℕ :=
  Fintype.card {r : Fin Γ.ribbons // Γ.annular r = false}

/-- The number of annuli of a ribbon graph. -/
def numCircles (Γ : RibbonGraphB) : ℕ :=
  Fintype.card {r : Fin Γ.ribbons // Γ.annular r = true}

/-- The standard numbering of the ribbons of a ribbon graph that are not annuli. -/
def arcEquiv (Γ : RibbonGraphB) : Fin Γ.numArcs ≃ {r : Fin Γ.ribbons // Γ.annular r = false} :=
  (Fintype.equivFin _).symm

/-- The standard numbering of the annuli of a ribbon graph. -/
def circleEquiv (Γ : RibbonGraphB) :
    Fin Γ.numCircles ≃ {r : Fin Γ.ribbons // Γ.annular r = true} :=
  (Fintype.equivFin _).symm

namespace Diagram

variable {A B : Boundary C}

/-- The ribbon `r` of a diagram, run against its direction and rotated into the box of tangles.
A ribbon of direction `+` is run from its top base to its bottom base, so downwards where it
ends on a face of the cube: a tangle is directed downwards at a point of the sign `true`. -/
def course (D : Diagram A B) (r : Fin D.graph.ribbons) (t : ℝ) : ℝ × ℝ × ℝ :=
  toBox (D.strand r (dirParam (!D.graph.dir r) t))

/-- The framing vectors of the ribbon `r` along `D.course r`, rotated. -/
def courseFrame (D : Diagram A B) (r : Fin D.graph.ribbons) (t : ℝ) : ℝ × ℝ × ℝ :=
  toBoxL (D.framing r (dirParam (!D.graph.dir r) t))

/-- A ribbon run against its direction and rotated is a smooth curve. -/
theorem contDiff_course (D : Diagram A B) (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (D.course r) :=
  contDiff_toBox.comp ((D.strand_contDiff r).comp (contDiff_dirParam _))

/-- The rotated framing of a ribbon run against its direction is smooth. -/
theorem contDiff_courseFrame (D : Diagram A B) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (D.courseFrame r) :=
  toBoxL.contDiff.comp ((D.framing_contDiff r).comp (contDiff_dirParam _))

/-- The velocity of a ribbon run against its direction. -/
theorem deriv_course (D : Diagram A B) (r : Fin D.graph.ribbons) (t : ℝ) :
    deriv (D.course r) t =
      outward (!D.graph.dir r) • toBoxL (deriv (D.strand r) (dirParam (!D.graph.dir r) t)) :=
  deriv_toBox_comp_dirParam ((D.strand_contDiff r).differentiable (by simp)) _ t

/-- The velocity of a ribbon run against its direction does not vanish. -/
theorem deriv_course_ne_zero (D : Diagram A B) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : deriv (D.course r) t ≠ 0 := by
  rw [deriv_course]
  intro h
  rcases smul_eq_zero.1 h with h | h
  · exact outward_ne_zero _ h
  · exact D.deriv_strand_ne_zero r (dirParam_mem_Icc ht)
      (toBoxL_injective (h.trans (map_zero toBoxL).symm))

/-- The rotated framing vector is not a multiple of the velocity of the run ribbon. -/
theorem courseFrame_ne_smul (D : Diagram A B) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) : D.courseFrame r t ≠ c • deriv (D.course r) t := by
  rw [deriv_course, smul_smul, ← map_smul]
  intro h
  exact D.framing_ne_smul_deriv r (dirParam_mem_Icc ht) _ (toBoxL_injective h)

/-- An annulus run against its direction has every integer as a period. -/
theorem course_add_intCast (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (t : ℝ) (n : ℤ) : D.course r (t + n) = D.course r t := by
  simp only [course]
  rw [dirParam_add_intCast, D.strand_add_intCast hr]

/-- The rotated framing of an annulus run against its direction has every integer as a period. -/
theorem courseFrame_add_intCast (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (t : ℝ) (n : ℤ) :
    D.courseFrame r (t + n) = D.courseFrame r t := by
  simp only [courseFrame]
  rw [dirParam_add_intCast, D.framing_add_intCast hr]

/-- An annulus run against its direction has period `1`. -/
theorem course_periodic (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : Function.Periodic (D.course r) 1 := fun t => by
  simpa using D.course_add_intCast hr t 1

/-- The rotated framing of an annulus run against its direction has period `1`. -/
theorem courseFrame_periodic (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : Function.Periodic (D.courseFrame r) 1 := fun t => by
  simpa using D.courseFrame_add_intCast hr t 1

/-- Two points of run ribbons at parameters of `[0, 1]` agree only for the same ribbon, and then
at the same parameter or at the two ends of an annulus. -/
theorem course_injective (D : Diagram A B) {r r' : Fin D.graph.ribbons} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : D.course r t = D.course r' t') :
    r = r' ∧ (t = t' ∨ D.graph.annular r = true ∧ |t - t'| = 1) := by
  obtain ⟨rfl, h2⟩ := D.strand_injective r r' _ _ (dirParam_mem_Icc ht) (dirParam_mem_Icc ht')
    (toBox_injective h)
  refine ⟨rfl, ?_⟩
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact Or.inl (dirParam_injective _ h2)
  · exact Or.inr ⟨h2, by rwa [abs_dirParam_sub] at h3⟩

/-- The points of a ribbon that is not an annulus, away from its ends, lie in the open box; so
do all points of an annulus. -/
theorem course_mem_openBox (D : Diagram A B) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : t ∈ Ioo (0 : ℝ) 1 ∨ D.graph.annular r = true) :
    D.course r t ∈ TangleB.openBox 1 1 := by
  refine toBox_mem_openBox (D.strand_mem_openCube r _ (dirParam_mem_Icc ht) fun e he => ?_)
  rcases h with h | h
  · have h1 := dirParam_mem_Ioo (d := !D.graph.dir r) h
    intro h2
    rw [h2] at h1
    cases e
    · exact lt_irrefl _ h1.1
    · exact lt_irrefl _ h1.2
  · rw [he.1] at h
    exact absurd h (by simp)

/-- An end of a ribbon that is not an annulus, in a diagram without coupons between centred
boundaries: the end lies on the centre line of the bottom or of the top face, and the framing
vector there is the first coordinate direction. -/
theorem exists_free_end_of_isCentred (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) (e : Bool) :
    ∃ (top : Bool) (y : ℝ), y ∈ Ioo (0 : ℝ) 1 ∧ D.strand r (level e) = (1 / 2, y, level top) ∧
      D.framing r (level e) = (1, 0, 0) := by
  obtain ⟨top, a, ha, -, -, h1, h2, -⟩ := D.free_end (r, e) (D.isFree_of_coupons_eq_zero h0 hr e)
  have hc : a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
    cases top
    · exact hA a ha
    · exact hB a ha
  have hsq : a.1 ∈ openSquare := by
    cases top
    · exact A.mem_openSquare a ha
    · exact B.mem_openSquare a ha
  refine ⟨top, a.1.2, hsq.2, ?_, ?_⟩
  · rw [h1, hc.1]
  · rw [h2, hc.2]

/-- The framed tangle of a ribbon diagram without coupons whose bottom and top are centred, in
the box of width and height `1`, for a numbering `ea` of the ribbons that are not annuli and a
numbering `ec` of the annuli: the former are its arcs and the latter its closed curves, each run
against its direction and rotated by `RibbonGraphB.toBox`, with the rotated framing vectors. -/
def tangleVia (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)
    {n c : ℕ} (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true}) :
    FramedTangleB n c where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc i := D.course (ea i).1
  circle j := D.course (ec j).1
  arc_contDiff i := D.contDiff_course _
  circle_contDiff j := D.contDiff_course _
  circle_periodic j := D.course_periodic (ec j).2
  arc_deriv_ne_zero i t ht := D.deriv_course_ne_zero _ ht
  circle_deriv_ne_zero j t := by
    obtain ⟨m, hm⟩ := exists_fract_eq t
    have h := D.deriv_course_ne_zero (ec j).1 (Ico_subset_Icc_self hm)
    rwa [TangleB.deriv_add_intCast_of_periodic (D.course_periodic (ec j).2)] at h
  arc_injective i i' t ht t' ht' h := by
    obtain ⟨h1, h2⟩ := D.course_injective ht ht' h
    refine ⟨ea.injective (Subtype.ext h1), ?_⟩
    rcases h2 with h2 | ⟨h2, -⟩
    · exact h2
    · rw [(ea i).2] at h2
      exact absurd h2 (by simp)
  circle_injective j j' t ht t' ht' h := by
    obtain ⟨h1, h2⟩ := D.course_injective (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht') h
    refine ⟨ec.injective (Subtype.ext h1), ?_⟩
    rcases h2 with h2 | ⟨-, h2⟩
    · exact h2
    · exfalso
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h2 with h3 | h3
      · linarith [ht.2, ht'.1]
      · linarith [ht.1, ht'.2]
  arc_ne_circle i j t ht t' h := by
    obtain ⟨m, hm⟩ := exists_fract_eq t'
    rw [← D.course_add_intCast (ec j).2 t' m] at h
    obtain ⟨h1, -⟩ := D.course_injective ht (Ico_subset_Icc_self hm) h
    have h2 := (ea i).2
    rw [h1, (ec j).2] at h2
    exact absurd h2 (by simp)
  arc_mem_openBox i t ht := D.course_mem_openBox _ (Ioo_subset_Icc_self ht) (Or.inl ht)
  circle_mem_openBox j t := by
    obtain ⟨m, hm⟩ := exists_fract_eq t
    rw [← D.course_add_intCast (ec j).2 t m]
    exact D.course_mem_openBox _ (Ico_subset_Icc_self hm) (Or.inr (ec j).2)
  arc_zero_mem i := by
    obtain ⟨top, y, hy, h1, -⟩ := D.exists_free_end_of_isCentred h0 hA hB (ea i).2 (D.graph.dir (ea i).1)
    show toBox (D.strand _ (dirParam _ 0)) ∈ _
    rw [dirParam_zero, Bool.not_not, h1]
    exact toBox_mem_endLines hy top
  arc_one_mem i := by
    obtain ⟨top, y, hy, h1, -⟩ := D.exists_free_end_of_isCentred h0 hA hB (ea i).2 (!D.graph.dir (ea i).1)
    show toBox (D.strand _ (dirParam _ 1)) ∈ _
    rw [dirParam_one, h1]
    exact toBox_mem_endLines hy top
  arcFrame i := D.courseFrame (ea i).1
  circleFrame j := D.courseFrame (ec j).1
  arcFrame_not_tangent i t ht c := D.courseFrame_ne_smul _ ht c
  arcFrame_zero i := by
    obtain ⟨top, y, hy, -, h2⟩ := D.exists_free_end_of_isCentred h0 hA hB (ea i).2 (D.graph.dir (ea i).1)
    show toBoxL (D.framing _ (dirParam _ 0)) = _
    rw [dirParam_zero, Bool.not_not, h2]
    simp
  arcFrame_one i := by
    obtain ⟨top, y, hy, -, h2⟩ := D.exists_free_end_of_isCentred h0 hA hB (ea i).2 (!D.graph.dir (ea i).1)
    show toBoxL (D.framing _ (dirParam _ 1)) = _
    rw [dirParam_one, h2]
    simp
  arcFrame_contDiff i := D.contDiff_courseFrame _
  circleFrame_not_tangent j t c := by
    obtain ⟨m, hm⟩ := exists_fract_eq t
    have h := D.courseFrame_ne_smul (ec j).1 (Ico_subset_Icc_self hm) c
    rwa [TangleB.deriv_add_intCast_of_periodic (D.course_periodic (ec j).2),
      D.courseFrame_add_intCast (ec j).2] at h
  circleFrame_periodic j := D.courseFrame_periodic (ec j).2
  circleFrame_contDiff j := D.contDiff_courseFrame _

/-- The framed tangle of a ribbon diagram without coupons whose bottom and top are centred, with
the standard numbering of its ribbons: `RibbonGraphB.Diagram.tangleVia` for
`RibbonGraphB.arcEquiv` and `RibbonGraphB.circleEquiv`. -/
def tangle (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    FramedTangleB D.graph.numArcs D.graph.numCircles :=
  D.tangleVia h0 hA hB D.graph.arcEquiv D.graph.circleEquiv

end Diagram

end RibbonGraphB

end

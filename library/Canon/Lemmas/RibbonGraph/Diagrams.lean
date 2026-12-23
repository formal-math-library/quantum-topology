/-
Explicit coloured ribbon diagrams over the square: the empty diagram, a vertical ribbon, a
coupon without ribbons, and the diagram of a morphism.
-/
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.RibbonGraph.Witness

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The image of a figure under the identity map of space is the figure itself. -/
theorem Figure.map_id {C : Type u} [Category.{v} C] (T : Figure C) : Figure.map id T = T := by
  refine Prod.ext ?_ ?_
  · simp [Figure.map]
  · simp [Figure.map]

/-- A vertical segment with a constant horizontal framing ends vertically on a face of the cube
when its end is at the height of that face. -/
theorem isVerticalEnd_vsegment (p v : ℝ × ℝ) (t₀ t₁ : ℝ) (e top : Bool)
    (h : (if e then t₁ else t₀) = level top) :
    IsVerticalEnd (vsegment p t₀ t₁) (fun _ => (v.1, v.2, 0)) e top p v := by
  refine ⟨?_, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
  rw [vsegment_level, h]

/-- A vertical segment with framing towards the viewer is attached to a base of a flat rectangle
when it ends at a point of that base and lies on the outer side of it. -/
theorem isLegAt_vsegment_flatPlaque (p : ℝ × ℝ) (t₀ t₁ : ℝ) (o : ℝ × ℝ × ℝ) {w h : ℝ}
    (hw : 0 < w) (hh : 0 < h) (e top : Bool) (x : ℝ) (h1 : p.1 = o.1) (h2 : p.2 = o.2.1 + w * x)
    (h3 : (if e then t₁ else t₀) = o.2.2 + h * level top)
    (h4 : 0 < outward top * outward e * (t₀ - t₁)) :
    IsLegAt (vsegment p t₀ t₁) (fun _ => (1, 0, 0)) (flatPlaque o w h) e top x := by
  refine ⟨vsegment_level_eq_flatPlaque p t₀ t₁ o w h e top x h1 h2 h3,
    vsegment_leaves_flatPlaque p t₀ t₁ o w hh e top x h4, ?_⟩
  rw [det3_fderiv_flatPlaque]
  simpa using mul_pos hw hh

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The diagram with no ribbon and no coupon, between two boundaries without points. -/
def void {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) : Diagram A B where
  graph := emptyGraph
  colouring := ⟨fun r => r.elim0, fun c => c.elim0⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun r => r.elim0
  framing_contDiff := fun r => r.elim0
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun r => r.elim0
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := fun c => c.elim0
  strand_plaque := fun r => r.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun r => r.elim0
  plaque_mem_openCube := fun c => c.elim0
  free_end := fun b => b.1.elim0

/-- The figure of the diagram with no ribbon and no coupon is empty. -/
theorem void_figure {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) :
    (void hA hB : Diagram A B).figure = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, strandFigure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact r.elim0
  · ext z
    simp only [figure, couponFigure, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- The diagram of one vertical ribbon over the point `p` of the square, framed by `v`, coloured
by `X`, and directed upwards exactly when `ε = true`. -/
def vertical (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool) :
    Diagram (Boundary.single p hp v hv X ε) (Boundary.single p hp v hv X ε) where
  graph := strandGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => vsegment p 0 1
  framing := fun _ _ => (v.1, v.2, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    have ha' : a = (p, v, X, ε) := by cases top <;> exact ha
    subst ha'
    refine ⟨((0 : Fin 1), top), strandGraph_isFree ε _, ?_⟩
    show vsegment p 0 1 (level top) = _
    rw [vsegment_level]
    cases top <;> rfl
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_vsegment p 0 1
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    rw [deriv_vsegment]
    exact linearIndependent_vertical hv (by norm_num)
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    exact ⟨Subsingleton.elim (α := Fin 1) r r', Or.inl (vsegment_injective p (by norm_num) h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs h
    have h0 : s ≠ 0 := h false (strandGraph_isFree ε _)
    have h1 : s ≠ 1 := h true (strandGraph_isFree ε _)
    exact vsegment_mem_openCube hp (by simp) (by simp) (by norm_num)
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    refine ⟨e, (p, v, X, ε), by cases e <;> rfl, rfl, ?_, ?_⟩
    · cases e <;> cases ε <;> rfl
    · exact isVerticalEnd_vsegment p v 0 1 e e (by cases e <;> rfl)

/-- The figure of a vertical ribbon: the points of the vertical segment, with the positive
multiples of the vertical direction taken along the direction of the ribbon as tangent vectors,
and the positive multiples of the framing vector, up to vertical vectors, as framing vectors. -/
theorem vertical_figure (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) :
    (vertical p hp v hv X ε).figure =
      ({z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ((p.1, p.2, t), (0, 0, x * outward ε), (y * v.1, y * v.2, w), X)}, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
      show (vsegment p 0 1 s, (a * outward ε) • deriv (vsegment p 0 1) s,
        b • ((v.1, v.2, (0 : ℝ)) : ℝ × ℝ × ℝ) + c • deriv (vsegment p 0 1) s, X) = _
      rw [deriv_vsegment]
      simp [vsegment]
    · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨(0 : Fin 1), t, ht, x, hx, y, hy, w, ?_⟩
      show _ = (vsegment p 0 1 t, (x * outward ε) • deriv (vsegment p 0 1) t,
        y • ((v.1, v.2, (0 : ℝ)) : ℝ × ℝ × ℝ) + w • deriv (vsegment p 0 1) t, X)
      rw [deriv_vsegment]
      simp [vsegment]
  · ext z
    simp only [figure, couponFigure, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- The rectangle used for the coupon of the explicit diagrams: it lies in the plane of first
coordinate `1 / 2`, facing the viewer, between the second coordinates `1 / 4` and `3 / 4` and
between the heights `1 / 3` and `2 / 3`. -/
def midPlaque : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 3)

theorem midPlaque_apply (q : ℝ × ℝ) :
    midPlaque q = (1 / 2, 1 / 4 + 1 / 2 * q.1, 1 / 3 + 1 / 3 * q.2) :=
  rfl

theorem midPlaque_upward (q : ℝ × ℝ) : 0 < (fderiv ℝ midPlaque q (0, 1)).2.2 := by
  rw [midPlaque, fderiv_flatPlaque]
  norm_num

theorem midPlaque_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) : midPlaque q ∈ openCube := by
  refine flatPlaque_mem_openCube ?_ ?_ hq
  · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    norm_num
  · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    norm_num

/-- The diagram of one coupon without ribbons, coloured by an endomorphism `f` of the unit
object, between two boundaries without points. -/
def floating {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    Diagram A B where
  graph := couponGraph
  colouring := ⟨fun r => r.elim0, fun _ => f⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun _ => midPlaque
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := fun _ q _ => midPlaque_upward q
  strand_contDiff := fun r => r.elim0
  framing_contDiff := fun r => r.elim0
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := fun r => r.elim0
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := fun r => r.elim0
  legs_attached := fun _ _ =>
    ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp [couponGraph]⟩
  strand_mem_openCube := fun r => r.elim0
  plaque_mem_openCube := fun _ _ hq => midPlaque_mem_openCube hq
  free_end := fun b => b.1.elim0

/-- The diagram of one coupon without ribbons, coloured by an endomorphism `f` of the unit
object, between two boundaries without points: the coupon is the flat rectangle of width
`1 / 2` and height `1 / 3` with lower left corner `o`. -/
def floatingAt {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (o : ℝ × ℝ × ℝ)
    (ho : o ∈ openCube) (ho' : (o.1, o.2.1 + 1 / 2, o.2.2 + 1 / 3) ∈ openCube)
    (f : 𝟙_ C ⟶ 𝟙_ C) : Diagram A B where
  graph := couponGraph
  colouring := ⟨fun r => r.elim0, fun _ => f⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun _ => flatPlaque o (1 / 2) (1 / 3)
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := by
    intro _ q _
    rw [fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun r => r.elim0
  framing_contDiff := fun r => r.elim0
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := fun r => r.elim0
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := fun r => r.elim0
  legs_attached := fun _ _ =>
    ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp⟩
  strand_mem_openCube := fun r => r.elim0
  plaque_mem_openCube := fun _ _ hq => flatPlaque_mem_openCube ho ho' hq
  free_end := fun b => b.1.elim0

/-- The figure of a coupon without ribbons: no point of a ribbon, and the one coloured
rectangle. -/
theorem floatingAt_figure {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (o : ℝ × ℝ × ℝ)
    (ho : o ∈ openCube) (ho' : (o.1, o.2.1 + 1 / 2, o.2.2 + 1 / 3) ∈ openCube)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    (floatingAt hA hB o ho ho' f : Diagram A B).figure =
      (∅, {(unitSquare.domRestrict (flatPlaque o (1 / 2) (1 / 3)), Arrow.mk f)}) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, strandFigure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact r.elim0
  · show range (fun _ : Fin 1 => (unitSquare.domRestrict (flatPlaque o (1 / 2) (1 / 3)),
      Arrow.mk f)) = _
    rw [range_const]

/-- The diagram of one coupon without ribbons, coloured by an endomorphism `f` of the unit
object, between two boundaries without points: the coupon is the flat rectangle of width `w`
and height `h` with lower left corner `o`. -/
def floatingRect {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (o : ℝ × ℝ × ℝ) (w h : ℝ)
    (hw : 0 < w) (hh : 0 < h) (ho : o ∈ openCube) (ho' : (o.1, o.2.1 + w, o.2.2 + h) ∈ openCube)
    (f : 𝟙_ C ⟶ 𝟙_ C) : Diagram A B where
  graph := couponGraph
  colouring := ⟨fun r => r.elim0, fun _ => f⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun _ => flatPlaque o w h
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := by
    intro _ q _
    rw [fderiv_flatPlaque]
    simpa using hh
  strand_contDiff := fun r => r.elim0
  framing_contDiff := fun r => r.elim0
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := fun r => r.elim0
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ hw.ne' hh.ne' q
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := fun c c' q q' _ _ e =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ hw.ne' hh.ne' e⟩
  strand_plaque := fun r => r.elim0
  legs_attached := fun _ _ =>
    ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp⟩
  strand_mem_openCube := fun r => r.elim0
  plaque_mem_openCube := fun _ _ hq => flatPlaque_mem_openCube ho ho' hq
  free_end := fun b => b.1.elim0

/-- The figure of a coupon without ribbons of any width and height: no point of a ribbon, and
the one coloured rectangle. -/
theorem floatingRect_figure {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (o : ℝ × ℝ × ℝ)
    (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (ho : o ∈ openCube)
    (ho' : (o.1, o.2.1 + w, o.2.2 + h) ∈ openCube) (f : 𝟙_ C ⟶ 𝟙_ C) :
    (floatingRect hA hB o w h hw hh ho ho' f : Diagram A B).figure =
      (∅, {(unitSquare.domRestrict (flatPlaque o w h), Arrow.mk f)}) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, strandFigure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact r.elim0
  · show range (fun _ : Fin 1 => (unitSquare.domRestrict (flatPlaque o w h), Arrow.mk f)) = _
    rw [range_const]

/-- The figure of the coupon in its standard place. -/
theorem floating_figure {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    (floating hA hB f : Diagram A B).figure =
      (∅, {(unitSquare.domRestrict midPlaque, Arrow.mk f)}) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, strandFigure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact r.elim0
  · show range (fun _ : Fin 1 => (unitSquare.domRestrict midPlaque, Arrow.mk f)) = _
    rw [range_const]

/-- The two ribbons of the diagram of a morphism: the vertical segments over the centre of the
square from the bottom face to the height `1 / 3` and from the height `2 / 3` to the top
face. -/
def legStrand (r : Fin 2) : ℝ → ℝ × ℝ × ℝ :=
  if r = 0 then vsegment (1 / 2, 1 / 2) 0 (1 / 3) else vsegment (1 / 2, 1 / 2) (2 / 3) 1

theorem legStrand_zero : legStrand 0 = vsegment (1 / 2, 1 / 2) 0 (1 / 3) :=
  rfl

theorem legStrand_one : legStrand 1 = vsegment (1 / 2, 1 / 2) (2 / 3) 1 :=
  rfl

theorem legStrand_zero_apply (s : ℝ) : legStrand 0 s = (1 / 2, 1 / 2, 1 / 3 * s) := by
  simp [legStrand_zero, vsegment]

theorem legStrand_one_apply (s : ℝ) : legStrand 1 s = (1 / 2, 1 / 2, 2 / 3 + 1 / 3 * s) := by
  simp only [legStrand_one, vsegment, Prod.mk.injEq, true_and]
  ring

theorem elementaryGraph_legs (c : Fin 1) (top : Bool) :
    elementaryGraph.legs c top = if top then [((1 : Fin 2), false)] else [((0 : Fin 2), true)] :=
  rfl

theorem elementaryGraph_isFree_iff (b : Fin 2 × Bool) :
    elementaryGraph.IsFree b ↔ b = (0, false) ∨ b = (1, true) := by
  obtain ⟨r, e⟩ := b
  constructor
  · intro h
    have h0 := h.2 (0 : Fin 1) false
    have h1 := h.2 (0 : Fin 1) true
    rw [elementaryGraph_legs] at h0 h1
    fin_cases r <;> cases e <;> simp_all
  · rintro (h | h)
    · rw [h]
      refine ⟨rfl, fun c top => ?_⟩
      rw [elementaryGraph_legs]
      cases top <;> simp
    · rw [h]
      refine ⟨rfl, fun c top => ?_⟩
      rw [elementaryGraph_legs]
      cases top <;> simp

/-- The diagram of a morphism `f : X ⟶ Y`: one coupon coloured by `f`, one ribbon of colour `X`
and direction `+` from the centre of the bottom face to the bottom base of the coupon, and one
ribbon of colour `Y` and direction `+` from the top base of the coupon to the centre of the top
face. Everything lies in the plane of first coordinate `1 / 2`, and both ribbons are framed by
the first coordinate direction. -/
def elementary {X Y : C} (f : X ⟶ Y) :
    Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Y true) where
  graph := elementaryGraph
  colouring := ⟨![X, Y], fun _ => f⟩
  strand := legStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun _ => midPlaque
  boundary_covered := by
    intro top a ha
    cases top
    · have ha' : a = ((1 / 2, 1 / 2), (1, 0), X, true) := ha
      subst ha'
      refine ⟨((0 : Fin 2), false), (elementaryGraph_isFree_iff _).2 (Or.inl rfl), ?_⟩
      show legStrand 0 (level false) = _
      rw [legStrand_zero_apply]
      simp [level]
    · have ha' : a = ((1 / 2, 1 / 2), (1, 0), Y, true) := ha
      subst ha'
      refine ⟨((1 : Fin 2), true), (elementaryGraph_isFree_iff _).2 (Or.inr rfl), ?_⟩
      show legStrand 1 (level true) = _
      rw [legStrand_one_apply]
      simp only [level, if_true, Prod.mk.injEq, true_and]
      norm_num
  plaque_upward := fun _ q _ => midPlaque_upward q
  strand_contDiff := by
    intro r
    fin_cases r
    · exact contDiff_vsegment _ _ _
    · exact contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := by
    intro r s _
    fin_cases r
    · show LinearIndependent ℝ ![deriv (vsegment (1 / 2, 1 / 2) 0 (1 / 3)) s, _]
      rw [deriv_vsegment]
      exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
    · show LinearIndependent ℝ ![deriv (vsegment (1 / 2, 1 / 2) (2 / 3) 1) s, _]
      rw [deriv_vsegment]
      exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' hs hs' h
    fin_cases r <;> fin_cases r'
    · exact ⟨rfl, Or.inl (vsegment_injective _ (by norm_num) h)⟩
    · exfalso
      have h' : legStrand 0 s = legStrand 1 s' := h
      rw [legStrand_zero_apply, legStrand_one_apply] at h'
      have h3 : 1 / 3 * s = 2 / 3 + 1 / 3 * s' := congrArg (fun z => z.2.2) h'
      linarith [hs.2, hs'.1]
    · exfalso
      have h' : legStrand 1 s = legStrand 0 s' := h
      rw [legStrand_zero_apply, legStrand_one_apply] at h'
      have h3 : 2 / 3 + 1 / 3 * s = 1 / 3 * s' := congrArg (fun z => z.2.2) h'
      linarith [hs.1, hs'.2]
    · exact ⟨rfl, Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := by
    intro r c s q hs hq h
    fin_cases r
    · have h' : legStrand 0 s = midPlaque q := h
      rw [legStrand_zero_apply, midPlaque_apply] at h'
      have h3 : 1 / 3 * s = 1 / 3 + 1 / 3 * q.2 := congrArg (fun z => z.2.2) h'
      refine ⟨true, false, by rw [elementaryGraph_legs]; simp, ?_, ?_⟩
      · simp only [level, if_true]
        linarith [hs.2, hq.2.1]
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.2, hq.2.1]
    · have h' : legStrand 1 s = midPlaque q := h
      rw [legStrand_one_apply, midPlaque_apply] at h'
      have h3 : 2 / 3 + 1 / 3 * s = 1 / 3 + 1 / 3 * q.2 := congrArg (fun z => z.2.2) h'
      refine ⟨false, true, by rw [elementaryGraph_legs]; simp, ?_, ?_⟩
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.1, hq.2.2]
      · simp only [level, if_true]
        linarith [hs.1, hq.2.2]
  legs_attached := by
    intro c top
    refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
    cases top
    · show List.Forall₂ _ [((0 : Fin 2), true)] [(1 / 2 : ℝ)]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) true false _
        (by norm_num) (by norm_num) (by simp [level]) (by simp [outward])
    · show List.Forall₂ _ [((1 : Fin 2), false)] [(1 / 2 : ℝ)]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) false true _
        (by norm_num) (by norm_num) (by simp [level]; norm_num) (by simp [outward]; norm_num)
  strand_mem_openCube := by
    intro r s hs h
    fin_cases r
    · have h0 : s ≠ 0 := h false ((elementaryGraph_isFree_iff _).2 (Or.inl rfl))
      show legStrand 0 s ∈ openCube
      rw [legStrand_zero_apply]
      have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith [hs.2]⟩
    · have h1 : s ≠ 1 := h true ((elementaryGraph_isFree_iff _).2 (Or.inr rfl))
      show legStrand 1 s ∈ openCube
      rw [legStrand_one_apply]
      have hlt : s < 1 := lt_of_le_of_ne hs.2 h1
      simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨by norm_num, by norm_num⟩, by linarith [hs.1], by linarith⟩
  plaque_mem_openCube := fun _ _ hq => midPlaque_mem_openCube hq
  free_end := by
    intro b hb
    rcases (elementaryGraph_isFree_iff b).1 hb with rfl | rfl
    · refine ⟨false, ((1 / 2, 1 / 2), (1, 0), X, true), rfl, rfl, rfl, ?_⟩
      exact isVerticalEnd_vsegment (1 / 2, 1 / 2) (1, 0) 0 (1 / 3) false false rfl
    · refine ⟨true, ((1 / 2, 1 / 2), (1, 0), Y, true), rfl, rfl, rfl, ?_⟩
      exact isVerticalEnd_vsegment (1 / 2, 1 / 2) (1, 0) (2 / 3) 1 true true rfl

end Diagram

end RibbonGraphB

end

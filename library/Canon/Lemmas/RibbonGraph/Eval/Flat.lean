/-
Flat objects of the category of ribbon diagrams over the square: the objects whose points lie at
one depth and are framed towards the viewer, and their slides to the centre line.
-/
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.RibbonGraph.Eval.MoveInto
import Canon.Lemmas.RibbonGraph.Eval.Objects

/-!
# Flat objects and their slides to the centre line

An object of the category of ribbon diagrams over the square is *flat at the depth `x`* when
its points have first coordinate `x` and are framed by the first coordinate direction. The
centred objects are the objects that are flat at the depth `1 / 2`. A flat object slides to a
centred object along the first coordinate, and this slide is natural for the diagrams that lie
in the vertical plane of depth `x`: such a diagram, followed by the slide of its top, is the
slide of its bottom followed by the translate of the diagram in the centre plane.

## Main definitions and results

* `RibbonGraphB.Boundary.IsFlat`: the object is flat at a depth.
* `RibbonGraphB.Boundary.IsFlat.centre`: the centred object with the same second coordinates,
  colours and directions.
* `RibbonGraphB.RibbonCat.centreHom`, `RibbonGraphB.RibbonCat.centreInvHom`: the slide of a
  flat object to its centred object, and back.
* `RibbonGraphB.Diagram.recentre`: a diagram in the vertical plane of depth `x`, translated to
  the centre plane.
* `RibbonGraphB.RibbonCat.stackHom_toHom_centreHom`: the slides to the centre line are natural
  for the diagrams in a vertical plane.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The slab of the square of width `2 x (1 - x)` around the depth `c`: the block
`(s, y) ↦ (c - x (1 - x) + 2 x (1 - x) s, y)`, which carries the centre line `s = 1 / 2` to the
line of depth `c`. -/
def slab (c x : ℝ) : Block :=
  rect (c - x * (1 - x)) (2 * x * (1 - x)) 0 1

/-- The block that carries the slab of the square of width `2 x (1 - x)` around the depth `x`
back to the square: it carries the line of depth `x` to the centre line and divides depths by
`2 x (1 - x)`. -/
def unslab (x : ℝ) : Block :=
  rect (1 / 2 - x / (2 * x * (1 - x))) (1 / (2 * x * (1 - x))) 0 1

/-- The translation of the square along the first coordinate that carries the line of depth
`x` to the centre line. -/
def recentre (x : ℝ) : Block :=
  rect (1 / 2 - x) 1 0 1

/-- The slab around the depth `x` of width `2 x (1 - x)` is a rectangle of the square. -/
theorem isRect_slab_self {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : IsRect (slab x x) := by
  obtain ⟨h0, h1⟩ := hx
  have hw : 0 < x * (1 - x) := mul_pos h0 (by linarith)
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [slab, rect] <;> nlinarith

/-- The slab around the centre line of width `2 x (1 - x)` is a rectangle of the square. -/
theorem isRect_slab_half {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : IsRect (slab (1 / 2) x) := by
  obtain ⟨h0, h1⟩ := hx
  have hw : 0 < x * (1 - x) := mul_pos h0 (by linarith)
  have hw' : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [slab, rect] <;> nlinarith

/-- The slab around the depth `c` after the inverse of the slab around the depth `x` is the
translation from the depth `x` to the depth `c`. -/
theorem slab_comp_unslab {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    (slab c x).comp (unslab x) = rect (c - x) 1 0 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hw : 2 * x * (1 - x) ≠ 0 := by
    have : 0 < x * (1 - x) := mul_pos h0 (by linarith)
    nlinarith
  rw [slab, unslab, comp_rect]
  congr 1
  · field_simp
    ring
  · field_simp
  · ring
  · ring

/-- The inverse of a slab preserves orientation. -/
theorem det_unslab_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < (unslab x).det := by
  obtain ⟨h0, h1⟩ := hx
  have hw : 0 < 2 * x * (1 - x) := by
    have : 0 < x * (1 - x) := mul_pos h0 (by linarith)
    nlinarith
  rw [unslab, det_rect, mul_one]
  positivity

/-- The translation to the centre line preserves orientation. -/
theorem det_recentre_pos (x : ℝ) : 0 < (recentre x).det := by
  rw [recentre, det_rect]
  norm_num

/-- The inverse of the slab around the depth `x` carries the line of depth `x` to the centre
line. -/
theorem app_unslab {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    (unslab x).app (x, y) = (1 / 2, y) := by
  obtain ⟨h0, h1⟩ := hx
  have hw : 2 * x * (1 - x) ≠ 0 := by
    have : 0 < x * (1 - x) := mul_pos h0 (by linarith)
    nlinarith
  rw [unslab, app_rect]
  refine Prod.ext ?_ ?_
  · show 1 / 2 - x / (2 * x * (1 - x)) + 1 / (2 * x * (1 - x)) * x = 1 / 2
    ring
  · show 0 + 1 * y = y
    ring

/-- The translation to the centre line carries the line of depth `x` to the centre line. -/
theorem app_recentre (x y : ℝ) : (recentre x).app (x, y) = (1 / 2, y) := by
  rw [recentre, app_rect]
  refine Prod.ext ?_ ?_
  · show 1 / 2 - x + 1 * x = 1 / 2
    ring
  · show 0 + 1 * y = y
    ring

/-- The translation to the centre line does not change vectors. -/
theorem lin_recentre (x : ℝ) (v : ℝ × ℝ) : (recentre x).lin v = v := by
  rw [recentre, lin_rect, one_mul, one_mul]

/-- The map of space given by a block that carries the line of depth `x` to the centre line
keeps the points of depth `x` of the open cube in the open cube. -/
theorem tube_mem_openCube_of_app {m : Block} {x : ℝ} (hm : ∀ y, m.app (x, y) = (1 / 2, y))
    {p : ℝ × ℝ × ℝ} (hp : p.1 = x) (hc : p ∈ openCube) : tube (fun _ => m) p ∈ openCube := by
  refine ⟨?_, hc.2⟩
  show ((m.app (p.1, p.2.1)).1, (m.app (p.1, p.2.1)).2) ∈ openSquare
  rw [hp, hm]
  exact ⟨⟨by norm_num, by norm_num⟩, hc.1.2⟩

end Block

namespace Boundary

variable {C : Type u} {A : Boundary C} {x : ℝ}

/-- The object is flat at the depth `x`, a number strictly between `0` and `1`: its points have
first coordinate `x` and are framed by the first coordinate direction, which points to the
viewer. -/
def IsFlat (A : Boundary C) (x : ℝ) : Prop :=
  x ∈ Ioo (0 : ℝ) 1 ∧ ∀ a ∈ A.pts, a.1.1 = x ∧ a.2.1 = (1, 0)

/-- An object with a point is flat at one depth at most. -/
theorem IsFlat.eq_of_nonempty {x' : ℝ} (h : A.IsFlat x) (h' : A.IsFlat x')
    (hne : A.pts.Nonempty) : x = x' := by
  obtain ⟨a, ha⟩ := hne
  rw [← (h.2 a ha).1, ← (h'.2 a ha).1]

/-- A point of a flat object moved by the translation to the centre line. -/
theorem IsFlat.movePt_recentre (h : A.IsFlat x) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ A.pts) : movePt (Block.recentre x) a = ((1 / 2, a.1.2), (1, 0), a.2.2) := by
  obtain ⟨h1, h2⟩ := h.2 a ha
  have e : a.1 = (x, a.1.2) := Prod.ext h1 rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show (Block.recentre x).app a.1 = _
    rw [e, Block.app_recentre]
  · show (Block.recentre x).lin a.2.1 = _
    rw [h2, Block.lin_recentre]

/-- The points of a flat object stay in the open square when its depth is moved to the centre
line. -/
theorem IsFlat.app_mem_openSquare (h : A.IsFlat x) {m : Block}
    (hm : ∀ y, m.app (x, y) = (1 / 2, y)) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ A.pts) :
    m.app a.1 ∈ openSquare := by
  have e : a.1 = (x, a.1.2) := Prod.ext (h.2 a ha).1 rfl
  rw [e, hm]
  exact ⟨⟨by norm_num, by norm_num⟩, (A.mem_openSquare a ha).2⟩

/-- The model of a flat object in the square: the object on the centre line whose image in the
slab around the depth of the flat object is that object. -/
def IsFlat.model (h : A.IsFlat x) : Boundary C :=
  A.moveInto (Block.unslab x) (Block.det_unslab_pos h.1)
    (h.app_mem_openSquare (Block.app_unslab h.1))

/-- The centred object of a flat object: its points are the points of the flat object,
translated along the first coordinate to the centre line, with their framings, colours and
directions. -/
def IsFlat.centre (h : A.IsFlat x) : Boundary C :=
  A.moveInto (Block.recentre x) (Block.det_recentre_pos x)
    (h.app_mem_openSquare (Block.app_recentre x))

/-- The centred object of a flat object is centred. -/
theorem IsFlat.isCentred_centre (h : A.IsFlat x) : h.centre.IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  rw [h.movePt_recentre ha]
  exact ⟨rfl, rfl⟩

/-- A flat object is the image of its model in the slab around its depth. -/
theorem IsFlat.pts_eq_iUnion (h : A.IsFlat x) :
    A.pts = ⋃ _ : Fin 1, movePt (Block.slab x x) '' h.model.pts := by
  rw [iUnion_const]
  show A.pts = movePt (Block.slab x x) '' (movePt (Block.unslab x) '' A.pts)
  rw [← image_movePt_comp, Block.slab_comp_unslab h.1, sub_self]
  show A.pts = movePt Block.one '' A.pts
  rw [image_congr fun a _ => movePt_one a, image_id']

/-- The centred object of a flat object is the image of its model in the slab around the centre
line. -/
theorem IsFlat.pts_centre_eq_iUnion (h : A.IsFlat x) :
    h.centre.pts = ⋃ _ : Fin 1, movePt (Block.slab (1 / 2) x) '' h.model.pts := by
  rw [iUnion_const]
  show movePt (Block.recentre x) '' A.pts =
    movePt (Block.slab (1 / 2) x) '' (movePt (Block.unslab x) '' A.pts)
  rw [← image_movePt_comp, Block.slab_comp_unslab h.1]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A block that stretches both coordinates by positive factors keeps the order of points. -/
theorem Before.movePt_rect {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hab : Before a b)
    (a₀ b₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    Before (movePt (Block.rect a₀ w b₀ h) a) (movePt (Block.rect a₀ w b₀ h) b) := by
  simp only [Before, movePt, Block.app_rect] at hab ⊢
  rcases hab with hab | ⟨h1, h2⟩
  · exact Or.inl (by nlinarith)
  · exact Or.inr ⟨by rw [h1], by nlinarith⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the centred object of a flat object, in their order. -/
theorem IsFlat.pointList_centre (h : A.IsFlat x) :
    h.centre.pointList = A.pointList.map (movePt (Block.recentre x)) := by
  refine (eq_pointList _ ?_ fun a => ?_).symm
  · exact A.pairwise_pointList.map _ fun a b hab =>
      hab.movePt_rect _ _ one_pos one_pos
  · rw [List.mem_map]
    constructor
    · rintro ⟨a₀, h₀, rfl⟩
      exact ⟨a₀, A.mem_pointList.1 h₀, rfl⟩
    · rintro ⟨a₀, h₀, rfl⟩
      exact ⟨a₀, A.mem_pointList.2 h₀, rfl⟩

/-- The centred object of a flat object has the list of colours, or duals of colours, of the
flat object. -/
theorem IsFlat.map_ptObj_pointList_centre (h : A.IsFlat x) :
    h.centre.pointList.map ptObj = A.pointList.map ptObj := by
  rw [h.pointList_centre, List.map_map]
  rfl

end Boundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {x : ℝ}

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- **The slide of a flat object to the centre line**: the class of the diagrams of vertical
ribbons over the model of the object, carried along the straight path from the slab around the
depth of the object to the slab of the same width around the centre line. -/
def centreHom (h : A.IsFlat x) : RibbonCat.Hom k A h.centre :=
  slideHom k (fun _ : Fin 1 => h.model) (Block.isStrip_single (Block.isRect_slab_self h.1))
    (Block.isStrip_single (Block.isRect_slab_half h.1)) h.pts_eq_iUnion h.pts_centre_eq_iUnion

/-- The slide of the centred object of a flat object back to the flat object. -/
def centreInvHom (h : A.IsFlat x) : RibbonCat.Hom k h.centre A :=
  slideHom k (fun _ : Fin 1 => h.model) (Block.isStrip_single (Block.isRect_slab_half h.1))
    (Block.isStrip_single (Block.isRect_slab_self h.1)) h.pts_centre_eq_iUnion h.pts_eq_iUnion

/-- The slide to the centre line followed by the slide back is the identity. -/
theorem stackHom_centreHom_centreInvHom (h : A.IsFlat x) :
    stackHom k (centreHom k h) (centreInvHom k h) = idHom k A :=
  (stackHom_slideHom k _ _ _ _ _ _).trans (slideHom_self k _ _)

/-- The slide back from the centre line followed by the slide to it is the identity. -/
theorem stackHom_centreInvHom_centreHom (h : A.IsFlat x) :
    stackHom k (centreInvHom k h) (centreHom k h) = idHom k h.centre :=
  (stackHom_slideHom k _ _ _ _ _ _).trans (slideHom_self k _ _)

end RibbonCat

namespace Diagram

/-- A diagram that lies in the vertical plane of depth `x`, between two objects that are flat at
this depth, translated along the first coordinate to the centre plane: a diagram between the
centred objects of its bottom and of its top, with the same graph and colouring. -/
def recentre (D : Diagram A B) (hA : A.IsFlat x) (hB : B.IsFlat x)
    (hD : ∀ p ∈ D.support, p.1 = x) : Diagram hA.centre hB.centre :=
  D.moveInto (Block.recentre x) (Block.det_recentre_pos x)
    (fun p hp hc => Block.tube_mem_openCube_of_app (Block.app_recentre x) (hD p hp) hc) rfl rfl

variable (D : Diagram A B) (hA : A.IsFlat x) (hB : B.IsFlat x) (hD : ∀ p ∈ D.support, p.1 = x)

/-- The translate of a diagram to the centre plane has the graph of the diagram. -/
@[simp]
theorem graph_recentre : (D.recentre hA hB hD).graph = D.graph :=
  rfl

/-- The translate of a diagram to the centre plane has the colouring of the diagram. -/
@[simp]
theorem colouring_recentre : (D.recentre hA hB hD).colouring = D.colouring :=
  rfl

/-- The ribbons of the translate of a diagram to the centre plane. -/
theorem strand_recentre (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (D.recentre hA hB hD).strand r s = (1 / 2, (D.strand r s).2) := by
  have h := hD _ (D.strand_mem_support r hs)
  show Block.tube (fun _ => Block.recentre x) (D.strand r s) = _
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show ((Block.recentre x).app ((D.strand r s).1, (D.strand r s).2.1)).1 = 1 / 2
    rw [h, Block.app_recentre]
  · show ((Block.recentre x).app ((D.strand r s).1, (D.strand r s).2.1)).2 = (D.strand r s).2.1
    rw [h, Block.app_recentre]

/-- The translate of a diagram to the centre plane has the framing of the diagram. -/
theorem framing_recentre (r : Fin D.graph.ribbons) (s : ℝ) :
    (D.recentre hA hB hD).framing r s = D.framing r s := by
  show (Block.recentre x).linTube (D.framing r s) = _
  rw [Block.linTube_apply, Block.lin_recentre]

/-- The coupons of the translate of a diagram to the centre plane. -/
theorem plaque_recentre (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (D.recentre hA hB hD).plaque c q = (1 / 2, (D.plaque c q).2) := by
  have h := hD _ (D.plaque_mem_support c hq)
  show Block.tube (fun _ => Block.recentre x) (D.plaque c q) = _
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show ((Block.recentre x).app ((D.plaque c q).1, (D.plaque c q).2.1)).1 = 1 / 2
    rw [h, Block.app_recentre]
  · show ((Block.recentre x).app ((D.plaque c q).1, (D.plaque c q).2.1)).2 = (D.plaque c q).2.1
    rw [h, Block.app_recentre]

omit hA hB hD in
/-- The bottom and the top of a diagram whose ribbons lie in the vertical plane of depth `x`
and are framed by the first coordinate direction are flat at the depth `x`. -/
theorem isFlat_of_planar (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = x ∧ D.framing r s = (1, 0, 0)) :
    A.IsFlat x ∧ B.IsFlat x := by
  have key : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.1 = x ∧ a.2.1 = (1, 0) := by
    intro top a ha
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by
      cases b.2 <;> simp [level]
    obtain ⟨h1, h2⟩ := h b.1 _ hl
    obtain ⟨top', a', ha', -, -, hv1, hv2, -⟩ := D.free_end b hb
    have e : (a.1.1, a.1.2, level top) = (a'.1.1, a'.1.2, level top') := hb'.symm.trans hv1
    have et : top' = top := by
      have e' : level top = level top' := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) e
      cases top <;> cases top' <;> simp [level] at e' ⊢
    subst et
    have ea : a' = a := (if top' then B else A).position_injective a' ha' a ha
      (Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) e).symm
        (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e).symm)
    subst ea
    refine ⟨?_, ?_⟩
    · rw [← h1, hv1]
    · have e2 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (a'.2.1.1, a'.2.1.2, 0) := h2.symm.trans hv2
      exact Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) e2).symm
        (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e2).symm
  exact ⟨⟨hx, by simpa using key false⟩, ⟨hx, by simpa using key true⟩⟩

end Diagram

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- **The slides to the centre line are natural for the diagrams in a vertical plane.** A
diagram that lies in the vertical plane of depth `x`, followed by the slide of its top to the
centre line, is the slide of its bottom to the centre line followed by the translate of the
diagram to the centre plane. -/
theorem stackHom_toHom_centreHom (D : Diagram A B) (hA : A.IsFlat x) (hB : B.IsFlat x)
    (hD : ∀ p ∈ D.support, p.1 = x) :
    stackHom k (D.toHom k) (centreHom k hB) =
      stackHom k (centreHom k hA) ((D.recentre hA hB hD).toHom k) := by
  have hu : ∀ p ∈ D.support, p ∈ openCube →
      Block.tube (fun _ => Block.unslab x) p ∈ openCube := fun p hp hc =>
    Block.tube_mem_openCube_of_app (Block.app_unslab hA.1) (hD p hp) hc
  have hd : ∀ m : Block, Differentiable ℝ (Block.tube fun _ => m) := fun m =>
    (Block.contDiff_tube_const m).differentiable (by simp)
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Diagram hA.model hB.model,
      D₀.figure = D.figure.map (Block.tube fun _ => Block.unslab x) :=
    ⟨D.moveInto (Block.unslab x) (Block.det_unslab_pos hA.1) hu rfl rfl,
      D.figure_moveInto _ _ _ _ _⟩
  refine stackHom_toHom_slideHom k (fun _ : Fin 1 => D₀) _ _ _ _ _ _ ?_ ?_
  · rw [iSup_const, hD₀, Figure.map_map (hd _) (hd _), Block.tube_comp_tube,
      Block.slab_comp_unslab hA.1, sub_self]
    exact ((congrArg (fun f => D.figure.map f) Block.tube_one).trans (Figure.map_id _)).symm
  · rw [iSup_const, hD₀, Figure.map_map (hd _) (hd _), Block.tube_comp_tube,
      Block.slab_comp_unslab hA.1]
    exact Diagram.figure_moveInto D _ _ _ _ _

end RibbonCat

end RibbonGraphB

end

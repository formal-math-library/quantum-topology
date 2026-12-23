/-
The cylinder over the open unit interval is the open square: objects and figures of the square,
read over the cylinder.
-/
import Canon.RibbonGraph.Cylinder
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane

/-!
# The cylinder over the open unit interval

The cylinder over the open unit interval of the line is the open square of the plane. This file
reads the constructions of the square over this cylinder: the tensor product, the dual and the
unit of objects, the figures of juxtapositions, of slides, of arcs, of crossings and of full
turns, and the admissible pushes of arcs.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The open unit interval, as an open subset of the line. -/
def unitIntervalOpens : Opens ℝ :=
  ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The charts of the plane are the products of the charts of the line with the identity. -/
theorem chartAt_plane_eq_prod (p : ℝ × ℝ) :
    chartAt (ℝ × ℝ) p = (chartAt ℝ p.1).prod (OpenPartialHomeomorph.refl ℝ) := by
  simp only [chartAt_self_eq]
  exact OpenPartialHomeomorph.refl_prod_refl.symm

/-! ### Objects -/

/-- Over the plane, moving a framed point along its fibre is moving it by a rectangular block
that keeps the first coordinate. -/
theorem fibreMove_plane (a b : ℝ) (p v : ℝ × ℝ) :
    fibreMove a b (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      ⟨(Block.rect 0 1 a b).app p, (Block.rect 0 1 a b).lin v⟩ := by
  have h1 : (Block.rect 0 1 a b).app p = (p.1, a + b * p.2) := by
    rw [Block.app_rect, zero_add, one_mul]
  have h2 : (Block.rect 0 1 a b).lin v = (v.1, b * v.2) := by
    rw [Block.lin_rect, one_mul]
  unfold fibreMove
  congr 1
  · exact h1.symm
  · exact h2.symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The tensor product of two objects of the square, read over the cylinder, is the tensor
product over the cylinder. -/
theorem Boundary.toSurface_tensor (A B : Boundary C) :
    (A.tensor B).toSurface = SurfaceBoundary.tensor (J := unitIntervalOpens) A.toSurface
      B.toSurface := by
  apply SurfaceBoundary.ext_pts
  show _ '' (Boundary.movePt Block.lHalf '' A.pts ∪ Boundary.movePt Block.rHalf '' B.pts) =
    _ '' (_ '' A.pts) ∪ _ '' (_ '' B.pts)
  rw [image_union, image_image, image_image, image_image, image_image]
  congr 1
  · refine image_congr fun a _ => ?_
    show _ = (fibreMove 0 (1 / 2) (⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)
    rw [fibreMove_plane]
    rfl
  · refine image_congr fun a _ => ?_
    show _ = (fibreMove (1 / 2) (1 / 2) (⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
      a.2.2)
    rw [fibreMove_plane]
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of an object of the square, read over the open square of the plane, is the dual
over the surface. -/
theorem Boundary.toSurface_dual (A : Boundary C) : A.dual.toSurface = A.toSurface.dual := by
  apply SurfaceBoundary.ext_pts
  show _ '' (_ '' A.pts) = _ '' (_ '' A.pts)
  rw [image_image, image_image]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The object of the square with no point, read over the open square of the plane, is the
boundary with no point. -/
theorem Boundary.toSurface_empty :
    (Boundary.empty : Boundary C).toSurface = SurfaceBoundary.empty openSquareOpens C := by
  apply SurfaceBoundary.ext_pts
  show _ '' (∅ : Set _) = ∅
  rw [image_empty]

/-! ### Figures -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Reading a figure of space over the plane commutes with unions of two figures. -/
theorem Figure.toSurface_sup (T T' : Figure C) :
    (T ⊔ T').toSurface = T.toSurface ⊔ T'.toSurface := by
  refine Prod.ext ?_ ?_
  · show _ '' (T.1 ∪ T'.1) = _ '' T.1 ∪ _ '' T'.1
    rw [image_union]
  · show _ '' (T.2 ∪ T'.2) = _ '' T.2 ∪ _ '' T'.2
    rw [image_union]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Reading a figure of space over the plane commutes with unions of families of figures. -/
theorem Figure.toSurface_iSup {ι : Sort*} (T : ι → Figure C) :
    (⨆ i, T i).toSurface = ⨆ i, (T i).toSurface := by
  refine Prod.ext ?_ ?_
  · show _ '' (⨆ i, T i).1 = (⨆ i, (T i).toSurface).1
    rw [Prod.fst_iSup, Prod.fst_iSup, iSup_eq_iUnion, iSup_eq_iUnion, image_iUnion]
    rfl
  · show _ '' (⨆ i, T i).2 = (⨆ i, (T i).toSurface).2
    rw [Prod.snd_iSup, Prod.snd_iSup, iSup_eq_iUnion, iSup_eq_iUnion, image_iUnion]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under the map of space of a smooth path of blocks, read over the
plane, is the image of the figure read there. -/
theorem Figure.toSurface_map_tube {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (T : Figure C) :
    (T.map (Block.tube P)).toSurface =
      T.toSurface.mapSpace fun q => surfacePt (Block.tube P (spacePt q)) :=
  Figure.toSurface_map fun z _ =>
    ((Block.contDiff_tube hP).differentiable (by simp)).differentiableAt

/-- The map of space of a constant rectangular block that keeps the first coordinate moves
every fibre by an affine map. -/
theorem tube_const_rect (a b : ℝ) :
    (fun q => surfacePt (Block.tube (fun _ => Block.rect 0 1 a b) (spacePt q))) =
      fibreSpace a b := by
  funext q
  simp only [Block.tube, Block.app_rect, surfacePt, spacePt, fibreSpace, zero_add, one_mul]

/-- The map of space of the straight path between two rectangular blocks that keep the first
coordinate slides every fibre. -/
theorem tube_slide_rect (a b a' b' : ℝ) :
    (fun q => surfacePt (Block.tube (Block.slide (Block.rect 0 1 a b) (Block.rect 0 1 a' b'))
      (spacePt q))) = fibreSlide a b a' b' := by
  funext q
  simp only [Block.tube, surfacePt, spacePt, fibreSlide, Block.slide, Block.app_fst,
    Block.app_snd, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show _ = q.1.1
    ring
  · ring

/-- The composite of two rectangular blocks that keep the first coordinate. -/
theorem Block.rect_comp_rect (a b a' b' : ℝ) :
    (Block.rect 0 1 a b).comp (Block.rect 0 1 a' b') = Block.rect 0 1 (a + b * a') (b * b') := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp [Block.comp, Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd, Block.rect,
      mul_comm]

/-- The figure of a juxtaposition of two diagrams over the square, read over the cylinder, is
the union of the two figures retracted into the halves of the cylinder. -/
theorem Diagram.IsTensor.figure_toSurface {A B A' B' : Boundary C} {F : Diagram A B}
    {G : Diagram A' B'} {H : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G H) :
    H.toSurface.figure = F.toSurface.figure.mapSpace (fibreSpace 0 (1 / 2)) ⊔
      G.toSurface.figure.mapSpace (fibreSpace (1 / 2) (1 / 2)) := by
  have h' : H.figure = F.figure.map (Block.tube fun _ => Block.rect 0 1 0 (1 / 2)) ⊔
      G.figure.map (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2)) := h
  rw [H.figure_toSurface, h', Figure.toSurface_sup, Figure.toSurface_map_tube contDiff_const,
    Figure.toSurface_map_tube contDiff_const, tube_const_rect, tube_const_rect,
    F.figure_toSurface, G.figure_toSurface]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure swept by an object of the square along a smooth path of blocks, read over the
plane, is the image of the figure of vertical ribbons over the object read there. -/
theorem Boundary.toSurface_tubeFigure {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (A : Boundary C) :
    (A.tubeFigure P).toSurface =
      A.toSurface.cylinder.mapSpace fun q => surfacePt (Block.tube P (spacePt q)) := by
  unfold Boundary.tubeFigure
  rw [Figure.toSurface_map_tube hP, A.cylinder_toSurface]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the associator of three objects of the square, read over the cylinder, is the
figure of the associator over the cylinder. -/
theorem Boundary.toSurface_assocFigure (A B D : Boundary C) :
    (Boundary.assocFigure A B D).toSurface =
      SurfaceBoundary.assocFigure (J := unitIntervalOpens) A.toSurface B.toSurface
        D.toSurface := by
  have e1 : Block.lHalf.comp Block.lHalf = Block.rect 0 1 0 (1 / 4) := by
    unfold Block.lHalf
    rw [Block.rect_comp_rect]
    norm_num
  have e2 : Block.lHalf.comp Block.rHalf = Block.rect 0 1 (1 / 4) (1 / 4) := by
    unfold Block.lHalf Block.rHalf
    rw [Block.rect_comp_rect]
    norm_num
  have e3 : Block.rHalf.comp Block.lHalf = Block.rect 0 1 (1 / 2) (1 / 4) := by
    unfold Block.lHalf Block.rHalf
    rw [Block.rect_comp_rect]
    norm_num
  have e4 : Block.rHalf.comp Block.rHalf = Block.rect 0 1 (3 / 4) (1 / 4) := by
    unfold Block.rHalf
    rw [Block.rect_comp_rect]
    norm_num
  unfold Boundary.assocFigure SurfaceBoundary.assocFigure
  rw [Figure.toSurface_sup, Figure.toSurface_sup,
    Boundary.toSurface_tubeFigure (Block.contDiff_slide _ _),
    Boundary.toSurface_tubeFigure (Block.contDiff_slide _ _),
    Boundary.toSurface_tubeFigure (Block.contDiff_slide _ _), e1, e2, e3, e4]
  unfold Block.lHalf Block.rHalf
  rw [tube_slide_rect, tube_slide_rect, tube_slide_rect]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the left unitor of an object of the square, read over the cylinder. -/
theorem Boundary.toSurface_tubeFigure_slide_rHalf (A : Boundary C) :
    (A.tubeFigure (Block.slide Block.rHalf Block.one)).toSurface =
      A.toSurface.cylinder.mapSpace (fibreSlide (1 / 2) (1 / 2) 0 1) := by
  have e : Block.one = Block.rect 0 1 0 1 := rfl
  rw [Boundary.toSurface_tubeFigure (Block.contDiff_slide _ _), e]
  unfold Block.rHalf
  rw [tube_slide_rect]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the right unitor of an object of the square, read over the cylinder. -/
theorem Boundary.toSurface_tubeFigure_slide_lHalf (A : Boundary C) :
    (A.tubeFigure (Block.slide Block.lHalf Block.one)).toSurface =
      A.toSurface.cylinder.mapSpace (fibreSlide 0 (1 / 2) 0 1) := by
  have e : Block.one = Block.rect 0 1 0 1 := rfl
  rw [Boundary.toSurface_tubeFigure (Block.contDiff_slide _ _), e]
  unfold Block.lHalf
  rw [tube_slide_rect]

/-- Over the line, space read in a chart is space read in the plane times the line. -/
theorem fibreChartSpace_line (n : ℝ) : fibreChartSpace n = surfacePt := by
  funext q
  simp [fibreChartSpace, surfacePt, chartAt_self_eq]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the arcs over an object of the square, read over the cylinder, is the figure
of the arcs over the cylinder. -/
theorem Boundary.toSurface_arcsFigure (top : Bool) (c : ℝ) (P : Boundary C) :
    (Boundary.arcsFigure top c P).toSurface =
      SurfaceBoundary.arcsFigure (J := unitIntervalOpens) top c P.toSurface := by
  unfold Boundary.arcsFigure SurfaceBoundary.arcsFigure
  rw [Figure.toSurface_iSup]
  simp only [Figure.toSurface_iSup]
  show _ = ⨆ a ∈ _ '' P.pts, _
  rw [iSup_image]
  refine iSup_congr fun a => iSup_congr fun _ => ?_
  rw [fibreChartSpace_line, Figure.push_surfacePt]
  simp [chartAt_self_eq]

/-! ### Admissible pushes -/

/-- Over the line, the segment along which the arc of a point is pushed is an interval. -/
theorem SurfaceBoundary.pushSegment_line (c : ℝ) (p : ℝ × ℝ) :
    SurfaceBoundary.pushSegment c p = Icc p.1 (p.1 + c * p.2) := by
  simp [SurfaceBoundary.pushSegment, chartAt_self_eq]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A push that is admissible over the cylinder, for an object of the square, is admissible over
the square. -/
theorem Boundary.isPush_of_toSurface {P : Boundary C} {c : ℝ}
    (h : SurfaceBoundary.IsPush (J := unitIntervalOpens) P.toSurface c) : P.IsPush c := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hmem : ∀ a ∈ P.pts, ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2) ∈
      P.toSurface.pts := fun a ha => ⟨a, ha, rfl⟩
  have hy : ∀ a ∈ P.pts, 0 < a.1.2 := fun a ha => (P.mem_openSquare a ha).2.1
  refine ⟨h0, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · have h4 := (h1 _ (hmem a ha)).2
    rw [SurfaceBoundary.pushSegment_line] at h4
    have h5 : a.1.1 + c * a.1.2 ∈ Icc a.1.1 (a.1.1 + c * a.1.2) :=
      ⟨le_add_of_nonneg_right (mul_nonneg h0 (hy a ha).le), le_rfl⟩
    exact (h4 h5).2
  · rcases hab with hlt | ⟨heq, hlt⟩
    · have h4 := h2 _ (hmem a ha) _ (hmem b hb) (ne_of_lt hlt)
      rw [SurfaceBoundary.pushSegment_line, SurfaceBoundary.pushSegment_line] at h4
      by_contra hcon
      rw [not_lt] at hcon
      have hb0 : 0 ≤ c * b.1.2 := mul_nonneg h0 (hy b hb).le
      by_cases hle : b.1.1 ≤ a.1.1 + c * a.1.2
      · exact Set.disjoint_left.1 h4 (show b.1.1 ∈ Icc a.1.1 (a.1.1 + c * a.1.2) from
          ⟨hlt.le, hle⟩) ⟨le_rfl, le_add_of_nonneg_right hb0⟩
      · linarith
    · have hne : ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2) ≠
          ((⟨b.1, b.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), b.2.2) := by
        intro e
        have e1 : a.1 = b.1 := congrArg (fun z => z.1.proj) e
        rw [e1] at hlt
        exact lt_irrefl _ hlt
      have hc := h3 _ (hmem a ha) _ (hmem b hb) heq hne
      rw [heq]
      have := mul_lt_mul_of_pos_left hlt hc
      linarith

/-! ### The component of the open unit interval -/

/-- Over the line, the map that is affine in a chart is the affine map `x ↦ l + w * x`. -/
theorem chartLine_real (σ : ℝ × ℝ × ℝ) : chartLine σ = fun x => σ.2.1 + σ.2.2 * x := by
  funext x
  simp [chartLine, chartAt_self_eq]

/-- The derivative of the affine map `x ↦ l + w * x` of the line is `w`. -/
theorem mfderiv_affine (l w x : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => l + w * x) x (1 : ℝ) = w := by
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun x : ℝ => l + w * x) w x := by
    simpa using ((hasDerivAt_id x).const_mul w).const_add l
  exact h1.deriv

/-- The increasing affine map `x ↦ l + w * x` carries the open unit interval onto the open
interval from `l` to `l + w`. -/
theorem image_affine_Ioo (l : ℝ) {w : ℝ} (hw : 0 < w) :
    (fun x : ℝ => l + w * x) '' Ioo 0 1 = Ioo l (l + w) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · intro hy
    refine ⟨(y - l) / w, ⟨div_pos (by linarith [hy.1]) hw, ?_⟩, ?_⟩
    · rw [div_lt_one hw]
      linarith [hy.2]
    · field_simp
      ring

/-- An increasing affine map of the line that carries the open unit interval onto a connected
component of an open subset of the line parametrises that component. -/
theorem isIntervalComponent_affine {J : Opens ℝ} {l w x₀ : ℝ} (hw : 0 < w)
    (h : connectedComponentIn (J : Set ℝ) x₀ = Ioo l (l + w)) :
    IsIntervalComponent J (fun x => l + w * x) := by
  refine ⟨?_, ?_, ?_, x₀, ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
  · intro a _ b _ hab
    have hab' : w * a = w * b := by simpa using hab
    exact mul_left_cancel₀ hw.ne' hab'
  · intro x _
    rw [mfderiv_affine]
    exact hw
  · rw [h]
    exact (image_affine_Ioo l hw).symm

/-- A map affine in the chart of the line that parametrises a component has a positive
slope. -/
theorem IsIntervalComponent.width_pos {J : Opens ℝ} {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent J (chartLine σ)) : 0 < σ.2.2 := by
  have h := hσ.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [chartLine_real, mfderiv_affine] at h
  exact h

/-- A connected component of the open unit interval that a map parametrises is the whole
interval. -/
theorem IsIntervalComponent.stripBase_eq_Ioo {γ : ℝ → ℝ}
    (hγ : IsIntervalComponent unitIntervalOpens γ) : stripBase γ = Ioo 0 1 := by
  obtain ⟨-, -, -, x, hx'⟩ := hγ
  have hx : connectedComponentIn (Ioo (0 : ℝ) 1) x = stripBase γ := hx'
  have hne : (stripBase γ).Nonempty :=
    (nonempty_Ioo.2 (zero_lt_one' ℝ)).image _
  have hxJ : x ∈ Ioo (0 : ℝ) 1 := by
    by_contra hcon
    rw [connectedComponentIn_eq_empty hcon] at hx
    rw [← hx] at hne
    exact Set.not_nonempty_empty hne
  have h : connectedComponentIn (Ioo (0 : ℝ) 1) x = Ioo 0 1 :=
    isPreconnected_Ioo.connectedComponentIn hxJ
  exact hx.symm.trans h

/-- The left end of the component of the open unit interval is `0`. -/
theorem IsIntervalComponent.left_eq_zero {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent unitIntervalOpens (chartLine σ)) : σ.2.1 = 0 := by
  have h := hσ.stripBase_eq_Ioo
  have h' : Ioo σ.2.1 (σ.2.1 + σ.2.2) = Ioo 0 1 := by
    rw [← image_affine_Ioo σ.2.1 hσ.width_pos, ← chartLine_real]
    exact h
  have h1 := csInf_Ioo (lt_add_of_pos_right σ.2.1 hσ.width_pos)
  rw [h', csInf_Ioo one_pos] at h1
  exact h1.symm

/-- The length of the component of the open unit interval is `1`. -/
theorem IsIntervalComponent.width_eq_one {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent unitIntervalOpens (chartLine σ)) : σ.2.2 = 1 := by
  have h := hσ.stripBase_eq_Ioo
  have h' : Ioo σ.2.1 (σ.2.1 + σ.2.2) = Ioo 0 1 := by
    rw [← image_affine_Ioo σ.2.1 hσ.width_pos, ← chartLine_real]
    exact h
  have h1 := csSup_Ioo (lt_add_of_pos_right σ.2.1 hσ.width_pos)
  rw [h', csSup_Ioo one_pos, hσ.left_eq_zero, zero_add] at h1
  exact h1.symm

/-- A map affine in the chart of the line that parametrises the open unit interval is the
identity. -/
theorem IsIntervalComponent.chartLine_eq_id {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent unitIntervalOpens (chartLine σ)) : chartLine σ = id := by
  rw [chartLine_real, hσ.left_eq_zero, hσ.width_eq_one]
  funext x
  simp

/-- The parametrisation of the strip over the component of the open unit interval, through a
map affine in the chart, is the identity of the plane. -/
theorem IsIntervalComponent.stripMap_eq_id {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent unitIntervalOpens (chartLine σ)) :
    stripMap (chartLine σ) = id := by
  rw [hσ.chartLine_eq_id]
  rfl

/-- The parametrisation of the strip over the component of the open unit interval, with
heights, reads space in the plane times the line. -/
theorem IsIntervalComponent.stripSpace_eq_surfacePt {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent unitIntervalOpens (chartLine σ)) :
    stripSpace (chartLine σ) = surfacePt := by
  funext q
  simp [stripSpace, hσ.stripMap_eq_id, surfacePt]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points that an object of the square gives over the strip of the component of the open
unit interval are the points of the object, read over the plane. -/
theorem IsIntervalComponent.stripPts_eq {σ : ℝ × ℝ × ℝ}
    (hσ : IsIntervalComponent unitIntervalOpens (chartLine σ)) (A : Boundary C) :
    stripPts (chartLine σ) A = A.toSurface.pts := by
  unfold stripPts
  rw [hσ.stripMap_eq_id]
  refine image_congr fun a _ => ?_
  rw [mfderiv_id]
  rfl

/-- The open unit interval is a connected component of itself that the identity parametrises:
the map affine in the chart of the line for the interval from `0` of length `1`. -/
theorem isIntervalComponent_unitIntervalOpens :
    IsIntervalComponent unitIntervalOpens (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
  rw [chartLine_real]
  refine isIntervalComponent_affine (x₀ := 1 / 2) one_pos ?_
  show connectedComponentIn (Ioo (0 : ℝ) 1) (1 / 2) = _
  rw [zero_add]
  exact isPreconnected_Ioo.connectedComponentIn ⟨by norm_num, by norm_num⟩

/-- Every connected component of the open unit interval is an interval. -/
theorem hasIntervalComponents_unitIntervalOpens : HasIntervalComponents unitIntervalOpens :=
  fun x hx => ⟨_, isIntervalComponent_unitIntervalOpens, by
    rw [isIntervalComponent_unitIntervalOpens.stripBase_eq_Ioo]
    exact hx⟩

/-- A family of parametrisations of components of the open unit interval with pairwise disjoint
images has at most one member. -/
theorem IsIntervalComponent.le_one_of_pairwise_disjoint {m : ℕ} {γ : Fin m → ℝ → ℝ}
    (hγ : ∀ i, IsIntervalComponent unitIntervalOpens (γ i))
    (h : Pairwise fun i j => Disjoint (stripBase (γ i)) (stripBase (γ j))) : m ≤ 1 := by
  by_contra hm
  rw [not_le] at hm
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := by
    intro e
    exact absurd (congrArg Fin.val e) (by norm_num)
  have hd : Disjoint (stripBase (γ ⟨0, by omega⟩)) (stripBase (γ ⟨1, hm⟩)) := h h01
  rw [(hγ _).stripBase_eq_Ioo, (hγ _).stripBase_eq_Ioo] at hd
  exact Set.disjoint_left.1 hd (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    ⟨by norm_num, by norm_num⟩

end RibbonGraphB

end

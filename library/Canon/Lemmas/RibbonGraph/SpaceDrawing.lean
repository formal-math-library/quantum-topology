/-
Ribbon graphs of space drawn by closed diagrams of the cube.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Ribbon graphs of space

Space `ℝ × ℝ × ℝ`, with its standard orientation, is an oriented 3-manifold.  A closed ribbon
diagram of the cube is a ribbon graph of space, read through the identity; so is the figure
drawn by an expression in elementary graphs without free ends, as soon as it is the figure of a
ribbon diagram.

## Main definitions and results

* `RibbonGraphB.spaceManifoldOrientation`: the standard orientation of the manifold
  `ℝ × ℝ × ℝ`.
* `RibbonGraphB.spaceDrawing Λ`, `RibbonGraphB.spaceGraph Λ`: the drawing and the ribbon graph of
  space given by a closed diagram `Λ` of the cube.
* `RibbonGraphB.figure_subset_cube_of_pts_eq_empty`: a diagram without free ends lies in the
  closed cube.
* `RibbonGraphB.figure_coupon_unit`, `RibbonGraphB.isDrawn_coupon_unit`: the figure of a coupon
  without legs, which is drawn by a ribbon diagram.
* `RibbonGraphB.drawnGraph D hD`: the ribbon graph of space drawn by a closed expression `D`.
* `RibbonGraphB.spaceTranslation v`: the translation of space by `v`, an orientation-preserving
  diffeomorphism.
* `RibbonGraphB.spaceReflection`: a reflection of space, which does not preserve the orientation.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A point of a ribbon of a ribbon graph is a point of the graph. -/
theorem InManifold.fst_mem_support_of_mem_strands {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (T : InManifold V o) {z : Σ x : M, TangentSpace I x × TangentSpace I x × V}
    (hz : z ∈ T.strands) : z.1 ∈ T.support := by
  rw [InManifold.support_eq_figure]
  exact Or.inl ⟨z, hz, rfl⟩

/-- The points of a coupon of a ribbon graph are points of the graph. -/
theorem InManifold.range_subset_support_of_mem_coupons {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (T : InManifold V o) {w : (unitSquare → M) × Arrow V} (hw : w ∈ T.coupons) :
    range w.1 ⊆ T.support := by
  rw [InManifold.support_eq_figure]
  exact fun x hx => Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩)

/-- The standard orientation of space, as an orientation of the manifold `ℝ × ℝ × ℝ`. -/
abbrev spaceManifoldOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation

/-- The drawing in space of a closed ribbon diagram of the cube: the diagram itself, with the
identity of space as its embedding. -/
def spaceDrawing (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    InManifold.Drawing V spaceManifoldOrientation :=
  InManifold.Drawing.mk Λ univ id isOpen_univ (subset_univ _) contMDiff_id.contMDiffOn
    (injOn_id _) fun p _ => Manifold.Orientation.Preserves.id _ p

/-- The ribbon graph of space drawn by a closed ribbon diagram of the cube: the diagram itself,
read through the identity of space. -/
def spaceGraph (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    InManifold V spaceManifoldOrientation :=
  (spaceDrawing Λ).graph

/-- A ribbon diagram between two boundaries without points lies in the open cube. -/
theorem support_subset_openCube_of_pts_eq_empty {A B : Boundary V} (D : Diagram A B)
    (hA : A.pts = ∅) (hB : B.pts = ∅) : D.support ⊆ openCube := by
  rintro p (hp | hp)
  · obtain ⟨_, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
    refine D.strand_mem_openCube ρ s hs fun e he => ?_
    obtain ⟨top, a, ha, -⟩ := D.free_end (ρ, e) he
    cases top
    · rw [if_neg (by simp), hA] at ha
      exact (notMem_empty a ha).elim
    · rw [if_pos rfl, hB] at ha
      exact (notMem_empty a ha).elim
  · obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
    exact D.plaque_mem_openCube c q hq

/-- A ribbon diagram between two boundaries without points lies in the closed cube. -/
theorem support_subset_cube_of_pts_eq_empty {A B : Boundary V} (D : Diagram A B)
    (hA : A.pts = ∅) (hB : B.pts = ∅) : D.support ⊆ Icc 0 1 := fun _ hp =>
  interior_subset (openCube_subset_interior_cube
    (support_subset_openCube_of_pts_eq_empty D hA hB hp))

/-- The points and the squares of the figure of a ribbon diagram between two boundaries without
points lie in the closed cube. -/
theorem figure_subset_cube_of_pts_eq_empty {A B : Boundary V} (D : Diagram A B)
    (hA : A.pts = ∅) (hB : B.pts = ∅) :
    (∀ z ∈ D.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ D.figure.2, range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h := support_subset_cube_of_pts_eq_empty D hA hB
  rw [Diagram.support_eq_figure] at h
  exact ⟨fun z hz => h (Or.inl ⟨z, hz, rfl⟩),
    fun w hw x hx => h (Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩))⟩

/-- The points and the squares of the figure drawn by an expression without free ends, which is
the figure of a ribbon diagram, lie in the closed cube. -/
theorem figure_subset_cube_of_isDrawn
    {D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit} (hD : D.IsDrawn) :
    (∀ z ∈ D.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ D.figure.2, range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨Λ, hΛ⟩ := hD
  rw [← hΛ]
  exact figure_subset_cube_of_pts_eq_empty Λ rfl rfl

/-- The square in which the coupon of an expression is drawn is the rectangle of the explicit
diagram of one coupon. -/
theorem square_eq_midPlaque : RibbonDiagramB.square = Diagram.midPlaque := by
  funext q
  rw [Diagram.midPlaque_apply, RibbonDiagramB.square]
  ring_nf

/-- The figure drawn by a coupon without legs: one coloured square and no ribbon. -/
theorem figure_coupon_unit (f : 𝟙_ V ⟶ 𝟙_ V) :
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f).figure =
      (∅, {(unitSquare.domRestrict Diagram.midPlaque, Arrow.mk f)}) := by
  have h : (𝟙 (𝟙_ V) ≫ f ≫ 𝟙 (𝟙_ V) : 𝟙_ V ⟶ 𝟙_ V) = f := by
    rw [Category.id_comp, Category.comp_id]
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
    RibbonDiagramB.rowIso, List.zip_nil_left, List.not_mem_nil, iSup_false, iSup_bot, bot_sup_eq,
    Iso.refl_hom, Iso.refl_inv, square_eq_midPlaque]
  exact congrArg (fun g : 𝟙_ V ⟶ 𝟙_ V => ((∅ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V)),
    ({(unitSquare.domRestrict Diagram.midPlaque, Arrow.mk g)} :
      Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)))) h

/-- A coupon without legs is drawn by the ribbon diagram of one coupon without ribbons. -/
theorem isDrawn_coupon_unit (f : 𝟙_ V ⟶ 𝟙_ V) :
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f).IsDrawn :=
  ⟨Diagram.floating Boundary.empty_pts Boundary.empty_pts f,
    (Diagram.floating_figure _ _ f).trans (figure_coupon_unit f).symm⟩

/-- The figure drawn by the expression without strands is empty. -/
theorem figure_id_unit :
    (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB V _ _).figure = (∅, ∅) := by
  simp [RibbonDiagramB.figure, RibbonDiagramB.boundary, Boundary.cylinder, Boundary.empty]

/-- The ribbon graph of space drawn by an expression without free ends which is the figure of a
ribbon diagram of the cube. -/
def drawnGraph (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : D.IsDrawn) : InManifold V spaceManifoldOrientation :=
  spaceGraph (Classical.choose (show ∃ E : Diagram (Boundary.empty : Boundary V) Boundary.empty,
    E.figure = D.figure from hD))

/-- The figure of the ribbon graph of space drawn by a closed expression is the figure drawn by
the expression. -/
theorem figure_drawnGraph (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : D.IsDrawn) :
    (drawnGraph D hD).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id D.figure :=
  congrArg (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id) (Classical.choose_spec
    (show ∃ E : Diagram (Boundary.empty : Boundary V) Boundary.empty, E.figure = D.figure from hD))

/-- The points of the ribbon graph of space drawn by a closed expression are the points of the
figure drawn by the expression. -/
theorem support_drawnGraph
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hD : D.IsDrawn) :
    (drawnGraph D hD).support = Prod.fst '' D.figure.1 ∪ ⋃ w ∈ D.figure.2, range w.1 := by
  have h := InManifold.support_eq_figure (drawnGraph D hD)
  have h2 : ((drawnGraph D hD).strands, (drawnGraph D hD).coupons) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id D.figure := figure_drawnGraph D hD
  have h3 := Figure.image_fst_union_iUnion_range (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) id D.figure
  rw [← h2, image_id] at h3
  exact h.trans h3

/-- The ribbon graph of space drawn by the expression without strands has no point. -/
theorem support_drawnGraph_id_unit :
    (drawnGraph (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB V _ _)
      (RibbonDiagramB.isDrawn_id _)).support = ∅ := by
  rw [support_drawnGraph, figure_id_unit]
  simp

/-- The points of the ribbon graph of space drawn by a coupon without legs are those of the
rectangle `{1 / 2} × [1 / 4, 3 / 4] × [1 / 3, 2 / 3]`. -/
theorem support_drawnGraph_coupon_unit (f : 𝟙_ V ⟶ 𝟙_ V) :
    (drawnGraph (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f)
      (isDrawn_coupon_unit f)).support =
      {p : ℝ × ℝ × ℝ | p.1 = 1 / 2 ∧ p.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
        p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)} := by
  rw [support_drawnGraph, figure_coupon_unit]
  ext p
  simp only [image_empty, empty_union, mem_singleton_iff, iUnion_iUnion_eq_left, mem_range,
    mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [Set.domRestrict, Diagram.midPlaque_apply]
    exact ⟨trivial, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    refine ⟨⟨(2 * (p.2.1 - 1 / 4), 3 * (p.2.2 - 1 / 3)), ⟨⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩⟩, ?_⟩
    simp only [Set.domRestrict, Diagram.midPlaque_apply]
    refine Prod.ext h1.symm (Prod.ext ?_ ?_)
    · show 1 / 4 + 1 / 2 * (2 * (p.2.1 - 1 / 4)) = p.2.1
      ring
    · show 1 / 3 + 1 / 3 * (3 * (p.2.2 - 1 / 3)) = p.2.2
      ring

/-- The translation of space by the vector `v`, as a diffeomorphism. -/
def spaceTranslation (v : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)

/-- A translation of space preserves the standard orientation. -/
theorem preserves_spaceTranslation (v : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.Preserves spaceManifoldOrientation (spaceTranslation v) := by
  intro x
  refine preservesAt_space_of_det3_pos ?_
  have hf : fderiv ℝ (⇑(spaceTranslation v)) x = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    have h : (⇑(spaceTranslation v)) = fun x => x + v := rfl
    rw [h, fderiv_add_const]
    exact fderiv_fun_id
  rw [hf]
  simp [det3]

/-- A map of space whose derivative has a negative determinant at a point does not preserve the
orientation of space there. -/
theorem not_preservesAt_space_of_det3_neg {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (h : det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1)) < 0) :
    ¬ spaceManifoldOrientation.PreservesAt spaceManifoldOrientation f q := by
  intro hp
  refine hp.not_neg (Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space
    finrank_space (Basis.ofEquivFun spaceCoord) (Basis.ofEquivFun spaceCoord) rfl rfl ?_)
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f q
      ((Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ f q ((Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h' := det_spaceBasis fun i => fderiv ℝ f q ((Basis.ofEquivFun spaceCoord) i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h'
  refine lt_of_eq_of_lt ?_ h
  exact (congrArg (Basis.ofEquivFun spaceCoord).det hfun).trans h'

/-- The reflection of space in the plane of the last two coordinates. -/
def spaceReflection : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The reflection of space does not preserve the orientation of space at any point. -/
theorem not_preservesAt_spaceReflection (q : ℝ × ℝ × ℝ) :
    ¬ spaceManifoldOrientation.PreservesAt spaceManifoldOrientation spaceReflection q := by
  refine not_preservesAt_space_of_det3_neg ?_
  rw [spaceReflection.fderiv]
  simp [spaceReflection, det3]

end RibbonGraphB

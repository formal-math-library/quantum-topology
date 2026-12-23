/-
The skein relations of the plane: linear combinations of drawings of ribbon graphs whose values
under the functor of Reshetikhin and Turaev cancel are zero in the skein category.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Surface.Skein

/-!
# Skein relations over the plane

Over an open subset of the plane that contains the closed unit square, the inclusion of the
cube is an embedded cube, and a ribbon diagram over the square lies in it. So a linear
combination of diagrams over the square, each the drawing of an expression in elementary graphs,
is zero in the skein category as soon as the values of the expressions under the functor of
Reshetikhin and Turaev cancel.

## Main statements

* `RibbonGraphB.isSurfaceCube_surfacePt`: the inclusion of the cube is an embedded cube.
* `RibbonGraphB.Diagram.isCubeRelation_toSurface`: drawings of expressions whose values cancel
  vanish in a cube.
* `RibbonGraphB.SkeinCat.sum_smul_homMk_toSurface_eq_zero`: they cancel in the skein category.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The differential of the map that reads a point of space as a point of the plane at a height
is the identity. -/
theorem spaceDeriv_surfacePt (x w : ℝ × ℝ × ℝ) : spaceDeriv (M := ℝ × ℝ) surfacePt x w = w := by
  have h := spaceDeriv_plane (f := id) (x := x) differentiableAt_id w
  rw [fderiv_id] at h
  exact h

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure in space under the map that reads a point of space as a point of the
plane at a height is the figure read in the plane times the line. -/
theorem Figure.push_surfacePt (T : Figure C) : T.push (M := ℝ × ℝ) surfacePt = T.toSurface := by
  unfold Figure.push Figure.toSurface
  refine Prod.ext ?_ rfl
  simp only [spaceDeriv_surfacePt]
  rfl

/-- Over an open subset of the plane that contains the closed unit square, the map that reads a
point of space as a point of the plane at a height is an embedded cube. -/
theorem isSurfaceCube_surfacePt {U : Opens (ℝ × ℝ)} (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) :
    IsSurfaceCube U surfacePt := by
  refine ⟨contMDiff_iff_contDiff.2 (contDiff_fst.prodMk contDiff_snd.fst), contDiff_snd.snd,
    fun x _ y _ h => surfacePt_injective h, fun x hx => ⟨hU ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2.1, hx.2.2.1⟩,
      ⟨hx.1.2.2, hx.2.2.2⟩, ?_⟩⟩
  rw [spaceDeriv_surfacePt, spaceDeriv_surfacePt, spaceDeriv_surfacePt]
  norm_num [det3]

variable {M : Type*}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure all of whose points lie in a set and all of whose squares meet it is its own part
in that set. -/
theorem SurfaceFigure.inside_eq_self {K : Set (M × ℝ)} {T : SurfaceFigure M C}
    (h1 : ∀ z ∈ T.1, z.1 ∈ K) (h2 : ∀ w ∈ T.2, (range w.1 ∩ K).Nonempty) : T.inside K = T := by
  refine Prod.ext ?_ ?_
  · ext z
    exact ⟨fun h => h.1, fun h => ⟨h, h1 z h⟩⟩
  · ext w
    exact ⟨fun h => h.1, fun h => ⟨h, h2 w h⟩⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure all of whose points lie in a set and all of whose squares meet it has nothing away
from that set. -/
theorem SurfaceFigure.outside_eq_empty {K : Set (M × ℝ)} {T : SurfaceFigure M C}
    (h1 : ∀ z ∈ T.1, z.1 ∈ K) (h2 : ∀ w ∈ T.2, (range w.1 ∩ K).Nonempty) :
    T.outside K = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceFigure.outside, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => h.2 (h1 z h.1)
  · ext w
    simp only [SurfaceFigure.outside, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hw, hd⟩
    obtain ⟨p, hp, hpK⟩ := h2 w hw
    exact disjoint_left.1 hd hp hpK

variable {X Y : Boundary C}

/-- The points of the figure of a diagram over the square, read in the plane times the line,
lie in the image of the cube. -/
theorem Diagram.fst_mem_image_of_mem_figure_toSurface (E : Diagram X Y)
    {z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ E.figure.toSurface.1) :
    z.1 ∈ surfacePt '' Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨z', hz', rfl⟩ := hz
  have h := E.mem_openSquare_and_mem_Icc_of_mem_support (E.fst_mem_support_of_mem_figure hz')
  have h1 : (z'.1.1, z'.1.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := h.1
  exact ⟨z'.1, ⟨⟨h1.1.1.le, h1.2.1.le, h.2.1⟩, h1.1.2.le, h1.2.2.le, h.2.2⟩, rfl⟩

/-- The squares of the figure of a diagram over the square, read in the plane times the line,
meet the image of the cube. -/
theorem Diagram.range_inter_image_nonempty_of_mem_figure_toSurface (E : Diagram X Y)
    {w : (unitSquare → (ℝ × ℝ) × ℝ) × Arrow C} (hw : w ∈ E.figure.toSurface.2) :
    (range w.1 ∩ surfacePt '' Icc (0 : ℝ × ℝ × ℝ) 1).Nonempty := by
  obtain ⟨w', hw', rfl⟩ := hw
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have h := E.mem_openSquare_and_mem_Icc_of_mem_support
    (E.apply_mem_support_of_mem_figure hw' ⟨(0, 0), hq⟩)
  have h1 : ((w'.1 ⟨(0, 0), hq⟩).1, (w'.1 ⟨(0, 0), hq⟩).2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    h.1
  exact ⟨_, ⟨⟨(0, 0), hq⟩, rfl⟩, w'.1 ⟨(0, 0), hq⟩,
    ⟨⟨h1.1.1.le, h1.2.1.le, h.2.1⟩, h1.1.2.le, h1.2.2.le, h.2.2⟩, rfl⟩

section Relation

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens (ℝ × ℝ)}

/-- Over an open subset of the plane that contains the closed unit square, a linear combination
of diagrams over the square vanishes in a cube if the diagrams are the drawings of expressions
in elementary graphs, between the same rows of signed colours, whose values under the functor
of Reshetikhin and Turaev cancel with the same coefficients. -/
theorem Diagram.isCubeRelation_toSurface (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) {A B : FreeMonoidalCategory (C × Bool)} {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB C A B) (E : Fin n → Diagram X Y)
    (hE : ∀ i, (E i).figure = RibbonDiagramB.figure (D i))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    SurfaceDiagram.IsCubeRelation k θ c fun i => (E i).toSurface.inclusion hle := by
  have hfig : ∀ i, ((E i).toSurface.inclusion hle).figure = (E i).figure.toSurface :=
    fun i => (E i).figure_toSurface
  refine ⟨hθ, surfacePt, A, B, D, isSurfaceCube_surfacePt hU, fun i => ?_, fun i j => ?_, h⟩
  · obtain ⟨E', hE'⟩ := RibbonDiagramB.isDrawn (D i)
    refine ⟨E', E', Relation.EqvGen.refl _, hE', ?_⟩
    rw [hfig, SurfaceFigure.inside_eq_self
      (fun z hz => (E i).fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => (E i).range_inter_image_nonempty_of_mem_figure_toSurface hw), hE, ← hE',
      Figure.push_surfacePt]
  · rw [hfig, hfig, SurfaceFigure.outside_eq_empty
      (fun z hz => (E i).fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => (E i).range_inter_image_nonempty_of_mem_figure_toSurface hw),
      SurfaceFigure.outside_eq_empty
      (fun z hz => (E j).fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => (E j).range_inter_image_nonempty_of_mem_figure_toSurface hw)]

/-- Over an open subset of the plane that contains the closed unit square, a linear combination
of diagrams over the square vanishes in a cube if the diagrams can be deformed, with their ends
fixed, into drawings of expressions whose values cancel with the same coefficients. -/
theorem Diagram.isCubeRelation_toSurface_of_isDeformableTo (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) {A B : FreeMonoidalCategory (C × Bool)} {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB C A B)
    (E E' : Fin n → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (hdef : ∀ i, (E i).IsDeformableTo (E' i))
    (hE : ∀ i, (E' i).figure = RibbonDiagramB.figure (D i))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    SurfaceDiagram.IsCubeRelation k θ c fun i => (E i).toSurface.inclusion hle := by
  have hfig : ∀ i, ((E i).toSurface.inclusion hle).figure = (E i).figure.toSurface :=
    fun i => (E i).figure_toSurface
  refine ⟨hθ, surfacePt, A, B, D, isSurfaceCube_surfacePt hU,
    fun i => ⟨E i, E' i, hdef i, hE i, ?_⟩, fun i j => ?_, h⟩
  · rw [hfig, SurfaceFigure.inside_eq_self
      (fun z hz => (E i).fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => (E i).range_inter_image_nonempty_of_mem_figure_toSurface hw),
      Figure.push_surfacePt]
  · rw [hfig, hfig, SurfaceFigure.outside_eq_empty
      (fun z hz => (E i).fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => (E i).range_inter_image_nonempty_of_mem_figure_toSurface hw),
      SurfaceFigure.outside_eq_empty
      (fun z hz => (E j).fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => (E j).range_inter_image_nonempty_of_mem_figure_toSurface hw)]

/-- Over an open subset of the plane that contains the closed unit square, the relations of the
category of coefficients hold in the skein category: a linear combination of the morphisms of
diagrams over the square is zero if the diagrams are the drawings of expressions in elementary
graphs whose values under the functor of Reshetikhin and Turaev cancel with the same
coefficients. -/
theorem SkeinCat.sum_smul_homMk_toSurface_eq_zero (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) {A B : FreeMonoidalCategory (C × Bool)} {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB C A B) (E : Fin n → Diagram X Y)
    (hE : ∀ i, (E i).figure = RibbonDiagramB.figure (D i))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • SkeinCat.homMk k θ ((E i).toSurface.inclusion hle) = 0 :=
  SkeinCat.sum_smul_homMk_eq_zero k θ c _
    (Diagram.isCubeRelation_toSurface k θ hθ hU hle c D E hE h)

end Relation

end RibbonGraphB

end

/-
Local skein relations: instances of the skein relation between ribbon graphs which cross the
boundary of the cube.
-/
import Canon.Lemmas.Skein.RibbonSkein.Space
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Local skein relations

The relations of the skein module (`RibbonSkein.relations`) are between ribbon graphs which
agree outside an oriented coordinate cube and are drawn inside it by expressions in elementary
graphs from one row of signed colours to another.  This file produces such instances in which
the ribbons of the graphs do cross the bottom and the top of the cube: the graphs are drawn in
an oriented coordinate cube `β` of the manifold by the stacks `A ≫ D i ≫ B` of three
expressions, and the cube of the relation is the slab of `β` in which the middle expression is
drawn.

## Main definitions and results

* `RibbonGraphB.ManifoldFigure.part_sup`, `RibbonGraphB.isCubeRelation_image_sup`: a criterion for
  figures of the form `F₀ ⊔ β(D i)` to form an instance of the skein relation in the cube `β`.
* `RibbonSkein.cubeGraph hβ D`: the ribbon graph drawn in the oriented coordinate cube `β` by
  a closed expression `D`.
* `RibbonGraphB.slab`: the map of space onto the heights between `1 / 2` and `3 / 4`.
* `RibbonDiagramB.figure_comp_comp`, `RibbonDiagramB.stack_outer`: the figure of a stack
  `A ≫ (D ≫ B)` consists of the figure of `D` in the slab and of the figures of `A` and `B`,
  which lie outside the open slab and meet its closure only at ends of ribbons of `D`.
* `RibbonSkein.isRelationInstance_cubeGraph_comp`: the graphs drawn by `A ≫ D i ≫ B` form an
  instance of the skein relation in the slab of the cube as soon as `∑ i, c i • F(D i) = 0`.
* `RibbonSkein.sum_smul_mk_cubeGraph_comp`: their classes in the skein module satisfy
  `∑ i, c i • [A ≫ D i ≫ B] = 0`.
* `RibbonSkein.mk_cubeGraph_comp_coupon`: inside a graph, a piece drawn by an expression may be
  replaced by the coupon coloured by its evaluation.
* `RibbonSkein.mk_cubeGraph_comp_twist`, `RibbonSkein.mk_cubeGraph_comp_crossing_crossingInv`:
  the framing relation and the second Reidemeister move.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

section Figures

variable {V : Type u} [Category.{v} V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The parts of a union of two figures of a manifold in a set `K` and outside it, when the
second figure lies in `K` and the first one meets `K` only in points of the second: the part in
`K` is the second figure, and the part outside `K` is the part of the first figure there. -/
theorem ManifoldFigure.part_sup {F₀ F : ManifoldFigure V I M} {K : Set M}
    (hpt : ∀ z ∈ F.1, z.1 ∈ K) (hsq : ∀ w ∈ F.2, range w.1 ⊆ K)
    (hpt₀ : ∀ z ∈ F₀.1, z.1 ∈ K → z ∈ F.1) (hsq₀ : ∀ w ∈ F₀.2, Disjoint (range w.1) K) :
    (F₀ ⊔ F).part K = F ∧ (F₀ ⊔ F).part Kᶜ = F₀.part Kᶜ := by
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · ext z
    constructor
    · rintro ⟨hz | hz, hK⟩
      · exact hpt₀ z hz hK
      · exact hz
    · exact fun hz => ⟨Or.inr hz, hpt z hz⟩
  · ext w
    constructor
    · rintro ⟨hw | hw, x, hx, hK⟩
      · exact absurd hK (disjoint_left.1 (hsq₀ w hw) hx)
      · exact hw
    · exact fun hw => ⟨Or.inr hw, w.1 ⟨0, h0⟩, mem_range_self _, hsq w hw (mem_range_self _)⟩
  · ext z
    constructor
    · rintro ⟨hz | hz, hK⟩
      · exact ⟨hz, hK⟩
      · exact absurd (hpt z hz) hK
    · exact fun hz => ⟨Or.inl hz.1, hz.2⟩
  · ext w
    constructor
    · rintro ⟨hw | hw, x, hx, hK⟩
      · exact ⟨hw, x, hx, hK⟩
      · exact absurd (hsq w hw hx) hK
    · exact fun hw => ⟨Or.inl hw.1, hw.2⟩

/-- The image in a manifold of a union of two figures of space is the union of the images. -/
theorem Figure.image_sup (β : ℝ × ℝ × ℝ → M) (F G : Figure V) :
    Figure.image I β (F ⊔ G) = Figure.image I β F ⊔ Figure.image I β G := by
  refine Prod.ext (image_union _ _ _) ?_
  ext w
  constructor
  · rintro ⟨w₀, hw₀ | hw₀, h⟩
    · exact Or.inl ⟨w₀, hw₀, h⟩
    · exact Or.inr ⟨w₀, hw₀, h⟩
  · rintro (⟨w₀, hw₀, h⟩ | ⟨w₀, hw₀, h⟩)
    · exact ⟨w₀, Or.inl hw₀, h⟩
    · exact ⟨w₀, Or.inr hw₀, h⟩

/-- The image in a manifold of the image of a figure of space under a map `σ` of space is the
image of the figure under the composite map, when `σ` and the map `β` into the manifold are
differentiable. -/
theorem Figure.image_map {β : ℝ × ℝ × ℝ → M} {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hβ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I β) (hσ : Differentiable ℝ σ) (F : Figure V) :
    Figure.image I β (F.map σ) = Figure.image I (β ∘ σ) F := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z _ => sigma_tangent_ext rfl ?_
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (mfderiv_comp_apply_of_eq rfl (hβ _) (hσ _) _).symm
    · exact (mfderiv_comp_apply_of_eq rfl (hβ _) (hσ _) _).symm
  · ext w
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩
      exact ⟨w₀, hw₀, h⟩
    · rintro ⟨w₀, hw₀, h⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩

end Figures

section Space

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The map of space onto the slab of the heights between `1 / 2` and `3 / 4`, where the height
`t` becomes `1 / 2 + t / 4`: the retraction of the cube onto its lower half followed by the
retraction onto its upper half.  It is where the middle expression of a stack `A ≫ (D ≫ B)`
of three expressions is drawn. -/
def slab (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeeze true (squeeze false p)

theorem slab_apply (p : ℝ × ℝ × ℝ) : slab p = (p.1, p.2.1, 1 / 2 + p.2.2 / 4) := by
  simp only [slab, squeeze, level, if_true, Bool.false_eq_true, if_false]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (1 + (0 + p.2.2) / 2) / 2 = 1 / 2 + p.2.2 / 4
  ring

/-- A point of space lies in the closed cube when its three coordinates lie in `[0, 1]`. -/
theorem mem_Icc_space_iff {p : ℝ × ℝ × ℝ} :
    p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1 := by
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  tauto

/-- The retractions of the cube onto its halves carry the closed cube into itself. -/
theorem squeeze_mem_Icc (top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    squeeze top p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  rw [mem_Icc_space_iff] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩
  show (level top + p.2.2) / 2 ∈ Icc (0 : ℝ) 1
  have h := hp.2.2
  cases top <;> simp only [level, if_true, Bool.false_eq_true, if_false, mem_Icc] at h ⊢ <;>
    constructor <;> linarith

namespace Diagram

variable {A B : Boundary C}

/-- The points of the ribbons of a ribbon diagram lie in the closed cube, and its squares in the
open cube. -/
theorem figure_subset_cube (D : Diagram A B) :
    (∀ z ∈ D.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ D.figure.2, ∀ q, w.1 q ∈ openCube := by
  refine ⟨fun z hz => ?_, ?_⟩
  · have h := D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure hz)
    rw [mem_Icc_space_iff]
    exact ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, h.2⟩
  · rintro _ ⟨c, rfl⟩ q
    exact D.plaque_mem_openCube c q q.2

end Diagram

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of vertical ribbons over a boundary is unchanged when a point of it is moved to
another height and the heights of its tangent and framing vectors are multiplied by a positive
number. -/
theorem Boundary.mem_cylinder_of_mem_cylinder (P : Boundary C)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ P.cylinder.1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    ((z.1.1, z.1.2.1, t), (z.2.1.1, z.2.1.2.1, c * z.2.1.2.2),
      (z.2.2.1.1, z.2.2.1.2.1, c * z.2.2.1.2.2), z.2.2.2) ∈ P.cylinder.1 := by
  obtain ⟨a, ha, t₀, -, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨a, ha, t, ht, c * x, mul_pos hc hx, y, hy, c * w, by simp only [mul_assoc]⟩

namespace Diagram

variable {X Y Z : Boundary C}

/-- In a stack `A ≫ (D ≫ B)`, the ribbons of the lower diagram `A` reach the slab of the middle
diagram `D` only at its bottom, in points of the ribbons of `D`. -/
theorem mem_map_slab_of_mem_map_squeeze_false (EA : Diagram X Y) (ED : Diagram Y Z)
    {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hp : p ∈ (EA.figure.map (squeeze false)).1) (h : 1 / 2 ≤ p.1.2.2) :
    p ∈ ((ED.figure.map (squeeze false)).map (squeeze true)).1 := by
  rw [Figure.map_squeeze] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨δ, hδ, -, -, -, hA, -, -⟩ := EA.exists_collar
  obtain ⟨δ', hδ', -, -, hD, -, -, -⟩ := ED.exists_collar
  have hq1 : q.1.2.2 = 1 := by
    have h1 : (level false + q.1.2.2) / 2 = q.1.2.2 / 2 := by simp [level]
    have h2 : 1 / 2 ≤ (level false + q.1.2.2) / 2 := h
    have h3 := (mem_Icc_space_iff.1 (EA.figure_subset_cube.1 q hq)).2.2.2
    linarith
  have hcyl := hA q hq (by linarith)
  have hq' := hD _ (Y.mem_cylinder_of_mem_cylinder hcyl (t := 0) ⟨le_rfl, zero_le_one⟩
    (c := 2) two_pos) hδ'.le
  rw [Figure.map_squeeze, Figure.map_squeeze]
  refine ⟨_, ⟨_, hq', rfl⟩, ?_⟩
  simp only [squeeze, level, squeezeL_apply, hq1, if_true, Bool.false_eq_true, if_false]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_))
    (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl))
  · norm_num
  · show 2 * q.2.1.2.2 / 2 / 2 = q.2.1.2.2 / 2
    ring
  · show 2 * q.2.2.1.2.2 / 2 / 2 = q.2.2.1.2.2 / 2
    ring

/-- In a stack `A ≫ (D ≫ B)`, the ribbons of the upper diagram `B` reach the slab of the middle
diagram `D` only at its top, in points of the ribbons of `D`. -/
theorem mem_map_slab_of_mem_map_squeeze_true (ED : Diagram X Y) (EB : Diagram Y Z)
    {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hp : p ∈ ((EB.figure.map (squeeze true)).map (squeeze true)).1) (h : p.1.2.2 ≤ 3 / 4) :
    p ∈ ((ED.figure.map (squeeze false)).map (squeeze true)).1 := by
  rw [Figure.map_squeeze, Figure.map_squeeze] at hp
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
  obtain ⟨δ, hδ, -, hB, -, -, -, -⟩ := EB.exists_collar
  obtain ⟨δ', hδ', -, -, -, -, hD, -⟩ := ED.exists_collar
  have hq0 : q.1.2.2 = 0 := by
    have h1 : (level true + (level true + q.1.2.2) / 2) / 2 = 3 / 4 + q.1.2.2 / 4 := by
      simp only [level, if_true]
      ring
    have h2 : (level true + (level true + q.1.2.2) / 2) / 2 ≤ 3 / 4 := h
    have h3 := (mem_Icc_space_iff.1 (EB.figure_subset_cube.1 q hq)).2.2.1
    linarith
  have hcyl := hB q hq (by linarith)
  have hq' := hD _ (Y.mem_cylinder_of_mem_cylinder hcyl (t := 1) ⟨zero_le_one, le_rfl⟩
    (c := 1) one_pos) (by linarith)
  rw [Figure.map_squeeze, Figure.map_squeeze]
  refine ⟨_, ⟨_, hq', rfl⟩, ?_⟩
  simp only [squeeze, level, squeezeL_apply, hq0, if_true, Bool.false_eq_true, if_false, one_mul]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  norm_num

end Diagram

/-- The figure drawn by a stack `A ≫ (D ≫ B)` of three expressions in elementary graphs: the
figures of `A` and `B`, retracted to the lower half of the cube and to its top quarter, and the
figure of `D` in the slab between them. -/
theorem _root_.RibbonDiagramB.figure_comp_comp {P X Y Q : FreeMonoidalCategory (C × Bool)}
    (A : RibbonDiagramB C P X) (D : RibbonDiagramB C X Y) (B : RibbonDiagramB C Y Q) :
    (A.comp (D.comp B)).figure =
      (A.figure.map (squeeze false) ⊔ (B.figure.map (squeeze true)).map (squeeze true)) ⊔
        D.figure.map slab := by
  have hst : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  have hsf : Differentiable ℝ (squeeze false) :=
    (contDiff_squeeze false).differentiable (by simp)
  have hslab : (D.figure.map (squeeze false)).map (squeeze true) = D.figure.map slab :=
    Figure.map_map hsf hst D.figure
  rw [← hslab]
  show A.figure.map (squeeze false) ⊔
    (D.figure.map (squeeze false) ⊔ B.figure.map (squeeze true)).map (squeeze true) = _
  rw [Figure.map_sup, sup_left_comm, sup_comm ((D.figure.map (squeeze false)).map _)]

/-- **The outer parts of a stack of three expressions.**  In a stack `A ≫ (D ≫ B)` the figures
of `A` and `B`, retracted to their places, lie in the closed cube.  Their ribbons meet the slab
of the middle expression only at its bottom and at its top, in points of the ribbons of every
expression `D` between the rows where `A` ends and `B` begins, and their squares do not meet
the slab. -/
theorem _root_.RibbonDiagramB.stack_outer {P X Y Q : FreeMonoidalCategory (C × Bool)}
    (A : RibbonDiagramB C P X) (B : RibbonDiagramB C Y Q) :
    (∀ z ∈ (A.figure.map (squeeze false) ⊔ (B.figure.map (squeeze true)).map (squeeze true)).1,
        z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      (∀ w ∈ (A.figure.map (squeeze false) ⊔
          (B.figure.map (squeeze true)).map (squeeze true)).2,
        range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      (∀ D : RibbonDiagramB C X Y,
        ∀ z ∈ (A.figure.map (squeeze false) ⊔
            (B.figure.map (squeeze true)).map (squeeze true)).1,
          z.1 ∈ slab '' Icc 0 1 → z ∈ (D.figure.map slab).1) ∧
      ∀ w ∈ (A.figure.map (squeeze false) ⊔
          (B.figure.map (squeeze true)).map (squeeze true)).2,
        Disjoint (range w.1) (slab '' Icc 0 1) := by
  obtain ⟨ΛA, hΛA⟩ := A.isDrawn
  obtain ⟨ΛB, hΛB⟩ := B.isDrawn
  rw [← hΛA, ← hΛB]
  have hst : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  have hsf : Differentiable ℝ (squeeze false) :=
    (contDiff_squeeze false).differentiable (by simp)
  have hslab : ∀ F : Figure C, (F.map (squeeze false)).map (squeeze true) = F.map slab :=
    fun F => Figure.map_map hsf hst F
  have hcubeA := ΛA.figure_subset_cube
  have hcubeB := ΛB.figure_subset_cube
  have hheight : ∀ u : ℝ × ℝ × ℝ, u ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
      1 / 2 ≤ (slab u).2.2 ∧ (slab u).2.2 ≤ 3 / 4 := by
    intro u hu
    have := (mem_Icc_space_iff.1 hu).2.2
    rw [slab_apply]
    constructor <;> simp only <;> linarith [this.1, this.2]
  have hopen : ∀ p : ℝ × ℝ × ℝ, p ∈ openCube → p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp =>
    interior_subset (openCube_subset_interior_cube hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro z (hz | hz)
    · rw [Figure.map_squeeze] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      exact squeeze_mem_Icc false (hcubeA.1 q hq)
    · rw [Figure.map_squeeze, Figure.map_squeeze] at hz
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hz
      exact squeeze_mem_Icc true (squeeze_mem_Icc true (hcubeB.1 q hq))
  · rintro w (hw | hw) x ⟨q, rfl⟩
    · rw [Figure.map_squeeze] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      exact squeeze_mem_Icc false (hopen _ (hcubeA.2 w₀ hw₀ q))
    · rw [Figure.map_squeeze, Figure.map_squeeze] at hw
      obtain ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩ := hw
      exact squeeze_mem_Icc true (squeeze_mem_Icc true (hopen _ (hcubeB.2 w₀ hw₀ q)))
  · rintro D z (hz | hz) ⟨u, hu, huz⟩
    · obtain ⟨ΛD, hΛD⟩ := D.isDrawn
      rw [← hslab, ← hΛD]
      exact ΛA.mem_map_slab_of_mem_map_squeeze_false ΛD hz (by rw [← huz]; exact (hheight u hu).1)
    · obtain ⟨ΛD, hΛD⟩ := D.isDrawn
      rw [← hslab, ← hΛD]
      exact ΛD.mem_map_slab_of_mem_map_squeeze_true ΛB hz (by rw [← huz]; exact (hheight u hu).2)
  · rintro w (hw | hw)
    · rw [Figure.map_squeeze] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
      have h1 := (hheight u hu).1
      have h2 := (hcubeA.2 w₀ hw₀ q).2.2
      have h3 : (slab u).2.2 = (level false + (w₀.1 q).2.2) / 2 := congrArg (fun p => p.2.2) huq
      simp only [level, Bool.false_eq_true, if_false] at h3
      linarith
    · rw [Figure.map_squeeze, Figure.map_squeeze] at hw
      obtain ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩ := hw
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
      have h1 := (hheight u hu).2
      have h2 := (hcubeB.2 w₀ hw₀ q).2.1
      have h3 : (slab u).2.2 = (level true + (level true + (w₀.1 q).2.2) / 2) / 2 :=
        congrArg (fun p => p.2.2) huq
      simp only [level, if_true] at h3
      linarith

end Space

section Cube

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-- The slab is smooth. -/
theorem contDiff_slab : ContDiff ℝ ∞ slab :=
  (contDiff_squeeze true).comp (contDiff_squeeze false)

/-- The slab of an oriented coordinate cube is an oriented coordinate cube. -/
theorem IsOrientedCube.comp_slab (h : IsOrientedCube o β) : IsOrientedCube o (β ∘ slab) := by
  have hd : Differentiable ℝ slab := contDiff_slab.differentiable (by simp)
  refine ⟨h.1.comp contDiff_slab.contMDiff, fun p => ?_, ?_⟩
  · refine (h.2.1 (slab p)).comp (preservesAt_space_of_det3_pos ?_)
      ((h.1 _).mdifferentiableAt (by simp)) (hd p).mdifferentiableAt
    have hf : fderiv ℝ slab p = squeezeL.comp squeezeL := by
      show fderiv ℝ (squeeze true ∘ squeeze false) p = _
      rw [fderiv_comp p ((contDiff_squeeze true).differentiable (by simp) _)
        ((contDiff_squeeze false).differentiable (by simp) _), fderiv_squeeze, fderiv_squeeze]
    rw [hf]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_squeezeL, det3_squeezeL]
    norm_num [det3]
  · exact h.2.2.comp ((squeeze_injective true).comp (squeeze_injective false)).injOn
      fun p hp => squeeze_mem_Icc true (squeeze_mem_Icc false hp)

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-- **Relations in a smaller cube.**  Let `β` parametrise an oriented coordinate cube of the
manifold and let `σ` be a map of the closed cube into itself such that `β ∘ σ` parametrises an
oriented coordinate cube.  Let `G` be a figure in the closed cube which meets the image of `σ`
only in points of its ribbons which, for every `i`, are points of the figure drawn by the
expression `D i` in the cube `σ`.  If the evaluations of the expressions satisfy
`∑ i, c i • F(D i) = 0`, the images under `β` of the figures `G ⊔ σ(D i)` form an instance of
the skein relation in the cube `β ∘ σ`. -/
theorem isCubeRelation_image_sup (hθ : TensorCat.IsRibbon θ) {n : ℕ} {c : Fin n → k}
    (hβ : IsOrientedCube o β) {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hσ : IsOrientedCube o (β ∘ σ))
    (hσd : Differentiable ℝ σ)
    (hσc : MapsTo σ (Icc 0 1) (Icc 0 1)) {G : Figure V}
    (hG : ∀ z ∈ G.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hG' : ∀ w ∈ G.2, range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1)
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (hpt : ∀ i, ∀ z ∈ G.1, z.1 ∈ σ '' Icc 0 1 → z ∈ ((D i).figure.map σ).1)
    (hsq : ∀ w ∈ G.2, Disjoint (range w.1) (σ '' Icc 0 1))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsCubeRelation θ o c (fun i => Figure.image I β (G ⊔ (D i).figure.map σ)) (β ∘ σ) D := by
  have hβd : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I β := fun p => (hβ.1 p).mdifferentiableAt (by simp)
  have hfig : ∀ i, Figure.image I β (G ⊔ (D i).figure.map σ) =
      Figure.image I β G ⊔ Figure.image I (β ∘ σ) (D i).figure := fun i => by
    rw [Figure.image_sup, Figure.image_map hβd hσd]
  have key : ∀ i, ManifoldFigure.part
        (Figure.image I β G ⊔ Figure.image I (β ∘ σ) (D i).figure) ((β ∘ σ) '' Icc 0 1) =
          Figure.image I (β ∘ σ) (D i).figure ∧
      ManifoldFigure.part
        (Figure.image I β G ⊔ Figure.image I (β ∘ σ) (D i).figure) ((β ∘ σ) '' Icc 0 1)ᶜ =
          ManifoldFigure.part (Figure.image I β G) ((β ∘ σ) '' Icc 0 1)ᶜ := by
    intro i
    obtain ⟨Λ, hΛ⟩ := (D i).isDrawn
    have hcube := Λ.figure_subset_cube
    rw [hΛ] at hcube
    refine ManifoldFigure.part_sup ?_ ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.1, hcube.1 z hz, rfl⟩
    · rintro w ⟨w₀, hw₀, -, hs⟩ x hx
      rw [hs.range_eq] at hx
      obtain ⟨q, rfl⟩ := hx
      exact ⟨w₀.1 q, interior_subset (openCube_subset_interior_cube (hcube.2 w₀ hw₀ q)), rfl⟩
    · rintro _ ⟨g, hg, rfl⟩ ⟨u, hu, hug⟩
      have hgu : σ u = g.1 := hβ.2.2 (hσc hu) (hG g hg) hug
      rw [← Figure.image_map hβd hσd]
      exact ⟨g, hpt i g hg ⟨u, hu, hgu⟩, rfl⟩
    · rintro w ⟨w₀, hw₀, -, hs⟩
      rw [hs.range_eq]
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
      have hqu : σ u = w₀.1 q := hβ.2.2 (hσc hu) (hG' w₀ hw₀ (mem_range_self q)) huq
      exact disjoint_left.1 (hsq w₀ hw₀) (mem_range_self q) ⟨u, hu, hqu⟩
  refine ⟨hθ, hσ, fun i j => ?_, fun i => ?_, h⟩
  · simp only [hfig]
    rw [(key i).2, (key j).2]
  · simp only [hfig]
    exact (key i).1

end Cube

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-! ### Graphs drawn in an oriented coordinate cube -/

/-- A closed ribbon diagram of the cube lies in the interior of the closed cube. -/
theorem support_subset_interior_cube
    (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    Λ.support ⊆ interior (Icc 0 1) := by
  rintro p (hp | hp)
  · obtain ⟨_, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
    refine openCube_subset_interior_cube (Λ.strand_mem_openCube ρ s hs fun e he => ?_)
    obtain ⟨top, a, ha, -⟩ := Λ.free_end (ρ, e) he
    cases top
    · rw [if_neg (by simp), Boundary.empty_pts] at ha
      exact (notMem_empty a ha).elim
    · rw [if_pos rfl, Boundary.empty_pts] at ha
      exact (notMem_empty a ha).elim
  · obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
    exact openCube_subset_interior_cube (Λ.plaque_mem_openCube c q hq)

/-- The drawing of a closed ribbon diagram of the cube in an oriented coordinate cube of a
manifold: the diagram, with the interior of the cube as its domain and the parametrisation of
the coordinate cube as its embedding. -/
def cubeDrawing (hβ : IsOrientedCube o β)
    (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty) : InManifold.Drawing V o :=
  InManifold.Drawing.mk Λ (interior (Icc 0 1)) β isOpen_interior (support_subset_interior_cube Λ)
    hβ.1.contMDiffOn (hβ.2.2.mono interior_subset) fun p _ => hβ.2.1 p

/-- The ribbon graph drawn in the oriented coordinate cube `β` of a manifold by an expression
in elementary graphs without free ends: the image under `β` of the figure that the expression
draws in the cube, which is the figure of a ribbon diagram (`RibbonDiagramB.isDrawn`). -/
def cubeGraph (hβ : IsOrientedCube o β)
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    InManifold V o :=
  (cubeDrawing hβ (Classical.choose D.isDrawn)).graph

/-- The figure of the ribbon graph drawn in an oriented coordinate cube by a closed expression
is the image of the figure drawn by the expression. -/
theorem figure_cubeGraph (hβ : IsOrientedCube o β)
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (cubeGraph hβ D).figure = Figure.image I β D.figure :=
  congrArg (Figure.image I β) (Classical.choose_spec D.isDrawn)

/-- In space, with the identity as coordinate cube, the graph drawn in the cube by a closed
expression is the graph drawn in space by the expression. -/
theorem cubeGraph_id
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hD : D.IsDrawn) :
    cubeGraph isOrientedCube_id D = drawnGraph D hD :=
  InManifold.ext_figure ((figure_cubeGraph _ D).trans (figure_drawnGraph D hD).symm)

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-! ### Relations between stacks of three expressions -/

/-- **Local skein relations.**  Let `β` parametrise an oriented coordinate cube of the manifold.
Let `A` be an expression from the empty row to a row `X`, let `B` be an expression from a row
`Y` to the empty row, and let `D 0, …, D (n - 1)` be expressions from `X` to `Y`.  If the
evaluations of the `D i` satisfy `∑ i, c i • F(D i) = 0`, the graphs drawn in the cube `β` by
the stacks `A ≫ D i ≫ B` form an instance of the skein relation, in the slab of the cube `β`
where the `D i` are drawn: the graphs agree outside the slab, where they are drawn by `A` and
`B`, and their ribbons cross the bottom and the top of the slab in the points of `X` and
`Y`. -/
theorem isRelationInstance_cubeGraph_comp (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (hβ : IsOrientedCube o β) {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) (D : Fin n → RibbonDiagramB V X Y)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsRelationInstance θ o c (fun i => cubeGraph hβ (A.comp ((D i).comp B))) (β ∘ slab) D := by
  have hsd : Differentiable ℝ slab := contDiff_slab.differentiable (by simp)
  have hfig : ∀ i, (cubeGraph hβ (A.comp ((D i).comp B))).figure =
      Figure.image I β ((A.figure.map (squeeze false) ⊔
        (B.figure.map (squeeze true)).map (squeeze true)) ⊔ (D i).figure.map slab) := fun i => by
    rw [figure_cubeGraph, RibbonDiagramB.figure_comp_comp]
  obtain ⟨hG, hG', hpt, hsq⟩ := RibbonDiagramB.stack_outer A B
  have key := isCubeRelation_image_sup hθ (c := c) (D := D) hβ hβ.comp_slab hsd
    (fun p hp => squeeze_mem_Icc true (squeeze_mem_Icc false hp)) hG hG' (fun i => hpt (D i))
    hsq h
  exact ⟨hθ, key.2.1, fun i j => by simpa only [hfig] using key.2.2.1 i j,
    fun i => by simpa only [hfig] using key.2.2.2.1 i, key.2.2.2.2⟩

/-- The classes in the skein module of the graphs drawn in an oriented coordinate cube by the
stacks `A ≫ D i ≫ B` satisfy every linear relation that the evaluations of the middle
expressions `D i` satisfy. -/
theorem sum_smul_mk_cubeGraph_comp (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (hβ : IsOrientedCube o β) {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) (D : Fin n → RibbonDiagramB V X Y)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • skeinModule.mk k θ (cubeGraph hβ (A.comp ((D i).comp B))) = 0 :=
  skeinModule.sum_smul_mk_eq_zero (isRelationInstance_cubeGraph_comp hθ c hβ A B D h)

/-- If the evaluation of an expression `D` is a multiple of the evaluation of an expression
`D'` between the same rows, the class in the skein module of a graph drawn by a stack
`A ≫ D ≫ B` is the same multiple of the class of the graph drawn by `A ≫ D' ≫ B`. -/
theorem mk_cubeGraph_comp_eq_smul (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) {D D' : RibbonDiagramB V X Y} (a : k)
    (h : RibbonDiagramB.eval θ D = a • RibbonDiagramB.eval θ D') :
    skeinModule.mk k θ (cubeGraph hβ (A.comp (D.comp B))) =
      a • skeinModule.mk k θ (cubeGraph hβ (A.comp (D'.comp B))) := by
  have key := sum_smul_mk_cubeGraph_comp hθ ![1, -a] hβ A B ![D, D']
    (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, h]
      exact add_neg_cancel _)
  rw [Fin.sum_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul] at key
  exact add_neg_eq_zero.1 key

/-- If two expressions between the same rows have the same evaluation, the graphs drawn by the
stacks `A ≫ D ≫ B` and `A ≫ D' ≫ B` have the same class in the skein module. -/
theorem mk_cubeGraph_comp_eq (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) {D D' : RibbonDiagramB V X Y}
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D') :
    skeinModule.mk k θ (cubeGraph hβ (A.comp (D.comp B))) =
      skeinModule.mk k θ (cubeGraph hβ (A.comp (D'.comp B))) := by
  have h' : RibbonDiagramB.eval θ D = (1 : k) • RibbonDiagramB.eval θ D' := by rw [one_smul, h]
  have key := mk_cubeGraph_comp_eq_smul hθ hβ A B (1 : k) h'
  rwa [one_smul] at key

/-- If the evaluation of an expression `D` is a linear combination of the evaluations of two
expressions `D₁` and `D₂` between the same rows, the class in the skein module of a graph drawn
by a stack `A ≫ D ≫ B` is the same combination of the classes of the graphs drawn by
`A ≫ D₁ ≫ B` and `A ≫ D₂ ≫ B`. -/
theorem mk_cubeGraph_comp_eq_add (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) {D D₁ D₂ : RibbonDiagramB V X Y}
    (a₁ a₂ : k)
    (h : RibbonDiagramB.eval θ D = a₁ • RibbonDiagramB.eval θ D₁ + a₂ • RibbonDiagramB.eval θ D₂) :
    skeinModule.mk k θ (cubeGraph hβ (A.comp (D.comp B))) =
      a₁ • skeinModule.mk k θ (cubeGraph hβ (A.comp (D₁.comp B))) +
        a₂ • skeinModule.mk k θ (cubeGraph hβ (A.comp (D₂.comp B))) := by
  have key := sum_smul_mk_cubeGraph_comp hθ ![1, -a₁, -a₂] hβ A B ![D, D₁, D₂]
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_smul, neg_smul, h]
      abel)
  rw [Fin.sum_univ_three] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_smul, neg_smul] at key
  rw [← sub_eq_zero, ← key]
  abel

/-! ### Relations of every skein module -/

/-- **A piece of a graph is the coupon of its evaluation.**  Inside a graph, the piece drawn by
an expression `D` may be replaced by the coupon coloured by the evaluation of `D`, with the same
legs, without changing the class of the graph in the skein module. -/
theorem mk_cubeGraph_comp_coupon (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) (D : RibbonDiagramB V X Y) :
    skeinModule.mk k θ (cubeGraph hβ (A.comp (D.comp B))) =
      skeinModule.mk k θ (cubeGraph hβ
        (A.comp ((RibbonDiagramB.coupon X Y (RibbonDiagramB.eval θ D)).comp B))) :=
  mk_cubeGraph_comp_eq hθ hβ A B rfl

/-- **The framing relation.**  If the twist of the category acts on the object of a row `X` as
the multiplication by `a`, a full twist of the ribbons of `X` inside a graph multiplies its
class in the skein module by `a`. -/
theorem mk_cubeGraph_comp_twist (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V X FreeMonoidalCategory.unit) (a : k)
    (h : θ.hom.app (RibbonDiagramB.obj X) = a • 𝟙 (RibbonDiagramB.obj X)) :
    skeinModule.mk k θ (cubeGraph hβ (A.comp ((RibbonDiagramB.twist X).comp B))) =
      a • skeinModule.mk k θ (cubeGraph hβ (A.comp ((RibbonDiagramB.id X).comp B))) :=
  mk_cubeGraph_comp_eq_smul hθ hβ A B a h

/-- **The second Reidemeister move.**  A crossing of the ribbons of two rows followed by the
inverse crossing can be removed from a graph without changing its class in the skein module:
this is an instance of the skein relation, whatever the ribbon category. -/
theorem mk_cubeGraph_comp_crossing_crossingInv (hθ : TensorCat.IsRibbon θ)
    (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit (X.tensor Y))
    (B : RibbonDiagramB V (X.tensor Y) FreeMonoidalCategory.unit) :
    skeinModule.mk k θ (cubeGraph hβ
        (A.comp (((RibbonDiagramB.crossing X Y).comp (RibbonDiagramB.crossingInv X Y)).comp B))) =
      skeinModule.mk k θ (cubeGraph hβ (A.comp ((RibbonDiagramB.id (X.tensor Y)).comp B))) :=
  mk_cubeGraph_comp_eq hθ hβ A B (β_ (RibbonDiagramB.obj X) (RibbonDiagramB.obj Y)).hom_inv_id

end RibbonSkein

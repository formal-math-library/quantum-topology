/-
The figures of expressions at the points of the cube.
-/
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.Supplements.OrbifoldSphere.FigureParts
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.Skein.RibbonSkein.Space

/-!
# Figures at a point

The figure of a ribbon diagram at a point of the cube: the points of ribbons and the squares there.
A stack or a juxtaposition of two diagrams shows at each point of its halves what the two diagrams
show there, also where the halves meet.

## Main results

* `RibbonDiagramB.inside_comp_lower`, `RibbonDiagramB.inside_comp_upper`: stacks at the points of
  their halves.
* `RibbonDiagramB.inside_tensor_left`, `RibbonDiagramB.inside_tensor_right`: juxtapositions at the
  points of their halves.
* `RibbonDiagramB.part_cube_eq_iff`: a figure in a manifold shows a diagram in a cube if and only if
  it does so at all points of the cube.
-/

open CategoryTheory Set RibbonGraphB Supplements
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The closed cube has unique derivatives. -/
theorem uniqueDiffOn_cube : UniqueDiffOn ℝ (Icc (0 : ℝ × ℝ × ℝ) 1) := by
  rw [Icc_prod_eq, Icc_prod_eq]
  exact (uniqueDiffOn_Icc zero_lt_one).prod
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one))

/-- The image of a figure in the cube depends only on the map of the cube. -/
theorem Figure.image_eq_of_eqOn {ψ ψ' : ℝ × ℝ × ℝ → M} {F : Figure C}
    (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ) (hψ' : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ')
    (h : EqOn ψ ψ' (Icc 0 1)) (h1 : ∀ z ∈ F.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h2 : ∀ w ∈ F.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    Figure.image I ψ F = Figure.image I ψ' F := by
  refine Prod.ext (Set.image_congr fun z hz => ?_) ?_
  · have hu := (uniqueDiffOn_cube z.1 (h1 z hz)).uniqueMDiffWithinAt
    have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 : ℝ × ℝ × ℝ →L[ℝ] E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z.1 :=
      (mfderivWithin_eq_mfderiv hu (hψ z.1)).symm.trans ((mfderivWithin_congr (fun x hx => h hx)
        (h (h1 z hz))).trans (mfderivWithin_eq_mfderiv hu (hψ' z.1)))
    exact sigma_tangent_ext (h (h1 z hz)) (Prod.ext (DFunLike.congr_fun e _)
      (Prod.ext (DFunLike.congr_fun e _) rfl))
  · ext w
    exact exists_congr fun w₀ => and_congr_right fun hw₀ => by
      rw [show ψ ∘ w₀.1 = ψ' ∘ w₀.1 from funext fun q => h (h2 w₀ hw₀ q)]

/-- Vertical ribbons are the same at all heights. -/
theorem Boundary.mem_cylinder_of_mem {A : Boundary C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ A.cylinder.1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ((z.1.1, z.1.2.1, t), z.2) ∈ A.cylinder.1 := by
  obtain ⟨a, ha, -, -, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩

/-- The image of a figure at the image of a point, with another figure that shows nothing new
there. -/
theorem inside_map_sup {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Function.Injective h) {p : ℝ × ℝ × ℝ}
    (S T : Figure C) (h1 : ∀ z ∈ T.1, z.1 = h p → z ∈ (S.map h).1)
    (h2 : ∀ w ∈ T.2, ∀ q, w.1 q ≠ h p) :
    inside {h p} (S.map h ⊔ T) = (inside {p} S).map h := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨hz, hp⟩
    obtain ⟨y, hy, rfl⟩ : z ∈ (S.map h).1 := hz.elim id fun hz => h1 z hz hp
    exact ⟨y, ⟨hy, hh hp⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
    exact ⟨Or.inl ⟨y, hy, rfl⟩, mem_singleton_iff.2 (congrArg h (mem_singleton_iff.1 hp))⟩
  · rintro ⟨⟨y, hy, rfl⟩ | hw, _, ⟨q, rfl⟩, hq⟩
    · exact ⟨y, ⟨hy, _, ⟨q, rfl⟩, hh hq⟩, rfl⟩
    · exact absurd hq (h2 w hw q)
  · rintro ⟨y, ⟨hy, _, ⟨q, rfl⟩, hp⟩, rfl⟩
    exact ⟨Or.inl ⟨y, hy, rfl⟩, _, ⟨q, rfl⟩,
      mem_singleton_iff.2 (congrArg h (mem_singleton_iff.1 hp))⟩

/-- The points of the cube lie in its halves. -/
theorem squeeze_mem_cube (top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    squeeze top p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩ := hp
  have h3 : 0 ≤ p.2.2 := h3
  have h3' : p.2.2 ≤ 1 := h3'
  refine ⟨⟨h1, h2, ?_⟩, h1', h2', ?_⟩ <;> cases top <;> simp [squeeze, level] <;> linarith

/-- Vertical ribbons in a half of the cube. -/
theorem Boundary.inside_cylinder_squeeze (A : Boundary C) (top : Bool) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    inside {squeeze top p} A.cylinder = (inside {p} A.cylinder).map (squeeze top) := by
  have h0 : 0 ≤ p.2.2 := hp.1.2.2
  have h1 : p.2.2 ≤ 1 := hp.2.2.2
  rw [Figure.map_squeeze]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨fun h => h.1.elim, ?_⟩)
  · rintro ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, h⟩
    have h' : (a.1.1, a.1.2, t) = squeeze top p := h
    have e1 : a.1.1 = p.1 := congrArg (fun p => p.1) h'
    have e2 : a.1.2 = p.2.1 := congrArg (fun p => p.2.1) h'
    have e3 : t = (level top + p.2.2) / 2 := congrArg (fun p => p.2.2) h'
    refine ⟨_, ⟨⟨a, ha, p.2.2, ⟨h0, h1⟩, 2 * x, by positivity, y, hy, 2 * w, rfl⟩,
      Prod.ext e1 (Prod.ext e2 rfl)⟩, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl e3.symm)) ?_
    simp [squeezeL_apply]
    ring
  · rintro ⟨_, ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, h⟩, rfl⟩
    refine ⟨⟨a, ha, (level top + t) / 2, ?_, x / 2, by positivity, y, hy, w / 2, ?_⟩,
      mem_singleton_iff.2 (congrArg (squeeze top) (mem_singleton_iff.1 h))⟩
    · exact (squeeze_mem_cube top (p := (0, 0, t)) ⟨⟨le_rfl, le_rfl, ht.1⟩,
        zero_le_one, zero_le_one, ht.2⟩).elim fun h h' => ⟨h.2.2, h'.2.2⟩
    · refine Prod.ext rfl ?_
      simp [squeezeL_apply]
      ring
  · rintro ⟨_, h, -⟩
    exact h.1.elim

end RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)} {p : ℝ × ℝ × ℝ}

/-- A stack shows in its lower half what the lower diagram shows. -/
theorem inside_comp_lower (E : RibbonDiagramB C X Y) (F : RibbonDiagramB C Y Z)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    inside {squeeze false p} (E.comp F).figure = (inside {p} E.figure).map (squeeze false) := by
  have hp1 : p.2.2 ≤ 1 := hp.2.2.2
  refine inside_map_sup (squeeze_injective false) E.figure (F.figure.map (squeeze true)) ?_ ?_
  · rw [Figure.map_squeeze, Figure.map_squeeze]
    rintro _ ⟨y, hy, rfl⟩ h
    have h0 := (mem_slab_of_mem_figure F hy).2.1
    have h3 : (1 + y.1.2.2) / 2 = (0 + p.2.2) / 2 := congrArg (fun p => p.2.2) h
    have hy0 : y.1.2.2 = 0 := by linarith
    exact ⟨_, (mem_figure_iff_of_height_eq_level E true rfl).2 (Boundary.mem_cylinder_of_mem
      ((mem_figure_iff_of_height_eq_level F false hy0).1 hy) ⟨zero_le_one, le_rfl⟩),
      by simp [squeeze, level, hy0]⟩
  · rintro _ ⟨y, hy, rfl⟩ q h
    have h0 := (mem_openCube_of_mem_figure_snd F hy q).2.1
    have h3 : (1 + (y.1 q).2.2) / 2 = (0 + p.2.2) / 2 := congrArg (fun p => p.2.2) h
    linarith

/-- A stack shows in its upper half what the upper diagram shows. -/
theorem inside_comp_upper (E : RibbonDiagramB C X Y) (F : RibbonDiagramB C Y Z)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    inside {squeeze true p} (E.comp F).figure = (inside {p} F.figure).map (squeeze true) := by
  have hp0 : 0 ≤ p.2.2 := hp.1.2.2
  show inside _ (E.figure.map (squeeze false) ⊔ F.figure.map (squeeze true)) = _
  rw [sup_comm]
  refine inside_map_sup (squeeze_injective true) F.figure (E.figure.map (squeeze false)) ?_ ?_
  · rw [Figure.map_squeeze, Figure.map_squeeze]
    rintro _ ⟨y, hy, rfl⟩ h
    have h0 := (mem_slab_of_mem_figure E hy).2.2
    have h3 : (0 + y.1.2.2) / 2 = (1 + p.2.2) / 2 := congrArg (fun p => p.2.2) h
    have hy1 : y.1.2.2 = 1 := by linarith
    exact ⟨_, (mem_figure_iff_of_height_eq_level F false rfl).2 (Boundary.mem_cylinder_of_mem
      ((mem_figure_iff_of_height_eq_level E true hy1).1 hy) ⟨le_rfl, zero_le_one⟩),
      by simp [squeeze, level, hy1]⟩
  · rintro _ ⟨y, hy, rfl⟩ q h
    have h0 := (mem_openCube_of_mem_figure_snd E hy q).2.2
    have h3 : (0 + (y.1 q).2.2) / 2 = (1 + p.2.2) / 2 := congrArg (fun p => p.2.2) h
    linarith

/-- The retraction of the cube onto a half of the second coordinate. -/
theorem tube_half_apply (b : ℝ) (p : ℝ × ℝ × ℝ) :
    Block.tube (fun _ => Block.rect 0 1 b (1 / 2)) p = (p.1, b + p.2.1 / 2, p.2.2) := by
  simp [Block.tube, Block.app_rect, div_eq_inv_mul, mul_comm]

/-- A retraction of the cube onto a half is injective. -/
theorem tube_half_injective (b : ℝ) :
    Function.Injective (Block.tube fun _ => Block.rect 0 1 b (1 / 2)) := fun p q h => by
  rw [tube_half_apply, tube_half_apply] at h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (by linarith [h.2.1]) h.2.2)

/-- A juxtaposition shows in its left half what the left diagram shows. -/
theorem inside_tensor_left (E : RibbonDiagramB C X Y) (F : RibbonDiagramB C X' Y')
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    inside {Block.tube (fun _ => Block.lHalf) p} (E.tensor F).figure =
      (inside {p} E.figure).map (Block.tube fun _ => Block.lHalf) := by
  have hp1 : p.2.1 ≤ 1 := hp.2.2.1
  have key {q : ℝ × ℝ × ℝ} (hq : 0 < q.2.1) : Block.tube (fun _ => Block.rHalf) q ≠
      Block.tube (fun _ => Block.lHalf) p := fun h => by
    have h2 : 1 / 2 + q.2.1 / 2 = 0 + p.2.1 / 2 := congrArg (fun p => p.2.1)
      ((tube_half_apply (1 / 2) q).symm.trans (h.trans (tube_half_apply 0 p)))
    linarith
  refine inside_map_sup (tube_half_injective 0) E.figure
    (F.figure.map (Block.tube fun _ => Block.rHalf)) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ h
    exact absurd h (key (mem_slab_of_mem_figure F hy).1.1)
  · rintro _ ⟨y, hy, rfl⟩ q h
    exact key (mem_openCube_of_mem_figure_snd F hy q).1.2.1 h

/-- A juxtaposition shows in its right half what the right diagram shows. -/
theorem inside_tensor_right (E : RibbonDiagramB C X Y) (F : RibbonDiagramB C X' Y')
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    inside {Block.tube (fun _ => Block.rHalf) p} (E.tensor F).figure =
      (inside {p} F.figure).map (Block.tube fun _ => Block.rHalf) := by
  have hp0 : 0 ≤ p.2.1 := hp.1.2.1
  have key {q : ℝ × ℝ × ℝ} (hq : q.2.1 < 1) : Block.tube (fun _ => Block.lHalf) q ≠
      Block.tube (fun _ => Block.rHalf) p := fun h => by
    have h2 : 0 + q.2.1 / 2 = 1 / 2 + p.2.1 / 2 := congrArg (fun p => p.2.1)
      ((tube_half_apply 0 q).symm.trans (h.trans (tube_half_apply (1 / 2) p)))
    linarith
  show inside _ (E.figure.map (Block.tube fun _ => Block.lHalf) ⊔
    F.figure.map (Block.tube fun _ => Block.rHalf)) = _
  rw [sup_comm]
  refine inside_map_sup (tube_half_injective (1 / 2)) F.figure
    (E.figure.map (Block.tube fun _ => Block.lHalf)) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ h
    exact absurd h (key (mem_slab_of_mem_figure E hy).1.2)
  · rintro _ ⟨y, hy, rfl⟩ q h
    exact key (mem_openCube_of_mem_figure_snd E hy q).1.2.2 h

/-- The figure of a diagram lies in the cube. -/
theorem figure_subset_cube (E : RibbonDiagramB C X Y) :
    (∀ z ∈ E.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ E.figure.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨F, hF⟩ := E.isDrawn
  rw [← hF]
  exact ⟨F.figure_subset_cube.1, fun w hw q =>
    interior_subset (openCube_subset_interior_cube (F.figure_subset_cube.2 w hw q))⟩

/-- A diagram shows nothing on the left and right faces of the cube. -/
theorem inside_eq_bot (E : RibbonDiagramB C X Y) (hp : p.2.1 = 0 ∨ p.2.1 = 1) :
    inside {p} E.figure = ⊥ := by
  have key {q : ℝ × ℝ × ℝ} (hq : q.2.1 ∈ Ioo (0 : ℝ) 1) : q ≠ p := by
    rintro rfl
    exact hp.elim hq.1.ne' hq.2.ne
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => hz.elim⟩)
    (Set.ext fun w => ⟨?_, fun hw => hw.elim⟩)
  · exact key (mem_slab_of_mem_figure E hz.1).1 hz.2
  · rintro ⟨hw, _, ⟨q, rfl⟩, h⟩
    exact key (mem_openCube_of_mem_figure_snd E hw q).1.2 h

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {β : ℝ × ℝ × ℝ → M}

/-- **A figure shows a diagram in a cube if and only if it does so at every point of the cube.** -/
theorem part_cube_eq_iff (hβ : InjOn β (Icc 0 1)) (E : RibbonDiagramB C X Y)
    (G : ManifoldFigure C I M) :
    G.part (β '' Icc 0 1) = Figure.image I β E.figure ↔
      ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G.part {β p} = Figure.image I β (inside {p} E.figure) := by
  obtain ⟨h1, h2⟩ := E.figure_subset_cube
  have hI : ManifoldFigure.part (Figure.image I β E.figure) (β '' Icc 0 1) =
      Figure.image I β E.figure :=
    RibbonSkein.part_image_image h1 fun w hw => range_subset_iff.2 (h2 w hw)
  have key {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
      ManifoldFigure.part (Figure.image I β E.figure) {β p} =
        Figure.image I β (inside {p} E.figure) := by
    rw [part_image]
    congr 1
    refine Prod.ext (Set.ext fun z => and_congr_right fun hz => ?_)
      (Set.ext fun w => and_congr_right fun hw => ?_)
    · exact ⟨fun h => hβ (h1 z hz) hp h, fun h => congrArg β h⟩
    · exact ⟨fun ⟨x, ⟨q, hq⟩, hx⟩ => ⟨x, ⟨q, hq⟩, hβ (hq ▸ h2 w hw q) hp hx⟩,
        fun ⟨x, hq, hx⟩ => ⟨x, hq, congrArg β hx⟩⟩
  constructor
  · intro h p hp
    rw [← key hp, ← h, FurtherTheory.Orbifold.part_part_of_subset _
      (singleton_subset_iff.2 (mem_image_of_mem β hp))]
  · intro h
    refine (FurtherTheory.Orbifold.part_eq_of_forall ?_).trans hI
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨{β p}, rfl, (h p hp).trans (key hp).symm⟩

end RibbonDiagramB

end

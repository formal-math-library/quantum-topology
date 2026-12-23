/-
Linear relations between arbitrary ribbon diagrams drawn in a coordinate cube are skein relations,
after Gunningham, Jordan and Safronov, The finiteness conjecture for skein modules, Section 2.
-/
import Canon.Lemmas.RibbonGraph.Eval.RowStack
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Skein relations between arbitrary diagrams in a cube

* `RibbonGraphB.ManifoldFigure.part_part`, `RibbonGraphB.ManifoldFigure.part_compl`: the parts of
  a figure in a smaller set.
* `RibbonGraphB.Diagram.stack_outer`: the outer parts of a stack of three diagrams.
* `RibbonSkein.isRelationInstance_of_stack`: graphs which show stacks in a cube, with equal outer
  parts, form an instance of the skein relation in the slab of their middle parts.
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

/-- The part of a figure in a subset of `K` is a part of its part in `K`. -/
theorem ManifoldFigure.part_part (F : ManifoldFigure V I M) {K K' : Set M} (h : K' ⊆ K) :
    F.part K' = (F.part K).part K' :=
  Prod.ext (Set.ext fun _ => ⟨fun hz => ⟨⟨hz.1, h hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩)
    (Set.ext fun _ => ⟨fun hw => ⟨⟨hw.1, hw.2.mono (inter_subset_inter_right _ h)⟩, hw.2⟩,
      fun hw => ⟨hw.1.1, hw.2⟩⟩)

/-- The part of a figure outside a subset of `K` is determined by its parts in `K` and outside
`K`. -/
theorem ManifoldFigure.part_compl (F : ManifoldFigure V I M) {K K' : Set M} (h : K' ⊆ K) :
    F.part K'ᶜ = F.part Kᶜ ⊔ (F.part K).part K'ᶜ := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · by_cases hz : z.1 ∈ K
    · exact ⟨fun h' => Or.inr ⟨⟨h'.1, hz⟩, h'.2⟩, fun h' => h'.elim (fun h' => absurd hz h'.2)
        fun h' => ⟨h'.1.1, h'.2⟩⟩
    · exact ⟨fun h' => Or.inl ⟨h'.1, hz⟩, fun h' => h'.elim
        (fun h' => ⟨h'.1, fun hz' => hz (h hz')⟩) fun h' => ⟨h'.1.1, h'.2⟩⟩
  · constructor
    · rintro ⟨hw, x, hx, hK⟩
      by_cases hxK : x ∈ K
      · exact Or.inr ⟨⟨hw, x, hx, hxK⟩, x, hx, hK⟩
      · exact Or.inl ⟨hw, x, hx, hxK⟩
    · rintro (⟨hw, x, hx, hK⟩ | ⟨⟨hw, -⟩, hK⟩)
      · exact ⟨hw, x, hx, fun hx' => hK (h hx')⟩
      · exact ⟨hw, hK⟩

end Figures

section Stack

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The outer parts of a stack of three diagrams.** In a stack of diagrams `L`, `D` and `R` the
figures of `L` and `R` lie in the closed cube. Their ribbons meet the slab of `D` only at its
bottom and at its top, in points of the ribbons of `D`, and their squares do not meet it. -/
theorem Diagram.stack_outer {A X Y B : Boundary C} (L : Diagram A X) (R : Diagram Y B)
    {G : Figure C}
    (hG : G = L.figure.map (squeeze false) ⊔ (R.figure.map (squeeze true)).map (squeeze true)) :
    (∀ z ∈ G.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧ (∀ w ∈ G.2, range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      (∀ D : Diagram X Y, ∀ z ∈ G.1, z.1 ∈ slab '' Icc 0 1 → z ∈ (D.figure.map slab).1) ∧
      ∀ w ∈ G.2, Disjoint (range w.1) (slab '' Icc 0 1) := by
  subst hG
  have hL := L.figure_subset_cube
  have hR := R.figure_subset_cube
  have hs : ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 1 / 2 ≤ (slab u).2.2 ∧ (slab u).2.2 ≤ 3 / 4 := by
    intro u hu
    have := (mem_Icc_space_iff.1 hu).2.2
    rw [slab_apply]
    constructor <;> simp only <;> linarith [this.1, this.2]
  have ho : ∀ p ∈ openCube, p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp =>
    interior_subset (openCube_subset_interior_cube hp)
  simp only [Figure.map_squeeze]
  refine ⟨?_, ?_, fun D => ?_, ?_⟩
  · rintro _ (⟨q, hq, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    exacts [squeeze_mem_Icc false (hL.1 q hq),
      squeeze_mem_Icc true (squeeze_mem_Icc true (hR.1 q hq))]
  · rintro _ (⟨w, hw, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) _ ⟨q, rfl⟩
    exacts [squeeze_mem_Icc false (ho _ (hL.2 w hw q)),
      squeeze_mem_Icc true (squeeze_mem_Icc true (ho _ (hR.2 w hw q)))]
  · have hD : (D.figure.map (squeeze false)).map (squeeze true) = D.figure.map slab :=
      Figure.map_map ((contDiff_squeeze false).differentiable (by simp))
        ((contDiff_squeeze true).differentiable (by simp)) D.figure
    rw [← hD]
    rintro z (hz | hz) ⟨u, hu, huz⟩
    · refine L.mem_map_slab_of_mem_map_squeeze_false D ?_ (huz ▸ (hs u hu).1)
      rwa [Figure.map_squeeze]
    · refine D.mem_map_slab_of_mem_map_squeeze_true R ?_ (huz ▸ (hs u hu).2)
      rwa [Figure.map_squeeze, Figure.map_squeeze]
  · rintro _ (⟨w, hw, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) <;> refine disjoint_left.2 ?_ <;>
      rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩ <;> have h := congrArg (fun p => p.2.2) huq <;>
      simp only [Function.comp_apply, squeeze, level, if_true, Bool.false_eq_true, if_false] at h
    · linarith [(hs u hu).1, (hL.2 w hw q).2.2]
    · linarith [(hs u hu).2, (hR.2 w hw q).2.1]

end Stack

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}
  {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- Let ribbon graphs agree outside an oriented coordinate cube and show in it the stacks of `L`,
the drawing of an expression `D i`, and `R`. If the values of the expressions satisfy a linear
relation, the graphs form an instance of the skein relation in the slab of the expressions. -/
theorem isRelationInstance_of_stack (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β) {n : ℕ}
    (c : Fin n → k) (T : Fin n → InManifold V o) {A B : Boundary V}
    {X Y : FreeMonoidalCategory (V × Bool)} (L : Diagram A (RibbonDiagramB.boundary X))
    (R : Diagram (RibbonDiagramB.boundary Y) B) (D : Fin n → RibbonDiagramB V X Y)
    (hin : ∀ i, ManifoldFigure.part (T i).figure (β '' Icc 0 1) = Figure.image I β
      (L.figure.map (squeeze false) ⊔ ((D i).figure.map (squeeze false) ⊔
        R.figure.map (squeeze true)).map (squeeze true)))
    (hout : ∀ i j, ManifoldFigure.part (T i).figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (T j).figure (β '' Icc 0 1)ᶜ)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsRelationInstance θ o c T (β ∘ slab) D := by
  obtain ⟨hG, hG', hpt, hsq⟩ := L.stack_outer R rfl
  have hmap : MapsTo slab (Icc 0 1) (Icc 0 1) := fun p hp =>
    squeeze_mem_Icc true (squeeze_mem_Icc false hp)
  have hfig : ∀ i, L.figure.map (squeeze false) ⊔ ((D i).figure.map (squeeze false) ⊔
      R.figure.map (squeeze true)).map (squeeze true) =
      (L.figure.map (squeeze false) ⊔ (R.figure.map (squeeze true)).map (squeeze true)) ⊔
        (D i).figure.map slab := fun i => by
    have e : ((D i).figure.map (squeeze false)).map (squeeze true) = (D i).figure.map slab :=
      Figure.map_map ((contDiff_squeeze false).differentiable (by simp))
        ((contDiff_squeeze true).differentiable (by simp)) _
    rw [Figure.map_sup, e, sup_assoc, sup_comm ((D i).figure.map slab)]
  obtain ⟨-, hβ', hout', hin', -⟩ := isCubeRelation_image_sup hθ (c := c) hβ hβ.comp_slab
    (contDiff_slab.differentiable (by simp)) hmap hG hG'
    (fun i z hz hz' => by
      obtain ⟨Λ, hΛ⟩ := (D i).isDrawn
      exact hΛ ▸ hpt Λ z hz hz') hsq h
  have hsub : (β ∘ slab) '' Icc 0 1 ⊆ β '' Icc 0 1 := by
    rw [image_comp]
    exact image_mono hmap.image_subset
  refine ⟨hθ, hβ', fun i j => ?_, fun i => ?_, h⟩
  · rw [ManifoldFigure.part_compl _ hsub, ManifoldFigure.part_compl (T j).figure hsub, hin, hin,
      hout i j, hfig, hfig, hout' i j]
  · rw [ManifoldFigure.part_part _ hsub, hin, hfig, hin']

end RibbonSkein

end

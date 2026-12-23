/-
The values in a cube of a linear combination of diagrams do not depend on the expressions
chosen for the parts of the diagrams in the cube.
-/
import Canon.Lemmas.RibbonDiagram.EvalOfFigure
import Canon.Lemmas.RibbonDiagram.ZeroCoupon
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Surface.Skein

/-!
# Values in a cube

An embedded cube carries different figures of the closed cube to different figures over the
surface, and equal drawings of expressions in elementary graphs have equal values. So the
expressions drawn by the parts of some diagrams in a cube may be chosen freely: whether the
combination of their values vanishes depends on the diagrams and on the cube alone.

## Main results

* `RibbonGraphB.IsSurfaceCube.figure_eq_of_push_eq`: drawings pushed by one cube.
* `RibbonGraphB.IsSurfaceCube.sum_smul_eval_eq_zero_iff`: the choice of expressions is harmless.
* `RibbonGraphB.SurfaceDiagram.not_isCubeRelation_of_figure_eq_empty_of_zero`: the empty diagram
  and a diagram with a coupon coloured by zero satisfy no relation with a unit coefficient at
  the empty one.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
  {ε : ℝ × ℝ × ℝ → M × ℝ}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The differential of an embedded cube is injective at every point of the cube. -/
theorem IsSurfaceCube.spaceDeriv_injective (hε : IsSurfaceCube U ε) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : Function.Injective (spaceDeriv ε x) := by
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (ε y).1) x
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp A).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp A).prod (fderiv ℝ (fun y => (ε y).2) x))
  exact injective_of_det3_pos L (hε.2.2.2 x hx).2.2

/-- The points and the squares of a diagram over the square lie in the closed cube. -/
theorem Diagram.mem_Icc_of_mem_figure {A B : Boundary C} (E : Diagram A B) :
    (∀ z ∈ E.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ E.figure.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  refine ⟨fun z hz => ?_, fun w hw q =>
    openCube_subset_Icc (E.range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩)⟩
  rcases E.mem_openCube_or_vertical_of_mem_figure hz with h | ⟨h, h', -⟩
  · exact openCube_subset_Icc h
  · exact mem_Icc_of_mem_openSquare h h'

/-- The points and the squares of a drawing lie in the closed cube. -/
theorem mem_Icc_of_mem_drawing {A B : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C A B) :
    (∀ z ∈ D.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ D.figure.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  rw [← hE]
  exact E.mem_Icc_of_mem_figure

/-- An embedded cube carries different drawings to different figures over the surface. -/
theorem IsSurfaceCube.figure_eq_of_push_eq (hε : IsSurfaceCube U ε)
    {A B A' B' : FreeMonoidalCategory (C × Bool)} {D : RibbonDiagramB C A B}
    {D' : RibbonDiagramB C A' B'}
    (h : (RibbonDiagramB.figure D).push ε = (RibbonDiagramB.figure D').push ε) :
    RibbonDiagramB.figure D = RibbonDiagramB.figure D' := by
  have key : ∀ {A B A' B' : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C A B)
      (D' : RibbonDiagramB C A' B'),
      (RibbonDiagramB.figure D).push ε = (RibbonDiagramB.figure D').push ε →
      (RibbonDiagramB.figure D).1 ⊆ (RibbonDiagramB.figure D').1 ∧
        (RibbonDiagramB.figure D).2 ⊆ (RibbonDiagramB.figure D').2 := by
    intro A B A' B' D D' h
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · have hm : (ε z.1, spaceDeriv ε z.1 z.2.1, spaceDeriv ε z.1 z.2.2.1, z.2.2.2) ∈
          ((RibbonDiagramB.figure D').push ε).1 := h ▸ ⟨z, hz, rfl⟩
      obtain ⟨b, hb, e⟩ := hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      have hx := (mem_Icc_of_mem_drawing D).1 z hz
      have hp : b.1 = z.1 := hε.2.2.1 ((mem_Icc_of_mem_drawing D').1 b hb) hx e1
      rw [hp] at e2 e3
      have hbz : b = z := Prod.ext hp (Prod.ext (hε.spaceDeriv_injective hx e2)
        (Prod.ext (hε.spaceDeriv_injective hx e3) e4))
      exact hbz ▸ hb
    · have hm : (ε ∘ w.1, w.2) ∈ ((RibbonDiagramB.figure D').push ε).2 := h ▸ ⟨w, hw, rfl⟩
      obtain ⟨b, hb, e⟩ := hm
      simp only [Prod.mk.injEq] at e
      have hbw : b = w := Prod.ext (funext fun q => hε.2.2.1 ((mem_Icc_of_mem_drawing D').2 b hb q)
        ((mem_Icc_of_mem_drawing D).2 w hw q) (congrFun e.1 q)) e.2
      exact hbw ▸ hb
  exact Prod.ext (Subset.antisymm (key D D' h).1 (key D' D h.symm).1)
    (Subset.antisymm (key D D' h).2 (key D' D h.symm).2)

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Two choices of expressions that a cube carries to one figure agree in value. -/
theorem IsSurfaceCube.evalAgrees_of_push_eq (hε : IsSurfaceCube U ε)
    (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)) {A B A' B' : FreeMonoidalCategory (C × Bool)}
    {D : RibbonDiagramB C A B} {D' : RibbonDiagramB C A' B'}
    (h : (RibbonDiagramB.figure D).push ε = (RibbonDiagramB.figure D').push ε) :
    RibbonDiagramB.EvalAgrees θ D D' :=
  RibbonDiagramB.evalAgrees_of_figure_eq hθ D D' (hε.figure_eq_of_push_eq h)

variable [Preadditive C] {k : Type w} [CommRing k] [Linear k C]

/-- **The expressions in a cube may be chosen freely.**  If two families of expressions, each
between one pair of rows, are carried by an embedded cube to the same figures, then a linear
combination of the values of the first family vanishes exactly when the same combination of the
values of the second does. -/
theorem IsSurfaceCube.sum_smul_eval_eq_zero_iff (hε : IsSurfaceCube U ε)
    (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)) {n : ℕ} (c : Fin n → k)
    {A B A' B' : FreeMonoidalCategory (C × Bool)} (D : Fin n → RibbonDiagramB C A B)
    (D' : Fin n → RibbonDiagramB C A' B')
    (h : ∀ i, (RibbonDiagramB.figure (D i)).push ε = (RibbonDiagramB.figure (D' i)).push ε) :
    ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0 ↔
      ∑ i, c i • RibbonDiagramB.eval θ (D' i) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    choose a b hab using fun i => hε.evalAgrees_of_push_eq hθ (h i)
    have e : (∑ i, c i • RibbonDiagramB.eval θ (D i)) ≫ RibbonDiagramB.rowMap (b 0) =
        RibbonDiagramB.rowMap (a 0) ≫ ∑ i, c i • RibbonDiagramB.eval θ (D' i) := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Linear.smul_comp, Linear.comp_smul, RibbonDiagramB.rowMap_eq (b 0) (b i),
        RibbonDiagramB.rowMap_eq (a 0) (a i), hab i]
    constructor
    · intro h0
      rw [h0, Limits.zero_comp] at e
      exact (cancel_epi (RibbonDiagramB.rowMap (a 0))).1 (e.symm.trans Limits.comp_zero.symm)
    · intro h0
      rw [h0, Limits.comp_zero] at e
      exact (cancel_mono (RibbonDiagramB.rowMap (b 0))).1 (e.trans Limits.zero_comp.symm)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [MonoidalPreadditive C]
  [MonoidalLinear k C] {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A diagram without points or coupons and a diagram with a coupon coloured by zero satisfy no
cube relation with the coefficient `1` at the first, unless the unit object is zero: the two
diagrams must agree outside the cube, so the coupon lies inside and its value is zero, while the
value of the empty part is not. -/
theorem SurfaceDiagram.not_isCubeRelation_of_figure_eq_empty_of_zero
    (hne : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) (c : k) (T T' : SurfaceDiagram U X Y)
    (hT : T.figure = (∅, ∅)) {w : (unitSquare → M × ℝ) × Arrow C} (hw : w ∈ T'.figure.2) {P Q : C}
    (h0 : w.2 = Arrow.mk (0 : P ⟶ Q)) :
    ¬SurfaceDiagram.IsCubeRelation k θ ![1, c] ![T, T'] := by
  rintro ⟨hθ, ε, A, B, D, hε, hin, hout, hsum⟩
  choose E E' hdef hfig hin using hin
  have hθ1 := hθ.1.app_unit
  have hcol : (E 0).figure.colours = ∅ ∧ Prod.snd '' (E 0).figure.2 = ∅ := by
    have h : (E 0).figure.push ε = T.figure.inside (ε '' Icc 0 1) := (hin 0).symm
    refine ⟨eq_empty_of_forall_notMem ?_, image_eq_empty.2 (eq_empty_of_forall_notMem ?_)⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hm : (ε z.1, spaceDeriv ε z.1 z.2.1, spaceDeriv ε z.1 z.2.2.1, z.2.2.2) ∈
          (T.figure.inside (ε '' Icc 0 1)).1 := h ▸ ⟨z, hz, rfl⟩
      rw [hT] at hm
      exact hm.1
    · intro z hz
      have hm : (ε ∘ z.1, z.2) ∈ (T.figure.inside (ε '' Icc 0 1)).2 := h ▸ ⟨z, hz, rfl⟩
      rw [hT] at hm
      exact hm.1
  have hD0 : RibbonDiagramB.figure (D 0) = ⊥ := by
    have h1 := (hdef 0).colours_eq.symm.trans hcol.1
    have h2 := (hdef 0).couponColours_eq.symm.trans hcol.2
    rw [hfig 0] at h1 h2
    exact Prod.ext (eq_empty_of_forall_notMem fun z hz => h1.le ⟨z, hz, rfl⟩)
      (image_eq_empty.1 h2)
  have hmeet : (range w.1 ∩ ε '' Icc 0 1).Nonempty := by
    by_contra hn
    have hm : w ∈ (T.figure.outside (ε '' Icc 0 1)).2 := by
      have e : T.figure.outside (ε '' Icc 0 1) = T'.figure.outside (ε '' Icc 0 1) := hout 0 1
      rw [e]
      exact ⟨hw, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)⟩
    rw [hT] at hm
    exact hm.1
  have hD1 : RibbonDiagramB.eval θ (D 1) = 0 := by
    have hm : w ∈ ((E 1).figure.push ε).2 := hin 1 ▸ ⟨hw, hmeet⟩
    obtain ⟨b, hb, e⟩ := hm
    have hb' : b.2 ∈ Prod.snd '' (RibbonDiagramB.figure (D 1)).2 := by
      rw [← hfig 1, ← (hdef 1).couponColours_eq]
      exact mem_image_of_mem _ hb
    obtain ⟨b', hb', e'⟩ := hb'
    exact RibbonDiagramB.eval_eq_zero_of_mem_figure_snd θ (D 1) hb'
      (e'.trans ((congrArg Prod.snd e).trans h0))
  obtain ⟨hA, s, hs⟩ := RibbonDiagramB.exists_hom_of_figure_eq_bot θ hθ1 (D 0) hD0
  have hs' : RibbonDiagramB.rowMap s = 0 := by
    rw [Fin.sum_univ_two, hD1, smul_zero, add_zero] at hsum
    have h1 : (1 : k) • RibbonDiagramB.eval θ (D 0) = 0 := hsum
    rw [one_smul, hs] at h1
    exact h1
  refine hne ((cancel_epi (RibbonDiagramB.rowMap (RibbonDiagramB.toUnit A hA))).1 ?_)
  have hid : 𝟙 (RibbonDiagramB.obj A) = 0 := by
    refine (cancel_mono (RibbonDiagramB.rowMap s)).1 ?_
    rw [hs', Limits.comp_zero, Limits.comp_zero]
  have hu : RibbonDiagramB.rowMap (RibbonDiagramB.toUnit A hA) = 0 := by
    rw [← Category.id_comp (RibbonDiagramB.rowMap (RibbonDiagramB.toUnit A hA)), hid,
      Limits.zero_comp]
  exact (Category.comp_id _).trans (hu.trans Limits.comp_zero.symm)

end RibbonGraphB

end

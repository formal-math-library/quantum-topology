/-
Products over the coupons of an expression in elementary graphs.
-/
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.CouponProduct
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.LiftDiagram

/-!
# Products over the coupons of expressions

The squares of the figure of an expression are those of its parts, squeezed into disjoint halves
of the cube, and one for each coupon. So the product of a weight over the coupons of data with
the squares of an expression is the product over the constructors of the expression.

## Main results

* `StandardForms.SkeinBaseChange.prod_coupons_eq_finprod`: a product over coupons on the squares.
* `StandardForms.SkeinBaseChange.ScaledLift.finprod_figure`: the product of the scalars over the
  squares of an expression.
* `StandardForms.SkeinBaseChange.ScaledLift.prod_coupons_eq_scalarExpr`: data whose squares in a
  set are those of an expression in a chart have the product `scalarExpr` there.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists RibbonDiagramB
  LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

section generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A product over the coupons of data with disjoint squares is one over the squares of its
figure. -/
theorem prod_coupons_eq_finprod {A : Type*} [CommMonoid A] (wt : Arrow C → A) {S : Shape C}
    (hS : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S.plaque c q = S.plaque c' q' → c = c' ∧ q = q') :
    ∏ c, wt (Arrow.mk (S.colouring.coupon c)) = ∏ᶠ w ∈ (shapeFigure S).2, wt w.2 := by
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ((finprod_eq_prod_of_fintype _).symm.trans
    (finprod_mem_range (g := fun c => (unitSquare.domRestrict (S.plaque c),
      Arrow.mk (S.colouring.coupon c))) (f := fun w => wt w.2) fun c c' h => ?_).symm)
  exact (hS c c' 0 h0 0 h0 (congrFun (congrArg Prod.fst h) ⟨0, h0⟩)).1

/-- The squares of an expression lie in the open cube, and there are finitely many. -/
theorem squares_figure {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    (RibbonDiagramB.figure D).2.Finite ∧
      ∀ w ∈ (RibbonDiagramB.figure D).2, ∀ q, w.1 q ∈ openCube := by
  obtain ⟨G, hG⟩ := RibbonDiagramB.isDrawn D
  rw [← hG]
  refine ⟨finite_range _, ?_⟩
  rintro _ ⟨c, rfl⟩ ⟨q, hq⟩
  exact G.plaque_mem_openCube c q hq

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A product over the squares of two figures moved by injective maps into disjoint sets. -/
theorem finprod_squares_union {A : Type*} [CommMonoid A] (wt : Arrow C → A) {G G' : Figure C}
    (hG : G.2.Finite) (hG' : G'.2.Finite) {h h' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hh : Function.Injective h) (hh' : Function.Injective h')
    (hd : ∀ w ∈ G.2, ∀ w' ∈ G'.2, ∀ q, h (w.1 q) ≠ h' (w'.1 q)) :
    ∏ᶠ w ∈ (G.map h ⊔ G'.map h').2, wt w.2 =
      (∏ᶠ w ∈ G.2, wt w.2) * ∏ᶠ w ∈ G'.2, wt w.2 := by
  have hinj : ∀ {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, Function.Injective g →
      Function.Injective fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (g ∘ w.1, w.2) :=
    fun hg a b e => Prod.ext (hg.comp_left (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hdis : Disjoint ((fun w => (h ∘ w.1, w.2)) '' G.2)
      ((fun w => (h' ∘ w.1, w.2)) '' G'.2) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact hd w hw w' hw' ⟨0, h0⟩ (congrFun (congrArg Prod.fst e) ⟨0, h0⟩).symm
  simp only [Prod.snd_sup, sup_eq_union, Figure.map]
  rw [finprod_mem_union hdis (hG.image _) (hG'.image _), finprod_mem_image (hinj hh).injOn,
    finprod_mem_image (hinj hh').injOn]

/-- A diagram over the square lies in the closed cube. -/
theorem support_subset_cube {A B : Boundary C} (D : RibbonGraphB.Diagram A B) :
    D.support ⊆ Icc 0 1 := by
  have hopen : openCube ⊆ (Icc 0 1 : Set (ℝ × ℝ × ℝ)) := fun p hp =>
    interior_subset (openCube_subset_interior_cube hp)
  rintro p (hp | hp) <;> obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
  · by_cases h : ∃ e, D.graph.IsFree (i, e) ∧ x = level e
    · obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, hend, -⟩ := D.free_end (i, e) he
      have hp := (if top then B else A).mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at hp
      rw [hend]
      cases top <;> exact ⟨⟨hp.1.1.le, hp.2.1.le, by simp [level]⟩,
        ⟨hp.1.2.le, hp.2.2.le, by simp [level]⟩⟩
    · push Not at h
      exact hopen (D.strand_mem_openCube i x hx h)
  · exact hopen (D.plaque_mem_openCube i x hx)

/-- The retraction of the cube onto a half in the height is injective. -/
theorem injective_squeeze (top : Bool) : Function.Injective (squeeze top) := fun p q h => by
  simp only [squeeze, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (by linarith [h.2.2]))

/-- The retraction of the cube onto a half in the second coordinate. -/
theorem tube_half (p : ℝ × ℝ × ℝ) :
    Block.tube (fun _ => Block.lHalf) p = (p.1, p.2.1 / 2, p.2.2) ∧
      Block.tube (fun _ => Block.rHalf) p = (p.1, (1 + p.2.1) / 2, p.2.2) := by
  simp only [Block.tube, Block.lHalf, Block.rHalf, Block.app, Block.rect]
  constructor <;> ext <;> simp <;> ring

/-- The product over the squares of a composite is the product over both parts. -/
theorem finprod_figure_comp {A : Type*} [CommMonoid A] (wt : Arrow C → A)
    {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) :
    ∏ᶠ w ∈ (RibbonDiagramB.figure (f.comp g)).2, wt w.2 =
      (∏ᶠ w ∈ (RibbonDiagramB.figure f).2, wt w.2) *
        ∏ᶠ w ∈ (RibbonDiagramB.figure g).2, wt w.2 := by
  rw [RibbonDiagramB.figure]
  refine finprod_squares_union wt (squares_figure f).1 (squares_figure g).1 (injective_squeeze _)
    (injective_squeeze _) fun w hw w' hw' q e => ?_
  have h1 := ((squares_figure f).2 w hw q).2.2
  have h2 := ((squares_figure g).2 w' hw' q).2.1
  have e' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  simp only [squeeze, level, Bool.false_eq_true, if_false, if_true] at e'
  linarith

/-- The product over the squares of a juxtaposition is the product over both parts. -/
theorem finprod_figure_tensor {A : Type*} [CommMonoid A] (wt : Arrow C → A)
    {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C X' Y') :
    ∏ᶠ w ∈ (RibbonDiagramB.figure (f.tensor g)).2, wt w.2 =
      (∏ᶠ w ∈ (RibbonDiagramB.figure f).2, wt w.2) *
        ∏ᶠ w ∈ (RibbonDiagramB.figure g).2, wt w.2 := by
  rw [RibbonDiagramB.figure]
  refine finprod_squares_union wt (squares_figure f).1 (squares_figure g).1 (fun p q h => ?_)
    (fun p q h => ?_) fun w hw w' hw' q e => ?_
  · rw [(tube_half p).1, (tube_half q).1] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (by linarith [h.2.1]) h.2.2)
  · rw [(tube_half p).2, (tube_half q).2] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (by linarith [h.2.1]) h.2.2)
  · have h1 := ((squares_figure f).2 w hw q).1
    have h2 := ((squares_figure g).2 w' hw' q).1
    simp only [openSquare, mem_prod, mem_Ioo] at h1 h2
    rw [(tube_half _).1, (tube_half _).2] at e
    simp only [Prod.mk.injEq] at e
    linarith [e.2.1, h1.2.2, h2.2.1]

end generic

namespace ScaledLift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] {k : Type*} [CommRing k] {L : Type*} [CommRing L] [Algebra k L] [Linear L V]
  {F : C ⥤ V} [F.Monoidal] (l : ScaledLift k L F)

/-- **The product over the squares of an expression** is the product of its scalars. -/
theorem finprod_figure {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    (D : RibbonDiagramB (ComparedTarget F) X Y) :
    ∏ᶠ w ∈ (RibbonDiagramB.figure D).2, l.scalar w.2 = l.scalarExpr D := by
  have hnone : ∀ {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
      (D : RibbonDiagramB (ComparedTarget F) X Y), (RibbonDiagramB.figure D).arrows = ∅ →
      ∏ᶠ w ∈ (RibbonDiagramB.figure D).2, l.scalar w.2 = 1 := fun D h => by
    rw [image_eq_empty.1 h, finprod_mem_empty]
  induction D with
  | comp f g hf hg => rw [finprod_figure_comp, hf, hg]; rfl
  | tensor f g hf hg => rw [finprod_figure_tensor, hf, hg]; rfl
  | coupon X Y f =>
    simp only [RibbonDiagramB.figure, Prod.snd_sup, iSup_legFigure_snd, sup_eq_union, empty_union,
      finprod_mem_singleton]
    rfl
  | id X => exact hnone (.id X) (arrows_figure _)
  | struct s => exact hnone (.struct s) (arrows_figure _)
  | crossing X Y => exact hnone (.crossing X Y) (arrows_figure _)
  | crossingInv X Y => exact hnone (.crossingInv X Y) (arrows_figure _)
  | twist X => exact hnone (.twist X) (arrows_figure _)
  | twistInv X => exact hnone (.twistInv X) (arrows_figure _)
  | cup W => exact hnone (.cup W) (arrows_figure _)
  | cap W => exact hnone (.cap W) (arrows_figure _)

/-- **The coupons of data in a set are those of an expression.** When the squares of data in a
set are those of an expression carried by a map that is injective on the open cube into the set,
the product of the scalars over the coupons there is the product of the scalars of the
expression. -/
theorem prod_coupons_eq_scalarExpr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ψ β : ℝ × ℝ × ℝ → M} {K : Set M}
    {S : Shape (ComparedTarget F)} (hψ : InjOn ψ (shapePoints S))
    (hS : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S.plaque c q = S.plaque c' q' → c = c' ∧ q = q')
    {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    (D : RibbonDiagramB (ComparedTarget F) X Y) (hβ : InjOn β (Icc 0 1))
    (hK : ∀ p ∈ openCube, β p ∈ K)
    (h : (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K).2 =
      (Figure.image I β (RibbonDiagramB.figure D)).2) :
    open Classical in
    (∏ c with ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K,
      l.scalar (Arrow.mk (S.colouring.coupon c))) = l.scalarExpr D := by
  classical
  obtain ⟨G, hG⟩ := RibbonDiagramB.isDrawn D
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hG' : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      G.shape.plaque c q = G.shape.plaque c' q' → c = c' ∧ q = q' :=
    fun c c' q hq q' hq' e => G.plaque_injective c c' q q' hq hq' e
  have hpart : (ManifoldFigure.part (Figure.image I β (shapeFigure G.shape)) K).2 =
      (Figure.image I β (RibbonDiagramB.figure D)).2 := by
    rw [shapeFigure_shape, hG]
    refine sep_eq_self_iff_mem_true.2 ?_
    rintro w ⟨w₀, hw₀, -, hsame⟩
    rw [hsame.range_eq]
    exact ⟨_, ⟨⟨0, h0⟩, rfl⟩, hK _ ((squares_figure D).2 w₀ hw₀ _)⟩
  have hβ' : InjOn β (shapePoints G.shape) := hβ.mono (support_subset_cube G)
  rw [prod_coupons_eq_of_part_eq (S' := G.shape) l.scalar hψ hβ' hS hG' (h.trans hpart.symm),
    Finset.filter_true_of_mem fun c _ => ⟨0, h0, hK _ (G.plaque_mem_openCube c 0 h0)⟩,
    prod_coupons_eq_finprod _ hG', shapeFigure_shape, hG, finprod_figure]

end ScaledLift

end StandardForms.SkeinBaseChange

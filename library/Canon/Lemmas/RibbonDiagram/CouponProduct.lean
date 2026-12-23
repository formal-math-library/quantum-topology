/-
Products over the coupons of a drawn diagram.
-/
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products over the coupons of a drawn diagram

The squares of a figure are coloured sets of points. A product over them can be computed where the
figure is drawn by an expression in elementary graphs.

## Main definitions

* `RibbonGraphB.patches K`: the coloured sets of points given by a set `K` of coloured squares.
* `RibbonDiagramB.couponProduct m T`: the product of `m` over the coupons of the expression `T`.

## Main results

* `RibbonDiagramB.finprod_patches_figure`: this is the product over the squares of the figure.
-/

universe v u

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {X X' : Type*}

/-- The sets of points covered by some coloured squares, each with its colour. -/
def patches (K : Set ((unitSquare → X) × Arrow C)) : Set (Set X × Arrow C) :=
  (fun w => (range w.1, w.2)) '' K

@[simp] theorem patches_empty : patches (∅ : Set ((unitSquare → X) × Arrow C)) = ∅ :=
  image_empty _

/-- A map moves the sets of points of the squares. -/
theorem patches_comp (h : X → X') (K : Set ((unitSquare → X) × Arrow C)) :
    patches ((fun w => (h ∘ w.1, w.2)) '' K) = (fun s => (h '' s.1, s.2)) '' patches K := by
  simp only [patches, image_image, range_comp]

/-- The squares of the image of a figure in a manifold are the images of its squares. -/
theorem patches_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    patches (Figure.image I ψ F).2 = (fun s => (ψ '' s.1, s.2)) '' patches F.2 := by
  rw [← patches_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, ⟨w₀, hw₀, hc, hw⟩, rfl⟩
    exact ⟨_, ⟨w₀, hw₀, rfl⟩, Prod.ext hw.range_eq.symm hc.symm⟩
  · rintro _ ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
    exact ⟨_, ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, rfl⟩

/-- The squares that lie in a set are moved one to one by a map that is injective there. -/
theorem injOn_patches {h : X → X'} {U : Set X} (hh : InjOn h U)
    {K : Set ((unitSquare → X) × Arrow C)} (hK : ∀ w ∈ K, range w.1 ⊆ U) :
    InjOn (fun s : Set X × Arrow C => (h '' s.1, s.2)) (patches K) := by
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ e
  exact Prod.ext ((hh.image_eq_image_iff (hK w hw) (hK w' hw')).1 (congrArg Prod.fst e))
    (congrArg (fun s : Set X' × Arrow C => s.2) e)

/-- Squares in disjoint sets are different. -/
theorem disjoint_patches {U U' : Set X} (hU : Disjoint U U')
    {K K' : Set ((unitSquare → X) × Arrow C)} (hK : ∀ w ∈ K, range w.1 ⊆ U)
    (hK' : ∀ w ∈ K', range w.1 ⊆ U') : Disjoint (patches K) (patches K') := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  have e' : range w'.1 = range w.1 := congrArg Prod.fst e
  exact Set.disjoint_left.1 hU (hK w hw ⟨⟨_, h0⟩, rfl⟩)
    (hK' w' hw' (e' ▸ ⟨⟨_, h0⟩, rfl⟩))

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {N : Type*} [CommMonoid N] (m : Arrow C → N)

/-- The product of `m` over the colours of the coupons of a diagram, as they colour the squares of
its figure. -/
def couponProduct : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → N
  | _, _, RibbonDiagramB.comp f g => couponProduct f * couponProduct g
  | _, _, RibbonDiagramB.tensor f g => couponProduct f * couponProduct g
  | X, Y, RibbonDiagramB.coupon _ _ f => m (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))
  | _, _, RibbonDiagramB.id _ => 1
  | _, _, RibbonDiagramB.struct _ => 1
  | _, _, RibbonDiagramB.crossing _ _ => 1
  | _, _, RibbonDiagramB.crossingInv _ _ => 1
  | _, _, RibbonDiagramB.twist _ => 1
  | _, _, RibbonDiagramB.twistInv _ => 1
  | _, _, RibbonDiagramB.cup _ => 1
  | _, _, RibbonDiagramB.cap _ => 1

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The product over the squares of two figures moved into disjoint sets. -/
theorem finprod_patches_sup {S T : Figure C} {h h' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hh : Function.Injective h) (hh' : Function.Injective h') {U U' : Set (ℝ × ℝ × ℝ)}
    (hU : Disjoint U U') (hS : ∀ w ∈ S.2, ∀ q, h (w.1 q) ∈ U) (hT : ∀ w ∈ T.2, ∀ q, h' (w.1 q) ∈ U')
    (fS : (patches S.2).Finite) (fT : (patches T.2).Finite) :
    (patches (S.map h ⊔ T.map h').2).Finite ∧
      ∏ᶠ s ∈ patches (S.map h ⊔ T.map h').2, m s.2 =
        (∏ᶠ s ∈ patches S.2, m s.2) * ∏ᶠ s ∈ patches T.2, m s.2 := by
  have e : patches (S.map h ⊔ T.map h').2 = patches (S.map h).2 ∪ patches (T.map h').2 :=
    image_union _ _ _
  have hd : Disjoint (patches (S.map h).2) (patches (T.map h').2) := by
    refine disjoint_patches hU ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨q, rfl⟩
      exact hS w hw q
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨q, rfl⟩
      exact hT w hw q
  have eS : patches (S.map h).2 = _ := patches_comp h S.2
  have eT : patches (T.map h').2 = _ := patches_comp h' T.2
  have fS' : (patches (S.map h).2).Finite := eS ▸ fS.image _
  have fT' : (patches (T.map h').2).Finite := eT ▸ fT.image _
  refine ⟨e ▸ fS'.union fT', ?_⟩
  rw [e, finprod_mem_union hd fS' fT', eS, eT,
    finprod_mem_image (injOn_patches hh.injOn fun _ _ => subset_univ _),
    finprod_mem_image (injOn_patches hh'.injOn fun _ _ => subset_univ _)]

/-- **The product over the squares of a drawn figure is that over the coupons.** -/
theorem finprod_patches_figure {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) : (patches T.figure.2).Finite ∧
      ∏ᶠ s ∈ patches T.figure.2, m s.2 = couponProduct m T := by
  have empty : ∀ {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)}, K = ∅ →
      (patches K).Finite ∧ ∏ᶠ s ∈ patches K, m s.2 = 1 := by
    rintro _ rfl
    simp
  induction T with
  | id X => exact empty rfl
  | comp f g ihf ihg =>
    have hinj : ∀ top, Function.Injective (squeeze top) := fun top p q e => by
      simp only [squeeze, Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 (by linarith [e.2.2]))
    have h := finprod_patches_sup m (S := f.figure) (T := g.figure) (hinj false) (hinj true)
      (U := {p | p.2.2 < 1 / 2}) (U' := {p | 1 / 2 < p.2.2})
      (Set.disjoint_left.2 fun p (h : p.2.2 < 1 / 2) (h' : 1 / 2 < p.2.2) => lt_asymm h h')
      (fun w hw q => by
        have := (mem_openCube_of_mem_figure_snd f hw q).2.2
        simp only [squeeze, level, mem_ofPred_eq, Bool.false_eq_true, if_false]
        linarith)
      (fun w hw q => by
        have := (mem_openCube_of_mem_figure_snd g hw q).2.1
        simp only [squeeze, level, mem_ofPred_eq, if_true]
        linarith) ihf.1 ihg.1
    exact ⟨h.1, h.2.trans (by rw [ihf.2, ihg.2]; rfl)⟩
  | tensor f g ihf ihg =>
    have hp : ∀ (b : ℝ) (p : ℝ × ℝ × ℝ), Block.tube (fun _ => Block.rect 0 1 b (1 / 2)) p =
        (p.1, b + p.2.1 / 2, p.2.2) := fun b p => by
      simp [Block.tube, Block.app_rect, div_eq_inv_mul, mul_comm]
    have hinj : ∀ b : ℝ, Function.Injective (Block.tube fun _ => Block.rect 0 1 b (1 / 2)) :=
      fun b p q e => by
        simp only [hp, Prod.mk.injEq] at e
        exact Prod.ext e.1 (Prod.ext (by linarith [e.2.1]) e.2.2)
    have h := finprod_patches_sup m (S := f.figure) (T := g.figure) (hinj 0) (hinj (1 / 2))
      (U := {p | p.2.1 < 1 / 2}) (U' := {p | 1 / 2 < p.2.1})
      (Set.disjoint_left.2 fun p (h : p.2.1 < 1 / 2) (h' : 1 / 2 < p.2.1) => lt_asymm h h')
      (fun w hw q => by
        have := (mem_openCube_of_mem_figure_snd f hw q).1.2.2
        simp only [hp, mem_ofPred_eq]
        linarith)
      (fun w hw q => by
        have := (mem_openCube_of_mem_figure_snd g hw q).1.2.1
        simp only [hp, mem_ofPred_eq]
        linarith) ihf.1 ihg.1
    exact ⟨h.1, h.2.trans (by rw [ihf.2, ihg.2]; rfl)⟩
  | struct s => exact empty (isUprightFigure_struct s).1
  | crossing X Y =>
    refine empty (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ (⟨w, hw, -⟩ | ⟨w, hw, -⟩) <;> exact hw.elim
  | crossingInv X Y =>
    refine empty (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ (⟨w, hw, -⟩ | ⟨w, hw, -⟩) <;> exact hw.elim
  | twist X =>
    refine empty (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ ⟨w, hw, -⟩
    exact hw.elim
  | twistInv X =>
    refine empty (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ ⟨w, hw, -⟩
    exact hw.elim
  | cup V => exact empty (by simp [RibbonDiagramB.figure, Boundary.arcsFigure, point, arcFigure])
  | cap V => exact empty (by simp [RibbonDiagramB.figure, Boundary.arcsFigure, point, arcFigure])
  | coupon X Y f =>
    have e : (coupon X Y f).figure.2 = {(unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))} := by
      show ((⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2) ⊔
        (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2) : Figure C).2 ∪ _ = _
      rw [Prod.snd_sup, iSup_legFigure_snd, iSup_legFigure_snd]
      simp
    rw [e, patches, image_singleton]
    exact ⟨finite_singleton _, finprod_mem_singleton⟩

end RibbonDiagramB

end

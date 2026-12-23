/-
Two coupons bent away from the ribbon that joins them: isotopic to two flat coupons, but not by
deformations of space.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.BentDumbbell
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.SmoothJoints
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.RibbonDiagram.Figure

/-!
# A ribbon sliding along the bases of its coupons

In `RibbonGraphB.Diagram.dumbbellSlide` the two coupons of the dumbbell are moved sideways and bent,
and the ribbon stays. The slid dumbbell is isotopic to the dumbbell, but only through diagrams whose
ribbon changes its contact with the coupons.

* `RibbonGraphB.Diagram.isDeformableTo_dumbbellSlide`: the slid dumbbell deforms into the dumbbell.
* `RibbonGraphB.Diagram.isomorphic_dumbbellSlide`: so the two are isomorphic.
* `RibbonGraphB.Diagram.not_eqvGen_isIsotopy_dumbbellSlide`: deformations of space do not lead from
  the one to the other.
* `RibbonGraphB.Diagram.figure_comp_coupon_coupon`: the dumbbell is drawn by the composite of two
  coupons.
-/

open CategoryTheory MonoidalCategory Set Filter FurtherNotions.SmoothJoints
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The slid dumbbell is deformable into the dumbbell: straighten the coupons and slide them
back. -/
theorem isDeformableTo_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) :
    (dumbbell hA hB ε col).IsDeformableTo
      (dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) :=
  Relation.EqvGen.rel _ _ (Or.inr (isDeformationStep_dumbbellSlide hA hB ε col))

/-- The slid dumbbell is isomorphic to the dumbbell. -/
theorem isomorphic_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) :
    (dumbbell hA hB ε col).Isomorphic (dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨_, _, rfl, isDeformationStep_dumbbellSlide hA hB ε col, rfl⟩)

/-- Deformations of space do not lead from the dumbbell to the slid dumbbell: they keep the order of
contact of the ribbon with the coupons. -/
theorem not_eqvGen_isIsotopy_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) :
    ¬ Relation.EqvGen (fun F G : Diagram A B => ∃ H, F.IsIsotopy H G) (dumbbell hA hB ε col)
      (dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) :=
  fun h => not_hasSmoothJoints_dumbbellSlide hA hB ε col _ (by norm_num)
    ((hasSmoothJoints_iff_of_eqvGen h).1 (hasSmoothJoints_dumbbell hA hB ε col))

/-- The colouring of the dumbbell graph by a ribbon of colour `V` and the coupons `f` and `g`. -/
def dumbbellColouring {V : C} (f : 𝟙_ C ⟶ V) (g : V ⟶ 𝟙_ C) : (dumbbellGraph true).Colouring C where
  ribbon := fun _ => V
  coupon := fun c =>
    match c with
    | 0 => f
    | 1 => g

/-- The leg over the centre of the square is vertical. -/
theorem leg_half (top : Bool) (s : ℝ) :
    RibbonDiagramB.leg top (1 / 2) s =
      (1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) := by
  rw [RibbonDiagramB.leg]
  norm_num

/-- The velocity of the leg over the centre of the square. -/
theorem deriv_leg_half (top : Bool) (s : ℝ) :
    deriv (RibbonDiagramB.leg top (1 / 2)) s = ((0 : ℝ), (0 : ℝ), (1 / 3 : ℝ)) := by
  rw [RibbonDiagramB.deriv_leg]
  norm_num

/-- The velocity of the ribbon of the dumbbell. -/
theorem deriv_dumbbellStrand (s : ℝ) :
    deriv dumbbellStrand s = ((0 : ℝ), (0 : ℝ), (1 / 3 : ℝ)) := by
  rw [dumbbellStrand, deriv_vsegment]
  norm_num

/-- A coupon after another, joined by one upward ribbon, draws the dumbbell. -/
theorem figure_comp_coupon_coupon {V : C} (f : 𝟙_ C ⟶ V) (g : V ⟶ 𝟙_ C) :
    (dumbbell (A := Boundary.empty) (B := Boundary.empty) rfl rfl true
        (dumbbellColouring f g)).figure =
      ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (FreeMonoidalCategory.of (V, true)) f).comp
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true)) FreeMonoidalCategory.unit
          g)).figure := by
  have hc : ((Block.one).app (1 / 2, 1 / 2)).2 = 1 / 2 := by simp [Block.app, Block.one]
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
    List.zip_cons_cons, List.zip_nil_left, List.not_mem_nil, iSup_false, iSup_bot,
    List.mem_singleton, iSup_iSup_eq_left, bot_sup_eq, sup_bot_eq]
  refine Prod.ext ?_ ?_
  · ext z
    show z ∈ Diagram.strandFigure _ ↔ z ∈ _ '' (_ ∪ ∅) ∪ _ '' (_ ∪ ∅)
    simp only [union_empty, RibbonDiagramB.legFigure, hc]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      by_cases h : s ≤ 1 / 2
      · refine Or.inl ⟨_, ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, 2 * a, by linarith, b, hb,
          2 * c, rfl⟩, ?_⟩
        simp only [fderiv_squeeze, squeezeL_apply, leg_half, deriv_leg_half, squeeze, level]
        show _ = (dumbbellStrand s, (a * outward true) • deriv dumbbellStrand s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv dumbbellStrand s, V)
        simp only [dumbbellStrand_apply, deriv_dumbbellStrand, outward]
        simp
        ring_nf
        simp
      · refine Or.inr ⟨_, ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, 2 * a, by linarith, b,
          hb, 2 * c, rfl⟩, ?_⟩
        simp only [fderiv_squeeze, squeezeL_apply, leg_half, deriv_leg_half, squeeze, level]
        show _ = (dumbbellStrand s, (a * outward true) • deriv dumbbellStrand s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv dumbbellStrand s, V)
        simp only [dumbbellStrand_apply, deriv_dumbbellStrand, outward]
        simp
        ring_nf
        simp
    · rintro (⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ | ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩)
      · refine ⟨(0 : Fin 1), s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, a / 2, by linarith,
          b, hb, c / 2, ?_⟩
        simp only [fderiv_squeeze, squeezeL_apply, leg_half, deriv_leg_half, squeeze, level]
        show _ = (dumbbellStrand (s / 2), (a / 2 * outward true) • deriv dumbbellStrand (s / 2),
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (c / 2) • deriv dumbbellStrand (s / 2), V)
        simp only [dumbbellStrand_apply, deriv_dumbbellStrand, outward]
        simp
        ring_nf
        simp
      · refine ⟨(0 : Fin 1), (1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, a / 2,
          by linarith, b, hb, c / 2, ?_⟩
        simp only [fderiv_squeeze, squeezeL_apply, leg_half, deriv_leg_half, squeeze, level]
        show _ = (dumbbellStrand ((1 + s) / 2),
          (a / 2 * outward true) • deriv dumbbellStrand ((1 + s) / 2),
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (c / 2) • deriv dumbbellStrand ((1 + s) / 2), V)
        simp only [dumbbellStrand_apply, deriv_dumbbellStrand, outward]
        simp
        ring_nf
        simp
  · have e₀ : squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square =
        unitSquare.domRestrict (dumbbellPlaque 0) := by
      funext q
      show squeeze false (RibbonDiagramB.square q) = dumbbellPlaque 0 q
      simp [squeeze, level, RibbonDiagramB.square, dumbbellPlaque_apply]
      ring_nf
      simp
    have e₁ : squeeze true ∘ unitSquare.domRestrict RibbonDiagramB.square =
        unitSquare.domRestrict (dumbbellPlaque 1) := by
      funext q
      show squeeze true (RibbonDiagramB.square q) = dumbbellPlaque 1 q
      simp [squeeze, level, RibbonDiagramB.square, dumbbellPlaque_apply]
      ring_nf
      simp
    show (range fun c : Fin 2 => (unitSquare.domRestrict (dumbbellPlaque c),
        Arrow.mk ((dumbbellColouring f g).coupon c))) = _ '' (_ ∪ _) ∪ _ '' (_ ∪ _)
    simp only [RibbonDiagramB.legFigure, empty_union, image_singleton, e₀, e₁]
    ext w
    simp only [mem_range, Fin.exists_fin_two, mem_union, mem_singleton_iff, @eq_comm _ _ w]
    simp [dumbbellColouring, RibbonDiagramB.rowIso]
    erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    rfl

end Diagram

end RibbonGraphB

end

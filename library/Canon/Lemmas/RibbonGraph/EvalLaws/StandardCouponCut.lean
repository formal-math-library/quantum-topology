/-
The cutting of the standard coupon and its value.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCouponTail
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugUnit
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.Eval.Centred

/-!
# The value of the standard coupon

The standard coupon of a morphism `f` from the evaluation of the empty object to the evaluation
of a centred object `B` is cut along its tail in the centre plane. The diagram that is left has
one ribbon for every point of `B`, from a foot on the bottom face up to the point, in the centre
plane and with strictly increasing height: it is monotone, so its value is an identity. The plug
of the coupon, which has no ribbon on its bottom base, is `f`. Hence the value of this cutting
of the standard coupon is `f`.

* `RibbonGraphB.Diagram.standardCutting`: the cutting of the standard coupon.
* `RibbonGraphB.Diagram.standardCutting_isMonotone`: its cut diagram is monotone.
* `RibbonGraphB.Diagram.standardCutting_val`: its value is the morphism.
* `RibbonGraphB.Diagram.val_standardCoupon`: the value of the standard coupon is the morphism.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

open Boundary

variable {B : Boundary V} (hB : B.IsCentred)
  (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj)

/-! ### The cutting -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The column of the tails of the standard coupon is the middle of its bottom base. -/
theorem standardCoupon_tailColumn (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardCoupon hB f).tailColumn c = 1 / 2 := by
  rw [tailColumn, standardCoupon_legPos_false]
  norm_num

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of the standard coupon lie to the right of the points of its bottom: it has
none. -/
theorem standardTails_isRightFooted : (standardTails hB f).IsRightFooted :=
  fun a ha => absurd ha (Set.notMem_empty a)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The list of the coupon of the standard coupon is in the order of the feet. -/
theorem standardTails_isFootOrder (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardTails hB f).IsFootOrder [c] :=
  ⟨fun c' => by
    rw [standardCoupon_coupon_eq hB f c' c]
    exact List.mem_singleton_self _, List.pairwise_singleton _ _⟩

/-- **The cutting of the standard coupon**: along its tail in the centre plane, with the
splicing width `1 / 16`. -/
def standardCutting : (standardCoupon hB f).Cutting where
  tails := standardTails hB f
  order := [⟨0, Nat.one_pos⟩]
  bottom := (standardTails hB f).bottom (standardTails_isSeparated hB f)
  diagram := (standardTails hB f).cutDiagram (standardTails_isSeparated hB f)
    (standardTails_isFine hB f (δ := 1 / 16) (by norm_num) (by norm_num)) _
    (TailSystem.bottom_pts (standardTails_isSeparated hB f))
  isFanClear := standardTails_isFanClear hB f
  isMonotone := standardTails_isMonotone hB f
  column_eq := fun c => (standardCoupon_tailColumn hB f c).symm
  isRightFooted := standardTails_isRightFooted hB f
  isFootOrder := standardTails_isFootOrder hB f _
  isCut :=
    ⟨TailSystem.bottom_pts (standardTails_isSeparated hB f), 1 / 8,
      fun δ hδ => ⟨_, TailSystem.hasStrands_cutDiagram (standardTails_isSeparated hB f)
        (standardTails_isFine hB f hδ.1 hδ.2) _
        (TailSystem.bottom_pts (standardTails_isSeparated hB f))⟩,
      1 / 16, ⟨by norm_num, by norm_num⟩,
      TailSystem.hasStrands_cutDiagram (standardTails_isSeparated hB f) _ _ _⟩
  colWord_bottom := (standardTails hB f).colWord_eq (standardTails_isFootOrder hB f _)
    (standardTails_isRightFooted hB f) (TailSystem.bottom_pts (standardTails_isSeparated hB f))

/-! ### The cut diagram is monotone -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The standard coupon cut along its tail is monotone in the plane of the centres**: its
ribbons run in the centre plane from the feet up to the points of the top, with increasing
height, framed towards the viewer. -/
theorem standardCutting_isMonotone : (standardCutting hB f).diagram.IsMonotone :=
  fun r _ hs => standardTails_cutStrand_monotone hB f (by norm_num) (by norm_num) r hs

/-! ### The value -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The objects of the letters of the word of the feet of the standard coupon are the objects of
the points of the top. -/
theorem standardCoupon_map_signedObj_footWord (c : Fin (standardCoupon hB f).graph.coupons) :
    ((standardCoupon hB f).footWord c).map signedObj = B.pointList.map ptObj :=
  ((standardCoupon hB f).map_signedObj_baseWord_true c).trans (B.crownGraph_map_legColour_true c)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The bottom of the standard coupon cut along its tail has the objects of the points of the
top, in their order. -/
theorem standardCutting_map_ptObj :
    (standardCutting hB f).bottom.pointList.map ptObj = B.pointList.map ptObj := by
  have h1 := (standardTails hB f).pointList_eq (standardTails_isFootOrder hB f ⟨0, Nat.one_pos⟩)
    (standardTails_isRightFooted hB f) (TailSystem.bottom_pts (standardTails_isSeparated hB f))
  have h2 : ∀ c, ((standardTails hB f).footList c).map ptObj =
      ((standardCoupon hB f).footWord c).map signedObj := by
    intro c
    rw [← (standardTails hB f).map_footList c, List.map_map]
    exact List.map_congr_left fun a _ => ptObj_eq_signedObj a
  show ((standardTails hB f).bottom (standardTails_isSeparated hB f)).pointList.map ptObj = _
  rw [h1, pointList_empty, List.nil_append, List.flatMap_singleton, h2,
    standardCoupon_map_signedObj_footWord]

/-- **The value of the cutting of the standard coupon is the morphism.** -/
theorem standardCutting_val {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) :
    (standardCutting hB f).val hθ ((standardCoupon hB f).plug θ) Boundary.isCentred_empty hB =
      f := by
  rw [Cutting.val_eq, (standardCutting_isMonotone hB f).freeVal_eq hθ _ _ hB
    (standardCutting_map_ptObj hB f)]
  have h : (standardCoupon hB f).plugInsert ((standardCoupon hB f).plug θ)
      (standardCutting hB f).order (standardCutting hB f).colWord_bottom = _ :=
    (standardCoupon hB f).plugInsert_singleton_of_nil θ ⟨0, Nat.one_pos⟩
      (standardCutting hB f).colWord_bottom colWord_empty rfl
      (evalObj_empty (C := V))
      ((B.crownGraph_baseColour_true _).trans
        (congrArg tensorList (standardCutting_map_ptObj hB f)).symm)
  rw [h, standardCoupon_coupon]
  have key : ∀ {X Y X₁ Y₁ Y₂ : V} (g : X ⟶ Y) (a : X = X₁) (b : X₁ = X) (c : Y = Y₁)
      (d : Y₁ = Y₂) (e : Y₂ = Y),
      (eqToHom a ≫ (eqToHom b ≫ g ≫ eqToHom c) ≫ eqToHom d) ≫ eqToHom e = g := by
    intro X Y X₁ Y₁ Y₂ g a b c d e
    subst a
    subst c
    subst d
    simp
  exact key f _ _ _ _ _

/-- **The value of the standard coupon is the morphism.** -/
theorem val_standardCoupon {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) :
    (standardCoupon hB f).val hθ Boundary.isCentred_empty hB = f :=
  (val_eq_cutting_val hθ (standardCoupon_annular hB f) _ hB (standardCutting hB f)).trans
    (standardCutting_val hB f hθ)

end Diagram

end RibbonGraphB

end

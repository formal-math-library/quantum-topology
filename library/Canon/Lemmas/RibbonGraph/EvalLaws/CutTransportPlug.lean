/-
The words of the feet and the plugs of the coupons of a diagram with a coupon inserted at a cut.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutTransport
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelCut

/-!
# The plugs of the diagram with a coupon inserted at a cut

Let `x` be a cut of a ribbon diagram `D`, and `x.diagram` the diagram with a coupon, the mark,
inserted at the cut. The coupons of `D` have in `x.diagram` the same words of feet and the same
plugs, so that the morphism that puts in the plugs at the feet of a list of old coupons is the
same for the two diagrams.

## Main results

* `RibbonGraphB.Diagram.Cut.footWord_old`, `footWords_map_old`: the words of the feet of the
  old coupons.
* `RibbonGraphB.Diagram.Cut.baseWord_coupon_false`, `baseWord_coupon_true`: the words of the
  two bases of the mark.
* `RibbonGraphB.Diagram.Cut.plug_old`, `plugRestrict_plug`: the plugs of the old coupons are
  the plugs of the coupons of `D`.
* `RibbonGraphB.Diagram.Cut.plugInsert_map_old`, `plugInsert_plug_map_old`: the morphism that
  puts in the plugs at the feet of a list of old coupons.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-! ### The words of the coupons -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The coupon of an old coupon is coloured as in the diagram. -/
theorem arrow_old (c : Fin D.graph.coupons) :
    Arrow.mk (x.diagram.colouring.coupon (x.old c)) = Arrow.mk (D.colouring.coupon c) := by
  refine (Assembly.arrow_mk_eqToHom _ _ _).trans ?_
  show x.arrow ((Finite.equivFin (Coupon D)).symm (x.old c)) = _
  rw [symm_old]
  rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of a base of an old coupon. -/
theorem baseWord_old (c : Fin D.graph.coupons) (top : Bool) :
    x.diagram.baseWord (x.old c) top = D.baseWord c top := by
  unfold baseWord
  rw [x.legs_old, List.map_map]
  refine List.map_congr_left fun b hb => ?_
  show (x.diagram.colouring.ribbon (x.baseMap b).1, x.diagram.graph.upward (x.baseMap b) false) =
    _
  rw [x.colour_baseMap, x.upward_baseMap (D.annular_eq_false_of_mem_legs hb)]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The word of the feet of an old coupon** is its word in the diagram. -/
theorem footWord_old (c : Fin D.graph.coupons) :
    x.diagram.footWord (x.old c) = D.footWord c := by
  unfold footWord
  rw [baseWord_old, baseWord_old]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a list of old coupons. -/
theorem footWords_map_old (σ : List (Fin D.graph.coupons)) :
    x.diagram.footWords (σ.map x.old) = D.footWords σ := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    show x.diagram.footWord (x.old c) ++ x.diagram.footWords (σ.map x.old) =
      D.footWord c ++ D.footWords σ
    rw [ih, footWord_old]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the bottom base of the mark. -/
theorem baseWord_coupon_false : x.diagram.baseWord x.coupon false =
    [(D.colouring.ribbon x.r, (x.zbot.2 == D.graph.dir x.r) == false)] := by
  unfold baseWord
  rw [legs_coupon, legs_none_false]
  show [(x.diagram.colouring.ribbon (x.assembly.endMap x.zbot).1,
    x.diagram.graph.upward (x.assembly.endMap x.zbot) false)] = _
  rw [x.colour_endMap_zbot, x.upward_endMap_zbot]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the top base of the mark. -/
theorem baseWord_coupon_true : x.diagram.baseWord x.coupon true =
    [(D.colouring.ribbon x.r, (x.ztop.2 == D.graph.dir x.r) == false)] := by
  unfold baseWord
  rw [legs_coupon, legs_none_true]
  show [(x.diagram.colouring.ribbon (x.assembly.endMap x.ztop).1,
    x.diagram.graph.upward (x.assembly.endMap x.ztop) false)] = _
  rw [x.colour_endMap_ztop, x.upward_endMap_ztop]

/-! ### The plugs -/

/-- Morphisms from the unit to the products of the words of the feet of the coupons of the
diagram with the mark, as such morphisms for the coupons of the diagram. -/
def plugRestrict (p : ∀ c', 𝟙_ V ⟶ listObj signedObj (x.diagram.footWord c'))
    (c : Fin D.graph.coupons) : 𝟙_ V ⟶ listObj signedObj (D.footWord c) :=
  p (x.old c) ≫ (castIso signedObj (x.footWord_old c)).hom

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The morphism for an old coupon through its restriction. -/
theorem plugRestrict_comp (p : ∀ c', 𝟙_ V ⟶ listObj signedObj (x.diagram.footWord c'))
    (c : Fin D.graph.coupons) :
    x.plugRestrict p c ≫ (castIso signedObj (x.footWord_old c).symm).hom = p (x.old c) := by
  unfold plugRestrict
  rw [Category.assoc, castIso_hom_trans]
  exact Category.comp_id _

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The plug of an old coupon** is its plug in the diagram. -/
theorem plug_old (θ : 𝟭 V ≅ 𝟭 V) (c : Fin D.graph.coupons) :
    x.diagram.plug θ (x.old c) =
      D.plug θ c ≫ (castIso signedObj (x.footWord_old c).symm).hom :=
  plugOfHom_congr θ _ _ _ _ (x.baseWord_old c false) (x.baseWord_old c true) (x.arrow_old c)

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The plugs of the old coupons** are the plugs of the coupons of the diagram. -/
theorem plugRestrict_plug (θ : 𝟭 V ≅ 𝟭 V) : x.plugRestrict (x.diagram.plug θ) = D.plug θ := by
  funext c
  unfold plugRestrict
  rw [x.plug_old θ c, Category.assoc, castIso_hom_trans]
  exact Category.comp_id _

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The tensor product of the morphisms put in at the feet of a list of old coupons. -/
theorem plugs_map_old (p : ∀ c', 𝟙_ V ⟶ listObj signedObj (x.diagram.footWord c'))
    (σ : List (Fin D.graph.coupons)) :
    x.diagram.plugs p (σ.map x.old) =
      D.plugs (x.plugRestrict p) σ ≫ (castIso signedObj (x.footWords_map_old σ).symm).hom := by
  induction σ with
  | nil => exact (Category.comp_id (𝟙 (𝟙_ V))).symm
  | cons c σ ih =>
    show (λ_ (𝟙_ V)).inv ≫ (p (x.old c) ⊗ₘ x.diagram.plugs p (σ.map x.old)) ≫
        (appIso signedObj (x.diagram.footWord (x.old c))
          (x.diagram.footWords (σ.map x.old))).inv =
      ((λ_ (𝟙_ V)).inv ≫ (x.plugRestrict p c ⊗ₘ D.plugs (x.plugRestrict p) σ) ≫
        (appIso signedObj (D.footWord c) (D.footWords σ)).inv) ≫ _
    rw [ih, ← x.plugRestrict_comp p c, ← tensorHom_comp_tensorHom, Category.assoc,
      castIso_tensorHom_appIso_inv]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The morphism that puts in morphisms at the feet of a list of old coupons** is that of
the diagram for the restricted morphisms. -/
theorem plugInsert_map_old (p : ∀ c', 𝟙_ V ⟶ listObj signedObj (x.diagram.footWord c'))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ D.footWords σ)
    (hw' : A'.colWord = A.colWord ++ x.diagram.footWords (σ.map x.old)) :
    x.diagram.plugInsert p (σ.map x.old) hw' = D.plugInsert (x.plugRestrict p) σ hw := by
  unfold plugInsert
  rw [x.plugs_map_old]
  have key : ∀ (w : List (V × Bool)) (h : D.footWords σ = w)
      (hw' : A'.colWord = A.colWord ++ w),
      listObj signedObj A.colWord ◁ (D.plugs (x.plugRestrict p) σ ≫ (castIso signedObj h).hom) ≫
        (appIso signedObj A.colWord w).inv ≫ (castIso signedObj hw'.symm).hom =
      listObj signedObj A.colWord ◁ D.plugs (x.plugRestrict p) σ ≫
        (appIso signedObj A.colWord (D.footWords σ)).inv ≫ (castIso signedObj hw.symm).hom := by
    rintro w rfl hw'
    simp
  rw [reassoc_of% key _ (x.footWords_map_old σ).symm hw']

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The morphism that puts in the plugs at the feet of a list of old coupons** is the same
for the diagram and for the diagram with the mark. -/
theorem plugInsert_plug_map_old (θ : 𝟭 V ≅ 𝟭 V) (σ : List (Fin D.graph.coupons))
    {A' : Boundary V} (hw : A'.colWord = A.colWord ++ D.footWords σ)
    (hw' : A'.colWord = A.colWord ++ x.diagram.footWords (σ.map x.old)) :
    x.diagram.plugInsert (x.diagram.plug θ) (σ.map x.old) hw' =
      D.plugInsert (D.plug θ) σ hw := by
  rw [x.plugInsert_map_old _ σ hw hw', x.plugRestrict_plug θ]

end Cut

end Diagram

end RibbonGraphB

end

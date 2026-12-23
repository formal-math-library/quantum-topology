/-
Putting in the plug of a coupon without ribbons on its bottom base, below a diagram without
bottom points.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Plug

/-!
# The plug of a coupon without bottom legs

Let `D` be a ribbon diagram, coloured by a ribbon category, whose bottom has no point, and let
`c` be a coupon of `D` with no ribbon attached to its bottom base. Then the plug of `c` is the
colour of `c`, between comparisons of tensor products, and the morphism that puts it in to the
right of the empty bottom is the colour of `c`, between equalities of objects
(`RibbonGraphB.Diagram.plugInsert_singleton_of_nil`).

* `RibbonGraphB.Diagram.plugInsert_of_colWord_eq_nil`: putting in plugs below a diagram without
  bottom points.
* `RibbonGraphB.Diagram.plugs_singleton`: the product of the plugs of a list with one coupon.
* `RibbonGraphB.Diagram.plug_of_legs_false_eq_nil`: the plug of a coupon without ribbons on its
  bottom base.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] in
/-- The comparisons of the two tensor products of two equal lists differ by the equality of the
products. -/
theorem tensorListIso_hom_castIso_inv {S : Type*} (o : S → V) {l l' : List S} (e : l = l')
    (E : tensorList (l.map o) = tensorList (l'.map o)) :
    (tensorListIso o l).hom ≫ (castIso o e).hom ≫ (tensorListIso o l').inv = eqToHom E := by
  subst e
  simp

namespace Boundary

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The evaluation of an object whose word of colours is empty is the unit object. -/
theorem evalObj_of_colWord_eq_nil {A : Boundary V} (h : A.colWord = []) : A.evalObj = 𝟙_ V := by
  have h' : A.pointList = [] := List.map_eq_nil_iff.1 h
  rw [evalObj, h']
  rfl

end Boundary

namespace Diagram

variable {A B : Boundary V} (D : Diagram A B)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **Putting in plugs below a diagram without bottom points.** If the word of colours of the
bottom of the diagram is empty, the morphism that puts morphisms from the unit in at the feet of
a list of coupons is their product, between the identification of the evaluation of the bottom
with the unit object and the comparison of the evaluation of the new bottom. -/
theorem plugInsert_of_colWord_eq_nil (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ D.footWords σ) (hA : A.colWord = [])
    (hw' : D.footWords σ = A'.colWord) :
    D.plugInsert p σ hw =
      eqToHom (Boundary.evalObj_of_colWord_eq_nil hA) ≫ D.plugs p σ ≫
        (castIso signedObj hw').hom ≫ A'.evalObjIso.inv := by
  have key : ∀ {L : List V} {w w' w'' : List (V × Bool)} (hL : L = w.map signedObj)
      (hw0 : w = []) (hw : w'' = w ++ w') (g : 𝟙_ V ⟶ listObj signedObj w')
      (h1 : tensorList L = 𝟙_ V) (h2 : w' = w''),
      (eqToHom (congrArg tensorList hL) ≫ (tensorListIso signedObj w).hom) ≫ (ρ_ _).inv ≫
          listObj signedObj w ◁ g ≫ (appIso signedObj w w').inv ≫
            (castIso signedObj hw.symm).hom =
        eqToHom h1 ≫ g ≫ (castIso signedObj h2).hom := by
    intro L w w' w'' hL hw0 hw g h1 h2
    subst hw0
    subst hL
    obtain rfl : w' = w'' := h2
    change (𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)) ≫ (ρ_ (𝟙_ V)).inv ≫ 𝟙_ V ◁ g ≫ (λ_ _).hom ≫ 𝟙 _ =
      𝟙 (𝟙_ V) ≫ g ≫ 𝟙 _
    simp [unitors_equal]
  have h := key A.map_ptObj_pointList hA hw (D.plugs p σ)
    (Boundary.evalObj_of_colWord_eq_nil hA) hw'
  rw [plugInsert, Boundary.evalObjIso]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc] at h ⊢
  rw [reassoc_of% h]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The product of the morphisms put in at the feet of a list with one coupon is the morphism
of that coupon. -/
theorem plugs_singleton (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (c : Fin D.graph.coupons) (h : D.footWords [c] = D.footWord c) :
    D.plugs p [c] ≫ (castIso signedObj h).hom = p c := by
  change ((λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ 𝟙 (𝟙_ V)) ≫ (appIso signedObj (D.footWord c) []).inv) ≫
    (castIso signedObj (List.append_nil (D.footWord c))).hom = p c
  rw [Category.assoc, Category.assoc, appIso_nil_right_inv, tensorHom_id, rightUnitor_naturality,
    ← unitors_equal, Iso.inv_hom_id_assoc]

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The plug of a coupon without ribbons on its bottom base** is the colour of the coupon,
from the unit object, followed by the comparison of the two tensor products of the word of the
top base. -/
theorem plug_of_legs_false_eq_nil (θ : 𝟭 V ≅ 𝟭 V) (c : Fin D.graph.coupons)
    (hc : D.graph.legs c false = [])
    (h1 : 𝟙_ V = D.graph.baseColour D.colouring.ribbon c false)
    (hT : D.graph.baseColour D.colouring.ribbon c true =
      tensorList ((D.baseWord c true).map signedObj))
    (h2 : D.baseWord c true = D.footWord c) :
    D.plug θ c = eqToHom h1 ≫ D.colouring.coupon c ≫ eqToHom hT ≫
      (tensorListIso signedObj (D.baseWord c true)).hom ≫ (castIso signedObj h2).hom := by
  have key : ∀ (w₀ w₁ : List (V × Bool)) (h0 : w₀ = []) {S T : V}
      (hS : tensorList ((flipWord w₀).map signedObj) = S) (g : S ⟶ T)
      (hT : T = tensorList (w₁.map signedObj)) (h1 : 𝟙_ V = S) (h2 : w₁ = w₀.reverse ++ w₁),
      (wordPairing θ w₀).coevaluation' ≫
          listObj signedObj w₀.reverse ◁ ((tensorListIso signedObj (flipWord w₀)).inv ≫
            eqToHom hS ≫ g ≫ eqToHom hT ≫ (tensorListIso signedObj w₁).hom) ≫
            (appIso signedObj w₀.reverse w₁).inv =
        eqToHom h1 ≫ g ≫ eqToHom hT ≫ (tensorListIso signedObj w₁).hom ≫
          (castIso signedObj h2).hom := by
    intro w₀ w₁ h0 S T hS g hT h1 h2
    subst h0
    subst hS
    change (ρ_ (𝟙_ V)).inv ≫ 𝟙_ V ◁ (𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) ≫ g ≫ eqToHom hT ≫
        (tensorListIso signedObj w₁).hom) ≫ (λ_ _).hom =
      𝟙 (𝟙_ V) ≫ g ≫ eqToHom hT ≫ (tensorListIso signedObj w₁).hom ≫ 𝟙 _
    simp [unitors_equal]
  have h0 : D.baseWord c false = [] := by rw [baseWord, hc, List.map_nil]
  exact key (D.baseWord c false) (D.baseWord c true) h0
    (congrArg tensorList (D.map_signedObj_flipWord_baseWord c)) (D.colouring.coupon c) hT h1 h2

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **Putting in the plug of a coupon without bottom legs below a diagram without bottom
points.** Let the word of colours of the bottom of the diagram be empty and let no ribbon be
attached to the bottom base of the coupon `c`. The morphism that puts in the plug of `c` at its
feet is the colour of `c`, between equalities of objects. -/
theorem plugInsert_singleton_of_nil (θ : 𝟭 V ≅ 𝟭 V) (c : Fin D.graph.coupons) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ D.footWords [c]) (hA : A.colWord = [])
    (hc : D.graph.legs c false = [])
    (h1 : A.evalObj = D.graph.baseColour D.colouring.ribbon c false)
    (h2 : D.graph.baseColour D.colouring.ribbon c true = A'.evalObj) :
    D.plugInsert (D.plug θ) [c] hw = eqToHom h1 ≫ D.colouring.coupon c ≫ eqToHom h2 := by
  have h0 : D.baseWord c false = [] := by rw [baseWord, hc, List.map_nil]
  have h3 : D.baseWord c true = D.footWord c := by rw [footWord, h0, List.reverse_nil, List.nil_append]
  have h4 : D.footWord c = A'.colWord := by
    rw [hw, hA, List.nil_append]
    exact (List.append_nil _).symm
  have h6 : D.footWords [c] = D.footWord c := List.append_nil _
  have h5 : D.footWords [c] = A'.colWord := h6.trans h4
  have e1 : (castIso signedObj h5).hom = (castIso signedObj h6).hom ≫ (castIso signedObj h4).hom :=
    (castIso_hom_trans signedObj _ _).symm
  have e2 := D.plugs_singleton (D.plug θ) c h6
  have hT : D.graph.baseColour D.colouring.ribbon c true =
      tensorList ((D.baseWord c true).map signedObj) :=
    congrArg tensorList (D.map_signedObj_baseWord_true c).symm
  have e3 := D.plug_of_legs_false_eq_nil θ c hc
    ((Boundary.evalObj_of_colWord_eq_nil hA).symm.trans h1) hT h3
  have e4 := tensorListIso_hom_castIso_inv signedObj (h3.trans h4)
    (congrArg (fun l => tensorList (l.map signedObj)) (h3.trans h4))
  rw [D.plugInsert_of_colWord_eq_nil _ _ hw hA h5, e1]
  simp only [Category.assoc]
  rw [reassoc_of% e2, e3, Boundary.evalObjIso]
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc, castIso_hom_trans_assoc]
  rw [reassoc_of% e4]
  simp

end Diagram

end RibbonGraphB

end

/-
The evaluation functor of Reshetikhin and Turaev on the centred objects of the category of
ribbon diagrams over the square, built from an evaluation of diagrams (Cooke, Excision of skein
categories and factorisation homology, Proposition 1.8; Turaev, Theorem I.2.5).
-/
import Canon.Lemmas.RibbonGraph.Eval.Objects
import Canon.Lemmas.RibbonGraph.Eval.Slides
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# From an evaluation of diagrams to the evaluation functor

Let `V` be a linear ribbon category. An *evaluation of diagrams* assigns to every `V`-coloured
ribbon diagram over the square between centred objects a morphism of `V` between the
evaluations of its bottom and of its top. This file states what such an assignment has to
satisfy (`RibbonGraphB.IsCentredEvaluation`) and extends it to a linear functor on the full
subcategory of the centred objects of the category of ribbon diagrams.

## Main definitions and results

* `RibbonGraphB.IsCentredEvaluation`: the conditions on an evaluation of diagrams: invariance
  under isotopy, compatibility with stacking and with the juxtaposition with vertical ribbons,
  and its values on the upright diagrams of the centre plane, on the crossing of two points, on
  the full turn of a point and on the coupons.
* `RibbonGraphB.IsCentredEvaluation.vertical`, `RibbonGraphB.IsCentredEvaluation.assoc`,
  `RibbonGraphB.IsCentredEvaluation.leftUnitor`, `RibbonGraphB.IsCentredEvaluation.rightUnitor`:
  the values of the vertical ribbons and of the slides of the associator and the unitors.
* `RibbonGraphB.IsCentredEvaluation.evalHom`: the linear extension to morphisms.
* `RibbonGraphB.IsCentredEvaluation.functor`: the evaluation functor on centred objects.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

open Boundary

/-- The conditions on an evaluation `ev` of the `V`-coloured ribbon diagrams over the square
between centred objects, in a braided monoidal category `V` with duals and an automorphism `θ`
of its identity functor.

* Diagrams that differ by an isotopy have the same value.
* The value of a stack is the composite of the values.
* The value of the juxtaposition of the vertical ribbons over a centred object with a diagram
  on their right is the value of the diagram whiskered on the left by the evaluation of the
  object, between the tensor products of the evaluations of the objects.
* The value of the juxtaposition of a diagram without coupons and without annular ribbons with
  the vertical ribbons over a centred object on its right is the value of the diagram whiskered
  on the right by the evaluation of the object.
* A diagram without coupons whose ribbons lie in the centre plane `x = 1 / 2`, are framed
  towards the viewer and have no horizontal tangent has an identity as value: its bottom and its
  top have the same list of colours and directions.
* The crossing of two single points at the centre of the square has the braiding of `V` as
  value, and the full turn of such a point has the component of `θ` as value.
* Every morphism of `V` from the evaluation of the empty object to the evaluation of a centred
  object is the value of a diagram without points on the bottom face.
* A diagram of one coupon and two ribbons of direction `+`, from a point of the bottom face to
  the bottom base of the coupon and from its top base to a point of the top face, lying in the
  centre plane and framed by the first coordinate direction, has the colour of the coupon as
  value, as an arrow of `V`. -/
structure IsCentredEvaluation (θ : 𝟭 V ≅ 𝟭 V)
    (ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
      (A.evalObj ⟶ B.evalObj)) : Prop where
  isotopic : ∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B},
    D.IsotopicB D' → ev hA hB D = ev hA hB D'
  stack : ∀ {A B E : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (hE : E.IsCentred)
    {F : Diagram A B} {G : Diagram B E} {H : Diagram A E},
    F.IsStack G H → ev hA hE H = ev hA hB F ≫ ev hB hE G
  tensorLeft : ∀ {X A B : Boundary V} (_ : X.IsCentred) (hA : A.IsCentred) (hB : B.IsCentred)
    (h : (X.tensor A).IsCentred) (h' : (X.tensor B).IsCentred) {F : Diagram X X}
    {G : Diagram A B} {H : Diagram (X.tensor A) (X.tensor B)}, F.IsVertical → F.IsTensor G H →
    ev h h' H = (evalObjTensor X A).inv ≫ X.evalObj ◁ ev hA hB G ≫ (evalObjTensor X B).hom
  tensorRight : ∀ {A B X : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (_ : X.IsCentred)
    (h : (A.tensor X).IsCentred) (h' : (B.tensor X).IsCentred) {F : Diagram A B}
    {G : Diagram X X} {H : Diagram (A.tensor X) (B.tensor X)}, F.graph.coupons = 0 →
    (∀ r, F.graph.annular r = false) → G.IsVertical → F.IsTensor G H →
    ev h h' H = (evalObjTensor A X).inv ≫ ev hA hB F ▷ X.evalObj ≫ (evalObjTensor B X).hom
  monotone : ∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
    (h : A.pointList.map ptObj = B.pointList.map ptObj), D.graph.coupons = 0 →
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = 1 / 2 ∧ 0 < (D.framing r s).1 ∧
      (deriv (D.strand r) s).2.2 ≠ 0) →
    ev hA hB D = eqToHom (congrArg tensorList h)
  braid : ∀ (P Q : Boundary V) (X Y : V) (d e : Bool),
    P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)} → Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)} →
    ∀ (h : (P.tensor Q).IsCentred) (h' : (Q.tensor P).IsCentred)
      (E : Diagram (P.tensor Q) (Q.tensor P)), E.figure = Boundary.braidFigure P Q →
    ev h h' E =
      (evalObjTensor P Q).inv ≫ (β_ P.evalObj Q.evalObj).hom ≫ (evalObjTensor Q P).hom
  twist : ∀ (P : Boundary V) (X : V) (d : Bool), P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)} →
    ∀ (h : P.IsCentred) (E : Diagram P P), E.figure = P.tubeFigure Block.fullTurn →
    ev h h E = θ.hom.app P.evalObj
  coupon : ∀ {B : Boundary V} (hB : B.IsCentred)
    (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj),
    ∃ D : Diagram Boundary.empty B, ev Boundary.isCentred_empty hB D = f
  planarCoupon : ∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B)
    (c : Fin D.graph.coupons) (r r' : Fin D.graph.ribbons), D.graph.ribbons = 2 →
    D.graph.coupons = 1 → D.graph.dir r = true → D.graph.dir r' = true →
    D.graph.legs c false = [(r, true)] → D.graph.legs c true = [(r', false)] →
    (D.strand r 0).2.2 = 0 → (D.strand r' 1).2.2 = 1 →
    (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand ρ s).1 = 1 / 2 ∧ D.framing ρ s = (1, 0, 0)) →
    (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = 1 / 2) →
    Arrow.mk (ev hA hB D) = Arrow.mk (D.colouring.coupon c)

namespace IsCentredEvaluation

variable {θ : 𝟭 V ≅ 𝟭 V}
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
    (A.evalObj ⟶ B.evalObj)}
  (hev : IsCentredEvaluation θ ev)

include hev

/-! ### Vertical ribbons and the slides of the associator and the unitors -/

/-- A diagram between centred objects whose figure has no coupon and consists of points of the
centre plane with tangent vectors that are not horizontal and framing vectors towards the
viewer has an identity as value. -/
theorem upright {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (E : Diagram A B)
    (h : A.evalObj = B.evalObj) (hw : A.pointList.map ptObj = B.pointList.map ptObj)
    (h0 : E.figure.2 = ∅)
    (hE : ∀ z ∈ E.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1) :
    ev hA hB E = eqToHom h :=
  hev.monotone hA hB E hw (E.coupons_eq_zero_of_figure h0) fun r _ hs =>
    E.upright_of_figure hE r hs

/-- The value of a diagram of vertical ribbons over a centred object is the identity. -/
theorem vertical {A : Boundary V} (hA : A.IsCentred) {E : Diagram A A} (hE : E.IsVertical) :
    ev hA hA E = 𝟙 A.evalObj := by
  refine hev.upright hA hA E rfl rfl ?_ ?_
  · rw [hE]
    rfl
  · rw [hE]
    exact hA.upright_cylinder

/-- The value of the slide of the associator of three centred objects is an identity. -/
theorem assoc {A B D : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (hD : D.IsCentred)
    (h : ((A.tensor B).tensor D).IsCentred) (h' : (A.tensor (B.tensor D)).IsCentred)
    (E : Diagram ((A.tensor B).tensor D) (A.tensor (B.tensor D)))
    (hE : E.figure = Boundary.assocFigure A B D) :
    ev h h' E = eqToHom (evalObj_assoc A B D) := by
  refine hev.upright h h' E _ ?_ ?_ ?_
  · simp only [map_ptObj_pointList_tensor, List.append_assoc]
  · rw [hE, assocFigure_snd]
  · rw [hE]
    rintro z ((hz | hz) | hz)
    · exact hA.upright_tubeFigure (Block.contDiff_slide _ _)
        (Block.app_fst_slide (Block.app_fst_comp Block.app_fst_lHalf Block.app_fst_lHalf)
          Block.app_fst_lHalf) z hz
    · exact hB.upright_tubeFigure (Block.contDiff_slide _ _)
        (Block.app_fst_slide (Block.app_fst_comp Block.app_fst_lHalf Block.app_fst_rHalf)
          (Block.app_fst_comp Block.app_fst_rHalf Block.app_fst_lHalf)) z hz
    · exact hD.upright_tubeFigure (Block.contDiff_slide _ _)
        (Block.app_fst_slide Block.app_fst_rHalf
          (Block.app_fst_comp Block.app_fst_rHalf Block.app_fst_rHalf)) z hz

/-- The value of the slide of the left unitor of a centred object is an identity. -/
theorem leftUnitor {A : Boundary V} (hA : A.IsCentred)
    (h : (Boundary.empty.tensor A).IsCentred) (E : Diagram (Boundary.empty.tensor A) A)
    (hE : E.figure = A.tubeFigure (Block.slide Block.rHalf Block.one)) :
    ev h hA E = eqToHom (evalObj_empty_tensor A) := by
  refine hev.upright h hA E _ ?_ ?_ ?_
  · rw [map_ptObj_pointList_tensor, pointList_empty]
    rfl
  · rw [hE, tubeFigure_snd]
  · rw [hE]
    exact hA.upright_tubeFigure (Block.contDiff_slide _ _)
      (Block.app_fst_slide Block.app_fst_rHalf fun p => by rw [Block.app_one])

/-- The value of the slide of the right unitor of a centred object is an identity. -/
theorem rightUnitor {A : Boundary V} (hA : A.IsCentred)
    (h : (A.tensor Boundary.empty).IsCentred) (E : Diagram (A.tensor Boundary.empty) A)
    (hE : E.figure = A.tubeFigure (Block.slide Block.lHalf Block.one)) :
    ev h hA E = eqToHom (evalObj_tensor_empty A) := by
  refine hev.upright h hA E _ ?_ ?_ ?_
  · rw [map_ptObj_pointList_tensor, pointList_empty, List.map_nil, List.append_nil]
  · rw [hE, tubeFigure_snd]
  · rw [hE]
    exact hA.upright_tubeFigure (Block.contDiff_slide _ _)
      (Block.app_fst_slide Block.app_fst_lHalf fun p => by rw [Block.app_one])

/-! ### The evaluation of morphisms -/

/-- Isomorphic diagrams have the same value. -/
theorem isomorphic {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B}
    (h : D.Isomorphic D') : ev hA hB D = ev hA hB D' := by
  induction h with
  | rel _ _ h => exact hev.isotopic hA hB h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The value of an isomorphism class of diagrams. -/
def evalClass {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (q : Quot (Diagram.Isomorphic (A := A) (B := B))) : A.evalObj ⟶ B.evalObj :=
  Quot.lift (fun D => ev hA hB D) (fun _ _ h => hev.isomorphic hA hB h) q

variable (k : Type w) [CommRing k] [Preadditive V] [Linear k V]

/-- **The evaluation of morphisms** between centred objects: the linear extension of the
evaluation of diagrams to the linear combinations of isomorphism classes of diagrams. -/
def evalHom {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) :
    RibbonCat.Hom k A B →ₗ[k] (A.evalObj ⟶ B.evalObj) :=
  Finsupp.lift (A.evalObj ⟶ B.evalObj) k _ (hev.evalClass hA hB)

/-- The evaluation of the morphism of a diagram is the value of the diagram. -/
@[simp]
theorem evalHom_toHom {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram A B) : hev.evalHom k hA hB (D.toHom k) = ev hA hB D := by
  simp [evalHom, Diagram.toHom, evalClass]

/-- The evaluation of morphisms carries composition, which is stacking, to composition. -/
theorem evalHom_stackHom {A B E : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hE : E.IsCentred) (f : RibbonCat.Hom k A B) (g : RibbonCat.Hom k B E) :
    hev.evalHom k hA hE (RibbonCat.stackHom k f g) =
      hev.evalHom k hA hB f ≫ hev.evalHom k hB hE g := by
  induction f using RibbonCat.hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf', Preadditive.add_comp]
  | smul x F =>
    induction g using RibbonCat.hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg', Preadditive.comp_add]
    | smul y G =>
      obtain ⟨H, hH⟩ := F.exists_isStack G
      simp only [map_smul, LinearMap.smul_apply, RibbonCat.stackHom_toHom k hH, evalHom_toHom,
        hev.stack hA hB hE hH, Linear.smul_comp, Linear.comp_smul]

/-- The evaluation of the identity morphism of a centred object is the identity. -/
theorem evalHom_idHom {A : Boundary V} (hA : A.IsCentred) :
    hev.evalHom k hA hA (RibbonCat.idHom k A) = 𝟙 A.evalObj := by
  obtain ⟨E, hE⟩ := A.exists_isVertical
  rw [RibbonCat.idHom_eq k hE, evalHom_toHom, hev.vertical hA hE]

/-- **The evaluation functor** of an evaluation of diagrams, on the centred objects of the
category of ribbon diagrams: it sends an object to the tensor product of the colours, or duals
of colours, of its points, and a linear combination of classes of diagrams to the linear
combination of their values. -/
def functor : (RibbonCat.centred k V).FullSubcategory ⥤ V where
  obj A := Boundary.evalObj A.obj
  map {A B} f := hev.evalHom k A.property B.property f.hom
  map_id A := hev.evalHom_idHom k A.property
  map_comp {A B E} f g := hev.evalHom_stackHom k A.property B.property E.property f.hom g.hom

/-- The evaluation functor on objects. -/
theorem functor_obj (A : (RibbonCat.centred k V).FullSubcategory) :
    (hev.functor k).obj A = Boundary.evalObj A.obj := rfl

/-- The evaluation functor on morphisms. -/
theorem functor_map {A B : (RibbonCat.centred k V).FullSubcategory} (f : A ⟶ B) :
    (hev.functor k).map f = hev.evalHom k A.property B.property f.hom := rfl

/-- The evaluation functor is additive. -/
instance functor_additive : (hev.functor k).Additive where
  map_add := map_add _ _ _

/-- The evaluation functor is linear over `k`. -/
instance functor_linear : (hev.functor k).Linear k where
  map_smul _ _ := map_smul _ _ _

end IsCentredEvaluation

end RibbonGraphB

end

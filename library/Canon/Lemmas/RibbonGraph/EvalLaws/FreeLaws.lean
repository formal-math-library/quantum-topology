/-
The values of the monotone diagrams, of the twist and of the crossing of two points.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeValue
import Canon.Lemmas.RibbonGraph.EvalLaws.Monotone
import Canon.Lemmas.RibbonGraph.EvalLaws.TwistClass
import Canon.Lemmas.RibbonGraph.TangleBridge.Braid
import Canon.Lemmas.RibbonGraph.TangleBridge.Tensor
import Canon.Lemmas.Tangle.Coloured.ValueBasic
import Canon.Lemmas.Tangle.Coloured.ValueTensor

/-!
# The values of the structure diagrams without coupons

Let `V` be a ribbon category. The value `RibbonGraphB.Diagram.freeVal` of a `V`-coloured ribbon
diagram without coupons between centred boundaries is computed for three kinds of diagrams:

* `RibbonGraphB.Diagram.IsMonotone.freeVal_eq`: a diagram that is monotone in the plane of the
  centres has an identity as value;
* `RibbonGraphB.Diagram.freeVal_eq_of_figure_eq_tubeFigure_fullTurn`: the full turn of a point
  at the centre of the square has the component of the ribbon structure as value;
* `RibbonGraphB.Diagram.freeVal_eq_of_figure_eq_braidFigure`: the crossing of two points at the
  centre of the square has the braiding as value, between the tensorators of the evaluation of
  objects.

The value of a juxtaposition without annular ribbons is the tensor product of the values, between
the tensorators (`RibbonGraphB.Diagram.IsTensor.freeVal_eq`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

/-- A component of a natural automorphism of the identity functor between an isomorphism and its
inverse is the component at the source. -/
theorem CategoryTheory.Iso.hom_comp_app_comp_inv {V : Type u} [Category.{v} V] {Y Z : V}
    (e : Y ≅ Z) (θ : 𝟭 V ≅ 𝟭 V) : e.hom ≫ θ.hom.app Z ≫ e.inv = θ.hom.app Y := by
  have h := θ.hom.naturality e.hom
  simp only [Functor.id_obj, Functor.id_map] at h
  rw [reassoc_of% h, e.hom_inv_id, Category.comp_id]

namespace TangleB.FramedHom

open TangleB.RibbonCat Autonomous

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {v w : List Bool}

/-- The value of a class at coloured words given up to equality, between the transports of the
products of the words. -/
theorem cval_eq_castIso (hθ : TensorCat.IsRibbon θ) (f : FramedHom v w)
    {vb vb' vt vt' : List (C × Bool)} (eb : vb = vb') (et : vt = vt') :
    f.cval hθ vb vt = (castIso signedObj eb).hom ≫ f.cval hθ vb' vt' ≫
      (castIso signedObj et).inv := by
  subst eb et
  simp

/-- The tensor product of a two-letter coloured word, given up to equality as the concatenation
of two words of one letter, is the tensor product of the objects of the two letters. -/
def pairIso {lP lQ lPQ : List (C × Bool)} {x y : C × Bool} (eP : lP = [x]) (eQ : lQ = [y])
    (ePQ : lPQ = lP ++ lQ) : listObj signedObj lPQ ≅ signedObj x ⊗ signedObj y :=
  castIso signedObj ePQ ≪≫ appIso signedObj lP lQ ≪≫
    tensorIso (castIso signedObj eP ≪≫ ρ_ (signedObj x)) (castIso signedObj eQ ≪≫ ρ_ (signedObj y))

/-- **The value of a positive crossing between the products of its letters.** The value of a
class with the positive crossing as a member, at two-letter coloured words given up to equality
as concatenations, is the braiding of the objects of the two letters. -/
theorem pairIso_inv_cval_pairIso_hom (hθ : TensorCat.IsRibbon θ) {f : FramedHom v w}
    {s t : Bool} (hf : f.IsClassOf (FramedTangleB.crossing true (!s) (!t))) (X Y : C)
    {lP lQ lPQ lQP : List (C × Bool)} (eP : lP = [(X, s)]) (eQ : lQ = [(Y, t)])
    (ePQ : lPQ = lP ++ lQ) (eQP : lQP = lQ ++ lP) :
    (pairIso eP eQ ePQ).inv ≫ f.cval hθ lPQ lQP ≫ (pairIso eQ eP eQP).hom =
      (β_ (signedObj (X, s)) (signedObj (Y, t))).hom := by
  subst eP eQ ePQ eQP
  rw [show f.cval hθ ([(X, s)] ++ [(Y, t)]) ([(Y, t)] ++ [(X, s)]) = _ from
    cval_of_isClassOf_crossing_true hθ hf X Y]
  have h₁ : (pairIso (rfl : [(X, s)] = [(X, s)]) (rfl : [(Y, t)] = [(Y, t)]) rfl).inv ≫
      signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom = 𝟙 _ := by
    simp only [pairIso, castIso_refl, Iso.refl_trans, Iso.trans_inv, tensorIso_inv, appIso_cons,
      appIso_nil, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
    monoidal
  have h₂ : signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv ≫
      (pairIso (rfl : [(Y, t)] = [(Y, t)]) (rfl : [(X, s)] = [(X, s)]) rfl).hom = 𝟙 _ := by
    simp only [pairIso, castIso_refl, Iso.refl_trans, Iso.trans_hom, tensorIso_hom, appIso_cons,
      appIso_nil, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
    monoidal
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, Category.comp_id]

end TangleB.FramedHom

namespace RibbonGraphB

open TangleB.RibbonCat Autonomous

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

namespace Boundary

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The comparisons of the evaluations of two boundaries with the same word of colours differ by
the equality of the evaluations. -/
theorem evalObjIso_hom_castIso_inv {A B : Boundary V} (e : A.colWord = B.colWord)
    (E : A.evalObj = B.evalObj) :
    A.evalObjIso.hom ≫ (castIso signedObj e).hom ≫ B.evalObjIso.inv = eqToHom E := by
  have key : ∀ {L L' : List V} {l l' : List (V × Bool)} (h : L = l.map signedObj)
      (h' : L' = l'.map signedObj) (e : l = l') (E : tensorList L = tensorList L'),
      (eqToHom (congrArg tensorList h) ≫ (tensorListIso signedObj l).hom) ≫
        (castIso signedObj e).hom ≫ (tensorListIso signedObj l').inv ≫
          eqToHom (congrArg tensorList h'.symm) = eqToHom E := by
    intro L L' l l' h h' e E
    subst e h h'
    simp
  simpa [evalObjIso] using key A.map_ptObj_pointList B.map_ptObj_pointList e E

end Boundary

namespace Diagram

variable {A B : Boundary V}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The bottom and the top of a monotone diagram have the same word of colours.** -/
theorem IsMonotone.colWord_eq {D : Diagram A B} (hD : D.IsMonotone) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) : A.colWord = B.colWord := by
  have : Nonempty V := ⟨𝟙_ V⟩
  have hcl := hD.isClassOf_strands h0 hA hB D.graph.arcEquiv D.graph.circleEquiv
  have hcl' : (D.tangleClass h0 hA hB).IsClassOf (D.tangle h0 hA hB) :=
    TangleB.FramedHom.isClassOf_mk _ _
  have hadm := hcl.admits_iff.2 (hcl'.admits_iff.1 (D.admits_tangleClass h0 hA hB))
  have h₁ := ((TangleB.FramedHom.admits_strands_iff _).1 hadm).1
  have h₂ : A.colWord.map Prod.snd = B.colWord.map Prod.snd := by
    rw [← hA.signs_eq, ← hB.signs_eq]
    exact hD.signs_eq h0 hA hB
  exact (List.zip_of_prod rfl rfl).trans
    ((congrArg₂ List.zip h₁ h₂).trans (List.zip_of_prod rfl rfl).symm)

/-- **The value of a monotone diagram.** A diagram without coupons between centred boundaries
that is monotone in the plane of the centres has an identity as value: its bottom and its top
have the same word of colours, hence the same list of objects. -/
theorem IsMonotone.freeVal_eq {D : Diagram A B} (hD : D.IsMonotone) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (h : A.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj) :
    D.freeVal hθ h0 hA hB = eqToHom (congrArg tensorList h) := by
  have hcol : A.colWord = B.colWord := hD.colWord_eq h0 hA hB
  have hcl := hD.isClassOf_strands h0 hA hB D.graph.arcEquiv D.graph.circleEquiv
  have hcl' : (D.tangleClass h0 hA hB).IsClassOf (D.tangle h0 hA hB) :=
    TangleB.FramedHom.isClassOf_mk _ _
  have hv := TangleB.FramedHom.cval_of_isClassOf_strands hθ hcl' hcl A.colWord hA.signs_eq.symm
  rw [freeVal, TangleB.FramedHom.cval_eq_castIso hθ _ (rfl : A.colWord = A.colWord) hcol.symm, hv]
  simpa using Boundary.evalObjIso_hom_castIso_inv hcol (congrArg tensorList h)

/-! ### The full turn of a point -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram with the figure of a tube over its bottom has no coupon. -/
theorem coupons_eq_zero_of_figure_eq_tubeFigure {P : Boundary V} {m : ℝ → Block}
    {E : Diagram P P} (hE : E.figure = P.tubeFigure m) : E.graph.coupons = 0 := by
  rw [coupons_eq_zero_iff_figure, hE, Boundary.tubeFigure_snd]

/-- **The value of the full turn.** Let `P` be the object with one point at the centre of the
square, framed by the first coordinate direction, and let `E` be a diagram whose figure is the
figure of the twist of `P`: the vertical ribbon over the point carried along the full turn of
the square. Then the value of `E` is the component of the ribbon structure at the evaluation of
`P`. -/
theorem freeVal_eq_of_figure_eq_tubeFigure_fullTurn {P : Boundary V} {X : V} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {E : Diagram P P}
    (hE : E.figure = P.tubeFigure Block.fullTurn) (h0 : E.graph.coupons = 0)
    (hA : P.IsCentred) : E.freeVal hθ h0 hA hA = θ.hom.app P.evalObj := by
  have hcl : (E.tangleClass h0 hA hA).IsClassOf (E.tangle h0 hA hA) :=
    TangleB.FramedHom.isClassOf_mk _ _
  have hT := IsTangle.isClassOf_twistApp TangleB.FramedHom.stacking hP hE
    (E.isTangle_tangle h0 hA hA)
  rw [TangleB.RibbonCat.twistApp_pt] at hT
  have hv := TangleB.FramedHom.cval_of_isClassOf_twistPt hθ hcl hT X
  have hw : P.colWord = [(X, d)] := Boundary.colWord_of_pts_eq_singleton hP
  rw [freeVal, TangleB.FramedHom.cval_eq_castIso hθ _ hw hw, hv]
  have key := ((P.evalObjIso ≪≫ castIso signedObj hw).hom_comp_app_comp_inv θ)
  simpa using key

/-! ### The crossing of two points -/

omit [Preadditive V] [MonoidalPreadditive V] [RightRigidCategory V] in
/-- A morphism that is the braiding between isomorphisms of its source and of its target with
tensor products, compatible with isomorphisms of the factors, is the braiding of the factors. -/
theorem braiding_of_conj {P' Q' A₀ B₀ PQ QP L L' : V} (t : P' ⊗ Q' ≅ PQ) (t' : Q' ⊗ P' ≅ QP)
    (i : PQ ≅ L) (i' : QP ≅ L') (uP : P' ≅ A₀) (uQ : Q' ≅ B₀) (m : L ⟶ L')
    (g : L ≅ A₀ ⊗ B₀) (g' : L' ≅ B₀ ⊗ A₀)
    (T₁ : t.hom ≫ i.hom ≫ g.hom = uP.hom ⊗ₘ uQ.hom)
    (T₂ : t'.hom ≫ i'.hom ≫ g'.hom = uQ.hom ⊗ₘ uP.hom)
    (M : g.inv ≫ m ≫ g'.hom = (β_ A₀ B₀).hom) :
    i.hom ≫ m ≫ i'.inv = t.inv ≫ (β_ P' Q').hom ≫ t'.hom := by
  have hm : m = g.hom ≫ (β_ A₀ B₀).hom ≫ g'.inv := by
    rw [← M]
    simp
  have h₁ : i.hom ≫ g.hom = t.inv ≫ (uP.hom ⊗ₘ uQ.hom) := by
    rw [← T₁, Iso.inv_hom_id_assoc]
  have e₂ : t' ≪≫ i' ≪≫ g' = tensorIso uQ uP := Iso.ext (by simpa using T₂)
  have h₂ : g'.inv ≫ i'.inv = (uQ.inv ⊗ₘ uP.inv) ≫ t'.hom := by
    have h := congrArg Iso.inv e₂
    simp only [Iso.trans_inv, tensorIso_inv, Category.assoc] at h
    rw [← h]
    simp
  rw [hm]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, BraidedCategory.braiding_naturality_assoc]
  simp

/-- **The value of the crossing of two points.** Let `P` and `Q` be objects with one point each,
at the centre of the square and framed by the first coordinate direction, and let `E` be a
diagram from `P ⊗ Q` to `Q ⊗ P` whose figure is the figure of the braiding of `P` and `Q`. Then
the value of `E` is the braiding of the evaluations of `P` and `Q`, between the tensorators of
the evaluation of objects. -/
theorem freeVal_eq_of_figure_eq_braidFigure {P Q : Boundary V} {X Y : V} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)})
    {E : Diagram (P.tensor Q) (Q.tensor P)} (hE : E.figure = Boundary.braidFigure P Q)
    (h0 : E.graph.coupons = 0) (hA : (P.tensor Q).IsCentred) (hB : (Q.tensor P).IsCentred) :
    E.freeVal hθ h0 hA hB =
      (Boundary.evalObjTensor P Q).inv ≫ (β_ P.evalObj Q.evalObj).hom ≫
        (Boundary.evalObjTensor Q P).hom := by
  have hcl := isClassOf_crossing_of_figure_eq_braidFigure hP hQ hE h0 hA hB
  have hwP : P.colWord = [(X, d)] := Boundary.colWord_of_pts_eq_singleton hP
  have hwQ : Q.colWord = [(Y, e)] := Boundary.colWord_of_pts_eq_singleton hQ
  have M := TangleB.FramedHom.pairIso_inv_cval_pairIso_hom hθ hcl X Y hwP hwQ
    (Boundary.colWord_tensor P Q) (Boundary.colWord_tensor Q P)
  refine braiding_of_conj (Boundary.evalObjTensor P Q) (Boundary.evalObjTensor Q P)
    (P.tensor Q).evalObjIso (Q.tensor P).evalObjIso
    (P.evalObjIso ≪≫ castIso signedObj hwP ≪≫ ρ_ (signedObj (X, d)))
    (Q.evalObjIso ≪≫ castIso signedObj hwQ ≪≫ ρ_ (signedObj (Y, e))) _ _ _ ?_ ?_ M
  · have T := Boundary.evalObjIso_tensor P Q
    simp only [TangleB.FramedHom.pairIso, Iso.trans_hom, tensorIso_hom]
    rw [reassoc_of% T]
    simp only [tensorHom_comp_tensorHom]
  · have T := Boundary.evalObjIso_tensor Q P
    simp only [TangleB.FramedHom.pairIso, Iso.trans_hom, tensorIso_hom]
    rw [reassoc_of% T]
    simp only [tensorHom_comp_tensorHom]

/-! ### Juxtaposition -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] in
/-- A morphism that is a tensor product between isomorphisms of its source and of its target
with tensor products, compatible with isomorphisms of the factors, is the tensor product of the
conjugates of the factors. -/
theorem tensorHom_of_conj {PA PA' PB PB' AA BB LA LA' LB LB' LAA LBB : V}
    (tA : PA ⊗ PA' ≅ AA) (tB : PB ⊗ PB' ≅ BB) (iAA : AA ≅ LAA) (iBB : BB ≅ LBB)
    (iA : PA ≅ LA) (iA' : PA' ≅ LA') (iB : PB ≅ LB) (iB' : PB' ≅ LB')
    (gA : LAA ≅ LA ⊗ LA') (gB : LBB ≅ LB ⊗ LB') (m : LAA ⟶ LBB) (f : LA ⟶ LB) (f' : LA' ⟶ LB')
    (T₁ : tA.hom ≫ iAA.hom ≫ gA.hom = iA.hom ⊗ₘ iA'.hom)
    (T₂ : tB.hom ≫ iBB.hom ≫ gB.hom = iB.hom ⊗ₘ iB'.hom)
    (M : m = gA.hom ≫ (f ⊗ₘ f') ≫ gB.inv) :
    iAA.hom ≫ m ≫ iBB.inv =
      tA.inv ≫ ((iA.hom ≫ f ≫ iB.inv) ⊗ₘ (iA'.hom ≫ f' ≫ iB'.inv)) ≫ tB.hom := by
  have h₁ : iAA.hom ≫ gA.hom = tA.inv ≫ (iA.hom ⊗ₘ iA'.hom) := by
    rw [← T₁, Iso.inv_hom_id_assoc]
  have e₂ : tB ≪≫ iBB ≪≫ gB = tensorIso iB iB' := Iso.ext (by simpa using T₂)
  have h₂ : gB.inv ≫ iBB.inv = (iB.inv ⊗ₘ iB'.inv) ≫ tB.hom := by
    have h := congrArg Iso.inv e₂
    simp only [Iso.trans_inv, tensorIso_inv, Category.assoc] at h
    rw [← h]
    simp
  rw [M]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂]
  simp only [tensorHom_comp_tensorHom_assoc]

/-- **The value of a juxtaposition is the tensor product of the values.** If the diagram `H` is
the juxtaposition of the diagrams `F` and `G`, all without coupons and between centred
boundaries, and `H` has no annular ribbon, then the value of `H` is the tensor product of the
values of `F` and of `G`, between the tensorators of the evaluation of objects. -/
theorem IsTensor.freeVal_eq {A' B' : Boundary V} {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H)
    (hF : F.graph.coupons = 0) (hG : G.graph.coupons = 0) (hH : H.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred)
    (h : (A.tensor A').IsCentred) (h' : (B.tensor B').IsCentred)
    (hann : ∀ r, H.graph.annular r = false) :
    H.freeVal hθ hH h h' =
      (Boundary.evalObjTensor A A').inv ≫
        (F.freeVal hθ hF hA hB ⊗ₘ G.freeVal hθ hG hA' hB') ≫
          (Boundary.evalObjTensor B B').hom := by
  have key := TangleB.FramedHom.cval_of_isTensor hθ
    (hT.isTensor_tangleClass hF hG hH hA hB hA' hB') (H.noCircles_tangleClass hH h h' hann)
    (F.admits_tangleClass hF hA hB) (G.admits_tangleClass hG hA' hB') hA.signs_eq.symm
    hB.signs_eq.symm hA'.signs_eq.symm hB'.signs_eq.symm
  refine tensorHom_of_conj (Boundary.evalObjTensor A A') (Boundary.evalObjTensor B B')
    (A.tensor A').evalObjIso (B.tensor B').evalObjIso A.evalObjIso A'.evalObjIso B.evalObjIso
    B'.evalObjIso
    (castIso signedObj (Boundary.colWord_tensor A A') ≪≫ appIso signedObj A.colWord A'.colWord)
    (castIso signedObj (Boundary.colWord_tensor B B') ≪≫ appIso signedObj B.colWord B'.colWord)
    _ _ _ ?_ ?_ ?_
  · simpa using Boundary.evalObjIso_tensor A A'
  · simpa using Boundary.evalObjIso_tensor B B'
  · rw [TangleB.FramedHom.cval_eq_castIso hθ _ (Boundary.colWord_tensor A A')
      (Boundary.colWord_tensor B B'), key]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]

end Diagram

end RibbonGraphB

end

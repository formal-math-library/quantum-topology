/-
The value of a ribbon diagram without coupons is the value of its class of tangles.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeLaws
import Canon.Lemmas.RibbonGraph.Tail.CutPath

/-!
# The value of a diagram without coupons

A ribbon diagram without coupons has no tails to be cut along: it has one system of tails, the
empty one, the diagram cut along it has the same ribbons, and no plug is put in. So every cutting
of the diagram has the free value of the diagram as its value, and this is the value of the
diagram (`RibbonGraphB.Diagram.val_eq_freeVal`). The values of the monotone diagrams, of the full
turn of a point and of the crossing of two points follow.

* `RibbonGraphB.Diagram.Cutting.val_eq_freeVal`: the value of a cutting of a diagram without
  coupons.
* `RibbonGraphB.Diagram.Cutting.ofCouponsEqZero`: the cutting of a diagram without coupons.
* `RibbonGraphB.Diagram.val_eq_freeVal`: the value of a diagram without coupons.
* `RibbonGraphB.Diagram.IsMonotone.val_eq`, `RibbonGraphB.Diagram.val_eq_of_figure_eq_braidFigure`,
  `RibbonGraphB.Diagram.val_eq_of_figure_eq_tubeFigure_fullTurn`: the values of the structure
  diagrams.
* `RibbonGraphB.Diagram.annular_eq_false_of_figure_eq_braidFigure`,
  `RibbonGraphB.Diagram.annular_eq_false_of_figure_eq_tubeFigure_fullTurn`: the crossing and the
  full turn have no annular ribbon.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

/-- Cutting the coupons out of a ribbon graph without coupons does not change it. -/
theorem cut_eq_self (Γ : RibbonGraphB) (h : Γ.coupons = 0) : Γ.cut = Γ := by
  obtain ⟨n, m, dir, ann, legs, h1, h2, h3⟩ := Γ
  obtain rfl : m = 0 := h
  simp only [cut, RibbonGraphB.mk.injEq, heq_eq_eq, true_and]
  funext c
  exact c.elim0

/-- No base of a ribbon of a ribbon graph without coupons is attached to a coupon. -/
theorem legOf_eq_none_of_coupons_eq_zero (Γ : RibbonGraphB) (h : Γ.coupons = 0)
    (b : Fin Γ.ribbons × Bool) : Γ.legOf b = none :=
  Γ.legOf_eq_none_iff.2 fun c => (Fin.cast h c).elim0

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The cut ribbons of a diagram without coupons are its ribbons. -/
theorem cutStrand_of_coupons_eq_zero (h0 : D.graph.coupons = 0) (δ : ℝ)
    (r : Fin D.graph.ribbons) : τ.cutStrand δ r = D.strand r := by
  funext s
  have h := D.graph.legOf_eq_none_of_coupons_eq_zero h0
  simp [cutStrand, cutPath, cutParam, τ.endOn_of_none (h _), τ.endLead_of_none (h _)]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The framings of the cut ribbons of a diagram without coupons are its framings. -/
theorem cutFraming_of_coupons_eq_zero (h0 : D.graph.coupons = 0) (δ : ℝ)
    (r : Fin D.graph.ribbons) : τ.cutFraming δ r = D.framing r := by
  funext s
  have h := D.graph.legOf_eq_none_of_coupons_eq_zero h0
  simp [cutFraming, cutFramePath, cutParam, τ.endOn_of_none (h _), τ.endLead_of_none (h _)]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A system of tails of a diagram without coupons has no feet. -/
theorem feet_of_coupons_eq_zero (h0 : D.graph.coupons = 0) : τ.feet = ∅ := by
  have : IsEmpty D.graph.Leg := ⟨fun ℓ => (Fin.cast h0 ℓ.1).elim0⟩
  exact range_eq_empty _

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram without coupons has its own ribbons as cut ribbons, for every system of tails. -/
theorem hasStrands_of_coupons_eq_zero (h0 : D.graph.coupons = 0) (δ : ℝ) :
    D.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) := by
  refine ⟨(D.graph.cut_eq_self h0).symm, fun r t => ⟨?_, ?_⟩⟩
  · exact (congrFun (τ.cutStrand_of_coupons_eq_zero h0 δ r) t).symm
  · exact (congrFun (τ.cutFraming_of_coupons_eq_zero h0 δ r) t).symm

end TailSystem

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- Putting in no plug to the right of a boundary is the identity. -/
theorem plugInsert_nil (D : Diagram A B) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hw : A.colWord = A.colWord ++ D.footWords []) : D.plugInsert p [] hw = 𝟙 _ := by
  have h := appIso_nil_right_inv signedObj A.colWord
  have e : (castIso signedObj hw.symm).hom = (castIso signedObj (List.append_nil A.colWord)).hom :=
    rfl
  rw [plugInsert, e]
  change A.evalObjIso.hom ≫ (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ 𝟙 (𝟙_ V) ≫
    (appIso signedObj A.colWord []).inv ≫ (castIso signedObj (List.append_nil A.colWord)).hom ≫
      A.evalObjIso.inv = 𝟙 _
  rw [reassoc_of% h]
  simp

namespace Cutting

/-- **The value of a cutting of a diagram without coupons** is the free value of the diagram,
whatever is put in at the feet: there are no feet. -/
theorem val_eq_freeVal (h0 : D.graph.coupons = 0) (X : D.Cutting)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = D.freeVal hθ h0 hA hB := by
  obtain ⟨τ, σ, A', E, -, -, -, -, -, hcut, hw⟩ := X
  obtain rfl : σ = [] := List.eq_nil_iff_forall_not_mem.2 fun c _ => (Fin.cast h0 c).elim0
  obtain rfl : A' = A := Boundary.eq_of_pts_eq (by
    rw [hcut.pts_eq, τ.feet_of_coupons_eq_zero h0, union_empty])
  obtain ⟨-, -, δ, -, hE⟩ := hcut.exists_width
  have hT := E.isTangle_tangle hcut.coupons_eq_zero hA hB
  have hT' : D.IsTangle (E.tangle hcut.coupons_eq_zero hA hB) :=
    hT.of_hasStrands hE (τ.hasStrands_of_coupons_eq_zero h0 δ)
  have hcl : E.tangleClass hcut.coupons_eq_zero hA hB = D.tangleClass h0 hA hB :=
    (TangleB.FramedHom.isClassOf_mk _ _).eq (hT'.isClassOf h0 hA hB)
  rw [val_eq]
  show D.plugInsert p [] hw ≫ E.freeVal hθ hcut.coupons_eq_zero hA hB = _
  rw [plugInsert_nil, Category.id_comp, freeVal, freeVal, hcl]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The cutting of a diagram without coupons**: no tails, and the diagram itself as the cut
diagram. -/
def ofCouponsEqZero (D : Diagram A B) (h0 : D.graph.coupons = 0) : D.Cutting where
  tails c := (Fin.cast h0 c).elim0
  order := []
  bottom := A
  diagram := D
  isFanClear := by
    constructor <;> intro c <;> exact (Fin.cast h0 c).elim0
  isMonotone c := (Fin.cast h0 c).elim0
  column_eq c := (Fin.cast h0 c).elim0
  isRightFooted _ _ c := (Fin.cast h0 c).elim0
  isFootOrder := ⟨fun c => (Fin.cast h0 c).elim0, List.Pairwise.nil⟩
  isCut :=
    ⟨by rw [TailSystem.feet_of_coupons_eq_zero _ h0, union_empty], 1,
      fun δ _ => ⟨D, TailSystem.hasStrands_of_coupons_eq_zero _ h0 δ⟩, 1 / 2,
      ⟨by norm_num, by norm_num⟩, TailSystem.hasStrands_of_coupons_eq_zero _ h0 _⟩
  colWord_bottom := (List.append_nil _).symm

end Cutting

/-- **The value of a diagram without coupons** between centred boundaries is its free value:
the value of the class of its tangles. -/
theorem val_eq_freeVal (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    D.val hθ hA hB = D.freeVal hθ h0 hA hB := by
  rw [val, dif_pos ⟨Cutting.ofCouponsEqZero D h0⟩]
  exact Cutting.val_eq_freeVal hθ h0 _ _ hA hB

/-! ### The values of the structure diagrams -/

/-- **The value of a monotone diagram.** A diagram without coupons between centred boundaries
that is monotone in the plane of the centres has an identity as value: its bottom and its top
have the same list of objects. -/
theorem IsMonotone.val_eq (hD : D.IsMonotone) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (h : A.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj) :
    D.val hθ hA hB = eqToHom (congrArg tensorList h) := by
  rw [val_eq_freeVal hθ h0, hD.freeVal_eq hθ h0 hA hB h]

/-- **The value of the full turn of a point.** Let `P` be the object with one point at the
centre of the square, framed by the first coordinate direction, and let `E` be a diagram whose
figure is the figure of the twist of `P`. Then the value of `E` is the component of the ribbon
structure at the evaluation of `P`. -/
theorem val_eq_of_figure_eq_tubeFigure_fullTurn {P : Boundary V} {X : V} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {E : Diagram P P}
    (hE : E.figure = P.tubeFigure Block.fullTurn) (hA : P.IsCentred) :
    E.val hθ hA hA = θ.hom.app P.evalObj := by
  have h0 := coupons_eq_zero_of_figure_eq_tubeFigure hE
  rw [val_eq_freeVal hθ h0, freeVal_eq_of_figure_eq_tubeFigure_fullTurn hθ hP hE h0 hA]

/-- **The value of the crossing of two points.** Let `P` and `Q` be objects with one point each,
at the centre of the square and framed by the first coordinate direction, and let `E` be a
diagram from `P ⊗ Q` to `Q ⊗ P` whose figure is the figure of the braiding of `P` and `Q`. Then
the value of `E` is the braiding of the evaluations of `P` and `Q`, between the tensorators of
the evaluation of objects. -/
theorem val_eq_of_figure_eq_braidFigure {P Q : Boundary V} {X Y : V} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)})
    {E : Diagram (P.tensor Q) (Q.tensor P)} (hE : E.figure = Boundary.braidFigure P Q)
    (hA : (P.tensor Q).IsCentred) (hB : (Q.tensor P).IsCentred) :
    E.val hθ hA hB =
      (Boundary.evalObjTensor P Q).inv ≫ (β_ P.evalObj Q.evalObj).hom ≫
        (Boundary.evalObjTensor Q P).hom := by
  have h0 := coupons_eq_zero_of_figure_eq_braidFigure hE
  rw [val_eq_freeVal hθ h0, freeVal_eq_of_figure_eq_braidFigure hθ hP hQ hE h0 hA hB]

/-! ### The structure diagrams have no annular ribbons -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram without coupons between centred boundaries has no annular ribbon when its tangle
belongs to a class of framed tangles without closed components. -/
theorem annular_eq_false_of_isClassOf (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {v w : List Bool} {f : TangleB.FramedHom v w}
    (hf : f.IsClassOf (D.tangle h0 hA hB)) (hc : f.NoCircles) (r : Fin D.graph.ribbons) :
    D.graph.annular r = false := by
  obtain ⟨a, T, hT⟩ := hc
  have h := (hf.components hT).2
  unfold RibbonGraphB.numCircles at h
  rw [Fintype.card_eq_zero_iff] at h
  by_contra hr
  exact h.false ⟨r, by simpa using hr⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The full turn of a point has no annular ribbon. -/
theorem annular_eq_false_of_figure_eq_tubeFigure_fullTurn {P : Boundary V} {X : V} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {E : Diagram P P}
    (hE : E.figure = P.tubeFigure Block.fullTurn) (hA : P.IsCentred)
    (r : Fin E.graph.ribbons) : E.graph.annular r = false := by
  have h0 := coupons_eq_zero_of_figure_eq_tubeFigure hE
  have hT := IsTangle.isClassOf_twistApp TangleB.FramedHom.stacking hP hE
    (E.isTangle_tangle h0 hA hA)
  rw [TangleB.RibbonCat.twistApp_pt] at hT
  exact E.annular_eq_false_of_isClassOf h0 hA hA hT
    (TangleB.FramedHom.noCircles_real_twistPt d) r

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The crossing of two points has no annular ribbon. -/
theorem annular_eq_false_of_figure_eq_braidFigure {P Q : Boundary V} {X Y : V} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)})
    {E : Diagram (P.tensor Q) (Q.tensor P)} (hE : E.figure = Boundary.braidFigure P Q)
    (hA : (P.tensor Q).IsCentred) (hB : (Q.tensor P).IsCentred) (r : Fin E.graph.ribbons) :
    E.graph.annular r = false := by
  have h0 := coupons_eq_zero_of_figure_eq_braidFigure hE
  exact E.annular_eq_false_of_isClassOf h0 hA hB (TangleB.FramedHom.isClassOf_mk _ _)
    ⟨_, _, isClassOf_crossing_of_figure_eq_braidFigure hP hQ hE h0 hA hB⟩ r

end Diagram

end RibbonGraphB

end

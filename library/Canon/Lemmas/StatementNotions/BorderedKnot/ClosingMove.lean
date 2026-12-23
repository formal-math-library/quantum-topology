/-
A crossing directly above the marked minimum does not change the homotopy type over F[U].
-/
import Canon.Lemmas.BorderedKnot.Invariance.Words
import Canon.Lemmas.StatementNotions.BorderedKnot.ClosingHomotopy

/-!
# The homotopy type over `F[U]` along words joined by moves

Over the last line the crossing directly above the marked minimum has its north corner only, and
the terminal module below it acts as the one above it.  So the crossing keeps the closed up
complex up to the names of its generators, and with the moves of pieces two marked sliced diagrams
whose words are joined by moves have homotopy equivalent complexes over `F[U]`, `U = v ^ 2`.

## Main results

* `BorderedKnot.homotopyEquivalent_closing`: the closing move.
* `BorderedKnot.MarkedSlicedDiagram.homotopyEquivalent_complex_of_markedEquiv`: the assembly.
-/

namespace BorderedKnot

open Diagram SliceAlgebra DAOperations Coefficients Finset BigradedVComplex

attribute [local instance] Classical.propDecidable

variable {S : Finset ℕ}

/-- A bimodule of the exchange of the two points of the last line that acts at its only generator
over the middle interval by exchanging keeps the closed up complex. -/
theorem homotopyEquivalent_closeUpV_box (hS : S = {1} ∨ S = {2})
    (P : DAOperations 2 1 (S.image (Equiv.swap 1 2)) 2 1 S) (g₀ : P.Gen)
    (hright : P.right g₀ = middleState) (hleft : P.left g₀ = middleState)
    (honly : ∀ g, P.right g = middleState → g = g₀)
    (hM : P.maslov g₀ = 0) (hA : P.alexander g₀ = 0)
    (hlong : ∀ g as g', 2 < as.length → P.op g as g' = 0)
    (hnone : P.op g₀ [] g₀ = 0) (htwo : ∀ b b', P.op g₀ [b, b'] g₀ = 0)
    (hone : ∀ b : PureElement 2 1 S, b.left = middleState → b.right = middleState →
      P.op g₀ [b] g₀ = exchanged b)
    (X : DAOperations 2 1 S 0 0 ∅) (hX : X.IsDABimodule)
    (hstate : ∀ x, X.left x = middleState) :
    HomotopyEquivalent (closeUpV X) (closeUpV (P.box X)) := by
  let t₀ : {x : IdemState 2 1 // IsTerminalState (S.image (Equiv.swap 1 2)) x} :=
    ⟨middleState, Or.inl rfl⟩
  let u₀ : {x : IdemState 2 1 // IsTerminalState S x} := ⟨middleState, Or.inl rfl⟩
  let e : ClosedGen X ≃ ClosedGen (P.box X) :=
    { toFun := fun p => ⟨(t₀, ⟨(g₀, p.1.2), hright.trans (hstate _).symm⟩), hleft.symm⟩
      invFun := fun q => ⟨(u₀, q.1.2.1.2), (hstate _).symm⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (p.2.trans (hstate _)).symm) rfl)
      right_inv := fun q => by
        have hg : q.1.2.1.1 = g₀ := honly _ (q.1.2.2.trans (hstate _))
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext (Prod.ext hg.symm rfl)))
        show middleState = q.1.1.1
        exact hleft.symm.trans ((congrArg P.left hg).symm.trans q.2.symm) }
  have hu : ∀ p : ClosedGen X, p.1.1 = u₀ := fun p => Subtype.ext (p.2.trans (hstate _))
  refine homotopyEquivalent_of_equiv (C := closeUpV X) (C' := closeUpV (P.box X)) e
    (fun p => ?_) (fun p => ?_) fun p q => ?_
  · change P.maslov g₀ + X.maslov p.1.2 = X.maslov p.1.2
    rw [hM, zero_add]
  · change uvAlexander (S.image (Equiv.swap 1 2)) t₀ + (P.alexander g₀ + X.alexander p.1.2) =
      uvAlexander S p.1.1 + X.alexander p.1.2
    simp [uvAlexander, t₀, hA, hu p, u₀, middleState]
  · change UVRing.onV (uvActOn _ t₀ ((P.box X).op ⟨(g₀, p.1.2), _⟩ [] ⟨(g₀, q.1.2), _⟩) t₀) =
      UVRing.onV (uvActOn S p.1.1 (X.op p.1.2 [] q.1.2) q.1.1)
    rw [hu p, hu q]
    refine (congrArg (fun a => UVRing.onV (uvActOn _ t₀ a t₀))
      (box_op_of_length_two hlong _ _ _)).trans ?_
    have hzero : ∀ a : SliceAlgebra 2 1 S, ∀ z : X.Gen, extend (fun b => extend
        (fun b' => P.op g₀ [b, b'] g₀) (X.op z [] q.1.2)) a = 0 := fun a z =>
      LinearMap.congr_fun (g := 0) (ext_basisElem fun b => by
        rw [extend_basisElem]
        exact LinearMap.congr_fun (g := 0) (ext_basisElem fun b' => by
          rw [extend_basisElem]
          exact htwo b b') _) a
    simp only [hnone, ite_self, zero_add, splitSum, hzero, Finset.sum_const_zero, add_zero,
      uvActOn]
    refine congrArg UVRing.onV ((LinearMap.congr_fun
      (f := (extend fun r => uvAct (S.image (Equiv.swap 1 2)) t₀ r t₀).comp
        (extend fun b => P.op g₀ [b] g₀))
      (g := extend fun b => extend
        (fun r => uvAct (S.image (Equiv.swap 1 2)) t₀ r t₀) (P.op g₀ [b] g₀))
      (ext_basisElem fun b => by rw [LinearMap.comp_apply, extend_basisElem, extend_basisElem])
      _).trans (extend_congr_of_coeff _ fun b hb => ?_))
    obtain ⟨hl, hr⟩ := hX.outgoing _ _ _ b hb
    rw [hone b (hl.trans (hstate _)) (hr.trans (hstate _))]
    exact uvActOn_exchanged hS b (hl.trans (hstate _)) (hr.trans (hstate _)) u₀ rfl t₀ rfl

/-- The box product with such a bimodule keeps the complex over `F[v ^ 2]`. -/
theorem homotopyEquivalent_restrict_box (hS : S = {1} ∨ S = {2})
    (P : DAOperations 2 1 (S.image (Equiv.swap 1 2)) 2 1 S) (g₀ : P.Gen)
    (hright : P.right g₀ = middleState) (hleft : P.left g₀ = middleState)
    (honly : ∀ g, P.right g = middleState → g = g₀)
    (hM : P.maslov g₀ = 0) (hA : P.alexander g₀ = 0)
    (hlong : ∀ g as g', 2 < as.length → P.op g as g' = 0)
    (hnone : P.op g₀ [] g₀ = 0) (htwo : ∀ b b', P.op g₀ [b, b'] g₀ = 0)
    (hone : ∀ b : PureElement 2 1 S, b.left = middleState → b.right = middleState →
      P.op g₀ [b] g₀ = exchanged b)
    (X : DAOperations 2 1 S 0 0 ∅) (hX : X.IsDABimodule)
    (hstate : ∀ x, X.left x = middleState) (hS' : S.image (Equiv.swap 1 2) = {1} ∨
      S.image (Equiv.swap 1 2) = {2}) :
    HomotopyEquivalent (closeUp hS X).restrictToSquare
      (closeUp hS' (P.box X)).restrictToSquare :=
  ((homotopyEquivalent_restrictToSquare hS X fun x => congrArg Subtype.val (hstate x)).trans
    (homotopyEquivalent_closeUpV_box hS P g₀ hright hleft honly hM hA hlong hnone htwo hone X hX
      hstate)).trans
    (homotopyEquivalent_restrictToSquare hS' (P.box X) fun p => congrArg Subtype.val
      ((congrArg P.left (honly _ (p.2.trans (hstate _)))).trans hleft)).symm

/-- **The closing move keeps the homotopy type.** -/
theorem homotopyEquivalent_closing (w : List Piece) (p : Bool) (hw : IsMarkedWord w)
    (hfree : IsCircleFree id w) :
    HomotopyEquivalent
      (w.foldl PartialProduct.addPiece PartialProduct.start).close.1.restrictToSquare
      ((w ++ [Piece.crossing p 1]).foldl PartialProduct.addPiece
        PartialProduct.start).close.1.restrictToSquare := by
  obtain ⟨a, ha⟩ := hw
  have hA := (wordAssembled_start id).foldl ha hfree
  have havoid := avoidsOuter_foldl w
  rw [List.foldl_concat]
  generalize w.foldl PartialProduct.addPiece PartialProduct.start = A at hA havoid
  obtain ⟨n, j, S, X, corners, dfd⟩ := A
  obtain ⟨-, hn, hS, hj, hX, -⟩ := hA
  dsimp only at hn hS hj hX
  simp only [List.length_cons, List.length_nil] at hn hj
  obtain rfl : n = 2 := hn
  obtain rfl : j = 1 := by omega
  have hS' : S = {1} ∨ S = {2} := by
    rw [hS]
    cases a <;> decide
  have hstate : ∀ x, X.left x = middleState := fun x => eq_middleState _ (havoid x)
  have hS'' : S.image (Equiv.swap 1 2) = {1} ∨ S.image (Equiv.swap 1 2) = {2} := by
    rcases hS' with rfl | rfl <;> simp
  cases p
  · change HomotopyEquivalent _
      (PartialProduct.addPiece _ (Elementary.crossNeg, 1, false)).close.1.restrictToSquare
    have hid : Elementary.crossNeg ≠ Elementary.id := by simp
    simp only [PartialProduct.addPiece, PartialProduct.addRow,
      MarkedSlicedDiagram.pieceKind_row hid]
    have hi := MarkedSlicedDiagram.pieceIndex_row hid (le_refl 1) false
    generalize pieceIndex (Piece.row (Elementary.crossNeg, 1, false)) = i at hi ⊢
    subst hi
    simp only [PartialProduct.addNegative, PartialProduct.addCrossing]
    erw [PartialProduct.close_eq hS', PartialProduct.close_eq hS'']
    refine homotopyEquivalent_restrict_box hS' (negativeCrossing 2 1 S 1) northMiddle rfl rfl
      (fun g h => eq_northMiddle g h) ?_ ?_ (fun g as g' h => ?_) ?_ (fun b b' => ?_)
      (fun b hl hr => ?_) X hX hstate hS''
    · rcases hS' with rfl | rfl <;> simp [negativeCrossing, Corner.maslov,
        Corner.betweenOutgoing, northMiddle, CrossingState.corner]
    · rcases hS' with rfl | rfl <;> simp [negativeCrossing, Corner.alexander, Corner.grading,
        northMiddle, CrossingState.corner]
    · exact (congrArg opposite (positiveCrossing_op_long (m := 2) (k := 1) (S := S) g' g _
        (by simpa using h))).trans (map_zero _)
    · simp [negativeCrossing, positiveCrossing, northMiddle, CrossingState.corner]
    · simp [negativeCrossing, positiveCrossing, crossingTwo, northMiddle, CrossingState.corner]
    · show opposite ((positiveCrossing 2 1 S 1).op northMiddle
        ([b].reverse.map PureElement.opposite) northMiddle) = exchanged b
      simp only [List.reverse_singleton, List.map_singleton]
      rw [positiveCrossing_north b.opposite hr hl, opposite_exchanged]
      rfl
  · change HomotopyEquivalent _
      (PartialProduct.addPiece _ (Elementary.crossPos, 1, false)).close.1.restrictToSquare
    have hid : Elementary.crossPos ≠ Elementary.id := by simp
    simp only [PartialProduct.addPiece, PartialProduct.addRow,
      MarkedSlicedDiagram.pieceKind_row hid]
    have hi := MarkedSlicedDiagram.pieceIndex_row hid (le_refl 1) false
    generalize pieceIndex (Piece.row (Elementary.crossPos, 1, false)) = i at hi ⊢
    subst hi
    simp only [PartialProduct.addPositive, PartialProduct.addCrossing]
    erw [PartialProduct.close_eq hS', PartialProduct.close_eq hS'']
    refine homotopyEquivalent_restrict_box hS' (positiveCrossing 2 1 S 1) northMiddle rfl rfl
      (fun g h => eq_northMiddle g h) ?_ ?_ (fun g as g' h => positiveCrossing_op_long g g' as h)
      ?_ (fun b b' => ?_) positiveCrossing_north X hX hstate hS''
    · rcases hS' with rfl | rfl <;> simp [positiveCrossing, Corner.maslov,
        Corner.betweenOutgoing, northMiddle, CrossingState.corner]
    · rcases hS' with rfl | rfl <;> simp [positiveCrossing, Corner.alexander, Corner.grading,
        northMiddle, CrossingState.corner]
    · simp [positiveCrossing, northMiddle, CrossingState.corner]
    · simp [positiveCrossing, crossingTwo, northMiddle, CrossingState.corner]

/-- Equivalent products of rows on the last line, over its middle interval, close up to homotopy
equivalent complexes. -/
theorem PartialProduct.EquivalentAlong.homotopyEquivalent {f : ℕ → ℕ} {A B : PartialProduct}
    (h : PartialProduct.EquivalentAlong f A B) (hm : A.points = 2) (hk : A.occupied = 1)
    (hS : A.upward = {1} ∨ A.upward = {2}) (hA : ∀ g, (A.module.left g).1 = {1})
    (hB : ∀ g, (B.module.left g).1 = {1}) :
    HomotopyEquivalent A.close.1.restrictToSquare B.close.1.restrictToSquare := by
  cases h with
  | mk X Y cX cY dX dY h =>
    dsimp only at hm hk hS hA hB
    subst hm hk
    rw [PartialProduct.close_eq hS, PartialProduct.close_eq hS]
    exact ((homotopyEquivalent_restrictToSquare hS X hA).trans
      (homotopyEquivalent_closeUpV hS h)).trans (homotopyEquivalent_restrictToSquare hS Y hB).symm

/-- The closed up products of marked words joined by moves are homotopy equivalent, once each local
move gives equivalent products. -/
theorem homotopyEquivalent_foldl_of_markedEquiv
    (hmove : ∀ x y, PieceMove x y → IsInvariantMove x y)
    {v w : List Piece} (h : MarkedEquiv v w) (hv : IsMarkedWord v) (hfree : IsCircleFree id v) :
    HomotopyEquivalent
      (v.foldl PartialProduct.addPiece PartialProduct.start).close.1.restrictToSquare
      (w.foldl PartialProduct.addPiece PartialProduct.start).close.1.restrictToSquare := by
  suffices ((IsMarkedWord v ∧ IsCircleFree id v) ↔ IsMarkedWord w ∧ IsCircleFree id w) ∧
      (IsMarkedWord v ∧ IsCircleFree id v →
        HomotopyEquivalent
          (v.foldl PartialProduct.addPiece PartialProduct.start).close.1.restrictToSquare
          (w.foldl PartialProduct.addPiece PartialProduct.start).close.1.restrictToSquare) from
    this.2 ⟨hv, hfree⟩
  clear hv hfree
  induction h with
  | refl u => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm u u' _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
  | trans u u' u'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
  | rel u u' h =>
    obtain ⟨hu, hu', hmw⟩ := h
    have hiff := hmw.isCircleFree_iff hu hu' id
    refine ⟨and_congr (iff_of_true hu hu') hiff, fun hgood => ?_⟩
    cases hmw with
    | closing p u => exact homotopyEquivalent_closing u p hgood.1 hgood.2
    | @inside x y hxy before after =>
      obtain ⟨hc, hc'⟩ := (⟨hgood.2, hiff.1 hgood.2⟩ :
        IsCircleFree id (before ++ x ++ after) ∧ IsCircleFree id (before ++ y ++ after))
      simp only [isCircleFree_append, pairingBelow_append] at hc hc'
      obtain ⟨a, ha⟩ := hu
      obtain ⟨a', ha'⟩ := hu'
      simp only [lineAfter_append, Option.bind_assoc, Option.bind_eq_some_iff] at ha ha'
      obtain ⟨l, hl, n, hn, ha⟩ := ha
      obtain ⟨l', hl', n', hn', ha'⟩ := ha'
      obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
      obtain rfl : n = n' := hxy.line_eq hn hn'
      have hA := (wordAssembled_start id).foldl hl hc.1.1
      have hE := (hmove x y hxy _ _ _ _ hA hn hn' hc.1.2 hc'.1.2).foldl
        (hA.foldl hn hc.1.2) ha hc.2
      have hW := (hA.foldl hn hc.1.2).foldl ha hc.2
      have hW' := (hA.foldl hn' hc'.1.2).foldl ha' hc'.2
      have hx := avoidsOuter_foldl (before ++ x ++ after)
      have hy := avoidsOuter_foldl (before ++ y ++ after)
      simp only [List.foldl_append] at hx hy ⊢
      have hk := hW.occupied
      have hk' := hW'.occupied
      simp only [List.length_cons, List.length_nil] at hk hk'
      refine hE.homotopyEquivalent hW.points (by omega) ?_ (states_middle hx hW.points (by omega))
        (states_middle hy hW'.points (by omega))
      rw [hW.upward]
      cases a <;> decide

/-- **Diagrams whose words are joined by moves have homotopy equivalent complexes over `F[U]`**,
once each local move gives equivalent products. -/
theorem MarkedSlicedDiagram.homotopyEquivalent_complex_of_markedEquiv
    (hmove : ∀ x y, PieceMove x y → IsInvariantMove x y)
    {D D' : MarkedSlicedDiagram} (h : MarkedEquiv D.pieces D'.pieces) :
    HomotopyEquivalent D.complex D'.complex := by
  rw [complex, complex, vComplex, vComplex, partialProduct_eq_foldl_pieces,
    partialProduct_eq_foldl_pieces]
  exact homotopyEquivalent_foldl_of_markedEquiv hmove h D.isMarkedWord_pieces
    D.isCircleFree_pieces

end BorderedKnot

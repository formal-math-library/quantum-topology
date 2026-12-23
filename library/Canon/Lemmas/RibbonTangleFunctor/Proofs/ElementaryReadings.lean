import Canon.Lemmas.RibbonTangleFunctor.CrossingTangles
import Canon.Lemmas.RibbonTangleFunctor.CupCapTangles
import Canon.Lemmas.RibbonTangleFunctor.Proofs.OppositeArcs
import Canon.Lemmas.RibbonTangleFunctor.RowChart
import Canon.Lemmas.RibbonTangleFunctor.TwistTangles
import Canon.Models.TangleStacking.VerticalTangle

/-!
# Elementary ribbon tangles are read as elementary expressions

Vertical bands are read as rebracketings, and crossings, full twists, cups and caps of ribbons as
crossings, full twists, nested cups and nested caps of letters.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isReadAs_verticalOn`: vertical bands.
* `ComparisonTheorems.RibbonTangleFunctor.IsCrossing.isReadAs`: crossings.
* `ComparisonTheorems.RibbonTangleFunctor.IsFullTwist.isReadAs`: full twists.
* `ComparisonTheorems.RibbonTangleFunctor.IsCup.isReadAs`,
  `ComparisonTheorems.RibbonTangleFunctor.IsCap.isReadAs`: cups and caps.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB RibbonTangle
open scoped unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {K : RibbonTangle V} {x y : V × Bool} {X Y : FreeMonoidalCategory (V × Bool)}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The ends of the edges of a tangle at the two levels have a chart, for every choice of rows. -/
theorem exists_isChart_of_eq (hs : K.source = word X) (ht : K.target = word Y) :
    ∃ u, IsChart K.source K.target (boundary X) (boundary Y) u := by
  obtain ⟨u, hu, -⟩ := exists_isChart X Y
  exact ⟨u, hs ▸ ht ▸ hu⟩

/-- **Vertical bands are read as rebracketings.** -/
theorem isReadAs_verticalOn (s : X ⟶ Y) :
    IsReadAs (TangleStacking.verticalOn (word X)) (.struct s) := by
  have h : word X = word Y := by rw [word_eq_map_ends, word_eq_map_ends, ends_eq_of_hom s]
  obtain ⟨u, hu⟩ := exists_isChart_of_eq (K := TangleStacking.verticalOn (word X)) rfl h
  refine isReadAs_struct s hu rfl (Equiv.refl _) rfl (d := fun i => ((word X).get i).2)
    fun i p => ?_
  exact Prod.ext (congrArg (_ + ·) (mul_div_assoc _ _ _)) rfl

/-- **Crossings are read as crossings.** -/
theorem IsCrossing.isReadAs {ε : Bool} (h : IsCrossing K ε x y) :
    IsReadAs K (crossingExpr ε (x.1, !x.2) (y.1, !y.2)) := by
  obtain ⟨hs, ht, hK, e, he⟩ := h
  obtain ⟨u, hu⟩ := exists_isChart_of_eq (K := K)
    (X := (FreeMonoidalCategory.of (x.1, !x.2)).tensor (FreeMonoidalCategory.of (y.1, !y.2)))
    (Y := (FreeMonoidalCategory.of (y.1, !y.2)).tensor (FreeMonoidalCategory.of (x.1, !x.2)))
    (by simp [hs, word]) (by simp [ht, word])
  exact isReadAs_crossing ε hs ht hK e.symm (fun i p => by rw [he, e.apply_symm_apply]) hu

/-- **Full twists are read as full twists.** -/
theorem IsFullTwist.isReadAs (h : IsFullTwist K x) : IsReadAs K (.twist (row [x])) := by
  obtain ⟨hs, ht, hK, e, he⟩ := h
  obtain ⟨u, hu⟩ := exists_isChart_of_eq (K := K) (hs.trans (word_row [x]).symm)
    (ht.trans (word_row [x]).symm)
  have strip : ∀ (i : Fin 1) (p : I × I), K.toFun (.inl (e.symm i, p)) =
      (Real.cos (2 * Real.pi * Real.smoothTransition (3 * stdCrossHeight x.2 p.1 - 1)) *
        (outward x.2 * stdOffset p.2),
      Real.sin (2 * Real.pi * Real.smoothTransition (3 * stdCrossHeight x.2 p.1 - 1)) *
        (outward x.2 * stdOffset p.2), stdCrossHeight x.2 p.1) := fun i p => by
    refine (he _ p).trans ?_
    change stdTwistPoint (along x.2 p) = _
    obtain ⟨t, s⟩ := p
    generalize x.2 = d
    cases d <;> refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp only [stdTwistPoint, along, stdCrossHeight, outward, stdOffset,
        unitInterval.coe_symm_eq, Bool.false_eq_true, ↓reduceIte, cond_true, cond_false,
        Bool.not_true, Bool.not_false] <;> ring_nf
  have step : ∀ z : ℝ, Real.smoothTransition (3 * z - 1) = stdStep (3 / 2 * z - 1 / 4) := by
    intro z
    change _ = Real.smoothTransition _
    congr 1
    ring
  refine isReadAs_twist hs ht hK e.symm (fun i p => (strip i p).trans ?_) hu
  simp only [step]
  rfl

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The boundaries of a nested cup are those of an arc on the top face. -/
theorem isTurnBoundary_cup (a : V × Bool) : IsTurnBoundary (boundary FreeMonoidalCategory.unit)
    (boundary ((FreeMonoidalCategory.of a).tensor (dualRow (FreeMonoidalCategory.of a)))) true
      (!a.2) a.1 := by
  refine ⟨rfl, Set.ext fun z => ?_⟩
  obtain ⟨a, d⟩ := a
  refine (Boundary.mem_tensor_pts_iff ..).trans ?_
  cases d <;> norm_num [boundary, point, dualRow]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The boundaries of a nested cap are those of an arc on the bottom face. -/
theorem isTurnBoundary_cap (a : V × Bool) : IsTurnBoundary
    (boundary ((dualRow (FreeMonoidalCategory.of a)).tensor (FreeMonoidalCategory.of a)))
      (boundary FreeMonoidalCategory.unit) false (!a.2) a.1 := by
  refine ⟨rfl, Set.ext fun z => ?_⟩
  obtain ⟨a, d⟩ := a
  refine (Boundary.mem_tensor_pts_iff ..).trans ?_
  cases d <;> norm_num [boundary, point, dualRow]

/-- **Cups are read as nested cups.** -/
theorem IsCup.isReadAs (h : IsCup K x) : IsReadAs K (nestedCup (row [x])) := by
  obtain ⟨hs, ht, hK, e, he⟩ := h
  obtain ⟨D, D', hD, hD', hdef⟩ := exists_picture_of_turn (top := true) (d := !x.2) (a := x.1) hs
    (ht.trans (by simp)) hK e.symm (fun i p => (he _ p).trans (by
      exact (_root_.RibbonTangle.turn_neg_one (along (!x.2) p).1 (along (!x.2) p).2).symm))
      (isTurnBoundary_cup (x.1, !x.2))
      (isCentred_boundary _) (isCentred_boundary _)
  obtain ⟨D'', hD''⟩ := isDrawn (nestedCup (row [x]))
  exact ⟨D, D'', hD, hD'', hdef.trans (isDeformableTo_nestedCup (x.1, !x.2)
    (hD'.trans (arcsFigure_middle true (x.1, !x.2)).symm) hD'')⟩

/-- **Caps are read as nested caps.** -/
theorem IsCap.isReadAs (h : IsCap K x) : IsReadAs K (nestedCap (row [x])) := by
  obtain ⟨hs, ht, hK, e, he⟩ := h
  obtain ⟨D, D', hD, hD', hdef⟩ := exists_picture_of_turn (top := false) (d := !x.2) (a := x.1) ht
    (hs.trans (by simp)) hK e.symm (fun i p => (he _ p).trans (by
      exact (_root_.RibbonTangle.turn_one (along (!x.2) p).1 (along (!x.2) p).2).symm.trans
        (by simp [outward]))) (isTurnBoundary_cap (x.1, !x.2))
      (isCentred_boundary _) (isCentred_boundary _)
  obtain ⟨D'', hD''⟩ := isDrawn (nestedCap (row [x]))
  exact ⟨D, D'', hD, hD'', hdef.trans (isDeformableTo_nestedCap (x.1, !x.2)
    (hD'.trans (arcsFigure_middle false (x.1, !x.2)).symm) hD'')⟩

end ComparisonTheorems.RibbonTangleFunctor

end

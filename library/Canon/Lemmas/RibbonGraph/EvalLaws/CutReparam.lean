/-
The diagram of a cut with the ribbon of the cut run at the rates of its pieces.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutTransport
import Canon.Lemmas.RibbonGraph.EvalLaws.Rescale

/-!
# The ribbon of a cut run at the rates of its pieces

Let `x` be a cut of a ribbon diagram `D`, and `x.diagram` the diagram with a coupon, the mark,
inserted at the cut. In `x.diagram` the two pieces of the ribbon of the cut are ribbons in
their own parameters, so that a leg of `D` on the ribbon of the cut is reached, in `x.diagram`,
at another rate than in `D`. The diagram `x.reparam.diagram` is `D` with the ribbon of the cut
parametrised anew so that near its two ends it is run at the rates of the pieces: it has the
figure of `D`, and near the coupons of `D` the legs of `x.diagram` and their continuations
along a system of tails are literally those of `x.reparam.diagram` along the restricted tails
`x.tails τ`, with the same splicing width.

## Main definitions

* `RibbonGraphB.Diagram.Cut.rateAt`: the rate at a base of a ribbon of `D`.
* `RibbonGraphB.Diagram.Cut.reparam`: the new parametrisations of the ribbons of `D`.
* `RibbonGraphB.Diagram.Cut.tails`: the tails of the old coupons of a system of tails of
  `x.diagram`, as a system of tails of `x.reparam.diagram`.

## Main results

* `RibbonGraphB.Diagram.Cut.figure_reparam`: `x.reparam.diagram` has the figure of `D`.
* `RibbonGraphB.Diagram.Cut.legPath_legOld_eq_reparam`: the ribbons of the old legs agree up
  to the time `1 / 3` before and after their ends.
* `RibbonGraphB.Diagram.Cut.cont_legOld_eq`, `lead_legOld_eq`, `splice_legOld_eq`: the
  continuations and the spliced curves of the old legs are the same.
* `RibbonGraphB.Diagram.Cut.cutStrand_ribbon_inl_tails`: the cut ribbons other than the ribbon
  of the cut are the same, run forwards or backwards.
* `RibbonGraphB.Diagram.Cut.feet_eq_tails`, `isFanClear_tails`, `isFootOrder_tails`: the feet,
  clearness and the order of the feet for the restricted tails.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-! ### The rates -/

/-- The rate at a base of a ribbon of the diagram: the length, in the parameter of the ribbon,
of the piece that ends at the base, and `1` for an annulus. -/
def rateAt (b : Fin D.graph.ribbons × Bool) : ℝ :=
  if D.graph.annular b.1 = true then 1 else x.speed (x.legMap b).1

/-- The rate at a base of an annulus is `1`. -/
theorem rateAt_of_annular {b : Fin D.graph.ribbons × Bool} (h : D.graph.annular b.1 = true) :
    x.rateAt b = 1 :=
  if_pos h

/-- The rate at a base of a ribbon that is not an annulus is the length of its piece. -/
theorem rateAt_of_not_annular {b : Fin D.graph.ribbons × Bool}
    (h : D.graph.annular b.1 = false) : x.rateAt b = x.speed (x.legMap b).1 :=
  if_neg (by simp [h])

/-- The rates are positive. -/
theorem rateAt_pos (b : Fin D.graph.ribbons × Bool) : 0 < x.rateAt b := by
  unfold rateAt
  split_ifs
  · exact one_pos
  · exact x.speed_pos _

/-- The rate at a base of a ribbon other than the ribbon of the cut is `1`. -/
theorem rateAt_of_ne {b : Fin D.graph.ribbons × Bool} (h : b.1 ≠ x.r) : x.rateAt b = 1 := by
  unfold rateAt
  split_ifs
  · rfl
  · rw [x.legMap_of_ne h, speed_inl, if_neg h]

/-- The rates are at most `1`. -/
theorem rateAt_le_one (b : Fin D.graph.ribbons × Bool) : x.rateAt b ≤ 1 := by
  by_cases hr : b.1 = x.r
  · cases ha : D.graph.annular b.1
    · rw [x.rateAt_of_not_annular ha]
      obtain ⟨r, e⟩ := b
      simp only at hr ha
      subst hr
      cases e
      · rw [legMap_false, speed_inl, if_pos rfl, x.base_of_not_annular ha, sub_zero]
        exact (x.lo_lt_hi.trans x.hi_lt_one).le
      · rw [legMap_true, speed_inr, x.apex_of_not_annular ha]
        linarith [x.lo_pos, x.lo_lt_hi]
    · exact (x.rateAt_of_annular ha).le
  · exact (x.rateAt_of_ne hr).le

/-- The rate at the base attached at a leg is the stretching factor of the leg. -/
theorem rateAt_legEnd (ℓ : D.graph.Leg) : x.rateAt (D.graph.legEnd ℓ) = x.rate ℓ :=
  x.rateAt_of_not_annular (D.graph.annular_legEnd ℓ)

/-! ### The diagram -/

/-- **The ribbon of the cut run at the rates of its pieces**: new parametrisations of the
ribbons of the diagram, which near the two ends of the ribbon of the cut run at the rates at
which the pieces before and after the arc are run in the diagram with the mark. The other
ribbons are not changed. -/
def reparam : D.Reparam :=
  D.rescale x.rateAt x.rateAt_pos x.rateAt_le_one fun _ hr _ => x.rateAt_of_annular hr

/-- The diagram with the ribbon of the cut run at the rates of its pieces has the figure of the
diagram. -/
theorem figure_reparam : x.reparam.diagram.figure = D.figure :=
  x.reparam.figure_diagram

/-- The ribbon of a leg in the time after it has reached the coupon, up to `1 / 3` before or
after: the ribbon of the leg in the diagram, in the stretched time. -/
theorem legPath_reparam (ℓ : D.graph.Leg) {t : ℝ} (ht : |t| ≤ 1 / 3) :
    x.reparam.diagram.legPath ℓ t = D.legPath ℓ (x.rate ℓ * t) := by
  rw [← x.rateAt_legEnd]
  exact D.legPath_rescale _ _ _ _ ℓ ht

/-- **The ribbons of the old legs agree near their ends**: up to the time `1 / 3` before and
after it has reached the coupon, the ribbon of an old leg of the diagram with the mark is the
ribbon of the leg in the diagram with the ribbon of the cut run at the rates of its pieces. -/
theorem legPath_legOld_eq_reparam (ℓ : D.graph.Leg) {t : ℝ} (ht : |t| ≤ 1 / 3) :
    x.diagram.legPath (x.legOld ℓ) t = x.reparam.diagram.legPath ℓ t := by
  rw [x.legPath_legOld, x.legPath_reparam ℓ ht]

/-! ### The tails -/

/-- The tails of the old coupons of the diagram with the mark, as a system of tails of the
diagram with the ribbon of the cut run at the rates of its pieces. -/
def tails (τ : x.diagram.TailSystem) : x.reparam.diagram.TailSystem :=
  D.rescaleTails x.rateAt x.rateAt_pos x.rateAt_le_one (fun _ hr _ => x.rateAt_of_annular hr)
    (x.restrict τ)

variable (τ : x.diagram.TailSystem)

/-- **The continuation of an old leg** is its continuation in the diagram with the ribbon of
the cut run at the rates of its pieces. -/
theorem cont_legOld_eq (ℓ : D.graph.Leg) : τ.cont (x.legOld ℓ) = (x.tails τ).cont ℓ := by
  funext t
  rw [cont_legOld, ← x.rateAt_legEnd]
  exact (D.cont_rescaleTails _ _ _ _ (x.restrict τ) ℓ t).symm

/-- The time that the continuation of an old leg takes to reach the bottom face. -/
theorem lead_legOld_eq (ℓ : D.graph.Leg) : τ.lead (x.legOld ℓ) = (x.tails τ).lead ℓ := by
  rw [lead_legOld, ← x.rateAt_legEnd]
  exact (D.lead_rescaleTails _ _ _ _ (x.restrict τ) ℓ).symm

/-- **The spliced curve of an old leg**, for a splicing width below `1 / 6` and from the time
`-1 / 3` on, is its spliced curve in the diagram with the ribbon of the cut run at the rates
of its pieces, with the same splicing width. -/
theorem splice_legOld_eq (ℓ : D.graph.Leg) {δ t : ℝ} (hδ : 0 < δ) (h2 : 2 * δ < 1 / 3)
    (ht : -(1 / 3) < t) : τ.splice δ (x.legOld ℓ) t = (x.tails τ).splice δ ℓ t := by
  rw [splice_legOld, ← x.rateAt_legEnd]
  exact (D.splice_rescaleTails _ _ _ _ (x.restrict τ) ℓ hδ h2 ht).symm

/-- The framing of the spliced curve of an old leg. -/
theorem spliceFrame_legOld_eq (ℓ : D.graph.Leg) {δ t : ℝ} (hδ : 0 < δ) (h2 : 2 * δ < 1 / 3)
    (ht : -(1 / 3) < t) :
    τ.spliceFrame δ (x.legOld ℓ) t = (x.tails τ).spliceFrame δ ℓ t := by
  rw [spliceFrame_legOld, ← x.rateAt_legEnd]
  exact (D.spliceFrame_rescaleTails _ _ _ _ (x.restrict τ) ℓ hδ h2 ht).symm

/-- The foot of an old leg. -/
theorem foot_legOld_eq (ℓ : D.graph.Leg) : τ.foot (x.legOld ℓ) = (x.tails τ).foot ℓ :=
  (x.foot_legOld τ ℓ).trans (D.foot_rescaleTails _ _ _ _ (x.restrict τ) ℓ).symm

/-- **The feet of the tails of the diagram with the mark** are the feet of the restricted
tails and the two feet of the mark. -/
theorem feet_eq_tails : τ.feet = (x.tails τ).feet ∪ {τ.foot x.legBot, τ.foot x.legTop} :=
  (x.feet_eq τ).trans
    (congrArg (· ∪ ({τ.foot x.legBot, τ.foot x.legTop} : Set _))
      (D.feet_rescaleTails _ _ _ _ (x.restrict τ)).symm)

/-- **The cut ribbons other than the ribbon of the cut** are the cut ribbons of the diagram
with the ribbon of the cut run at the rates of its pieces, along the restricted tails, with the
same splicing width, run forwards or backwards. -/
theorem cutStrand_ribbon_inl_tails {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (δ s : ℝ) :
    τ.cutStrand δ (x.ribbon (Sum.inl r')) s =
      (x.tails τ).cutStrand δ r' (flipParam (x.flipped (Sum.inl r')) s) := by
  rw [cutStrand_ribbon_inl _ _ h]
  exact (congrFun (D.cutStrand_rescaleTails_of_eq_one _ _ _ _ (x.restrict τ)
    (fun e => x.rateAt_of_ne (b := (r', e)) h) δ) _).symm

/-! ### Cuttings -/

/-- The restricted tails hang from the columns of the diagram, if the tails of the diagram with
the mark hang from its columns. -/
theorem column_tails (h : ∀ c', (τ c').column = x.diagram.tailColumn c')
    (c : Fin D.graph.coupons) : (x.tails τ c).column = x.reparam.diagram.tailColumn c :=
  (x.column_restrict τ h c).trans (D.tailColumn_rescale _ _ _ _ c).symm

/-- A restricted tail descends exactly if it does so as a tail of the diagram with the mark. -/
theorem isMonotone_tails (c : Fin D.graph.coupons) :
    (x.tails τ c).IsMonotone ↔ (τ (x.old c)).IsMonotone :=
  Iff.rfl

variable {τ}

/-- **The restricted tails of a clear system are clear**, if their bands do not meet the arc of
the cut. -/
theorem isClear_tails (h : τ.IsClear)
    (harc : ∀ c, ∀ s ∈ Ioo x.lo x.hi,
      D.strand x.r s ∉ (τ (x.old c)).chart '' (τ (x.old c)).band) :
    (x.tails τ).IsClear :=
  D.isClear_rescaleTails _ _ _ _ (x.isClear_restrict h harc)

/-- **The restricted tails of a system that is clear for all narrower bands** are clear for all
narrower bands, if their bands do not meet the arc of the cut. -/
theorem isFanClear_tails (h : τ.IsFanClear)
    (harc : ∀ c, ∀ s ∈ Ioo x.lo x.hi,
      D.strand x.r s ∉ (τ (x.old c)).chart '' (τ (x.old c)).band) :
    (x.tails τ).IsFanClear :=
  D.isFanClear_rescaleTails _ _ _ _ (x.isFanClear_restrict h harc)

/-- The feet of the restricted tails lie to the right of the points of the bottom, if the feet
of the diagram with the mark do. -/
theorem isRightFooted_tails (h : τ.IsRightFooted) : (x.tails τ).IsRightFooted :=
  fun a ha c => h a ha (x.old c)

/-- **The order of the feet of the restricted tails**: the coupons of the diagram in a list
that holds the coupons of the diagram with the mark in the order of their feet are in the
order of their feet. -/
theorem isFootOrder_tails {σ : List (Fin x.diagram.graph.coupons)} (h : τ.IsFootOrder σ) :
    (x.tails τ).IsFootOrder (x.oldList σ) :=
  x.isFootOrder_oldList h

end Cut

end Diagram

end RibbonGraphB

end

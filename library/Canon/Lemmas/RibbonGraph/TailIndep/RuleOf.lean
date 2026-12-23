/-
Systems of tails with the same bands, and systems with one ruled tail replaced.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSeparated
import Canon.Lemmas.RibbonGraph.TailIndep.SameVal
import Canon.Lemmas.RibbonGraph.TailIndep.ValCongr

/-!
# Systems of tails with one ruled tail replaced

The cut of a ribbon diagram along a system of tails uses the charts, the columns, the widths
and the lengths of the bands only. Two systems that agree in these data have the same bands
(`RibbonGraphB.Diagram.TailSystem.SameBands`): they are separated together, they are cut from
the same bottom, and each can stand for the other in an isotopy of cuts.

Let the tail of the coupon `c` of a system `τ` be ruled with the core `K` and the rows `w`. A
system `σ` *is `τ` with the core and rows of `c` replaced by `K'` and `w'`*
(`RibbonGraphB.Diagram.TailSystem.IsRuleOf`) if it has the bands of `τ` at the other coupons
and, at `c`, the column, width and length of the band of `τ` and the chart of the replaced
tail. Replacing the core and rows of such a system once more gives a system of the same kind,
so a chain of replacements can be followed from the first system; if the new core and rows are
the old ones near the foot, the system is cut from the bottom of `τ`.

* `RibbonGraphB.Diagram.TailSystem.SameBands`, with `SameBands.isSeparated`,
  `SameBands.bottom_eq`, `SameBands.cutsIsotopic`.
* `RibbonGraphB.Diagram.TailSystem.IsRuleOf`, with `isRuleOf_update_rule`, `IsRuleOf.trans`,
  `IsRuleOf.of_isRuleOf`, `IsRuleOf.sameBands`, `IsRuleOf.isRuled`, `IsRuleOf.bottom_eq`,
  `IsRuleOf.staticSet_eq`.
* `RibbonGraphB.Diagram.TailSystem.CutsSameVal.trans_of_isSeparated`: chains of cuts of the
  same value through separated systems cut from one bottom.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

namespace Diagram

namespace TailSystem

section Bands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- Two systems of tails have the same bands: at every coupon the charts, the columns, the
widths and the lengths of the bands agree. The sizes of the ends where the charts are prescribed
may differ. -/
def SameBands (τ τ' : D.TailSystem) : Prop :=
  ∀ c, (τ c).chart = (τ' c).chart ∧ (τ c).column = (τ' c).column ∧
    (τ c).halfWidth = (τ' c).halfWidth ∧ (τ c).depth = (τ' c).depth

namespace SameBands

variable {τ τ' τ'' : D.TailSystem}

/-- Every system of tails has the same bands as itself. -/
theorem refl (τ : D.TailSystem) : SameBands τ τ := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Having the same bands is symmetric. -/
theorem symm (h : SameBands τ τ') : SameBands τ' τ := fun c =>
  ⟨(h c).1.symm, (h c).2.1.symm, (h c).2.2.1.symm, (h c).2.2.2.symm⟩

/-- Having the same bands is transitive. -/
theorem trans (h : SameBands τ τ') (h' : SameBands τ' τ'') : SameBands τ τ'' := fun c =>
  ⟨(h c).1.trans (h' c).1, (h c).2.1.trans (h' c).2.1, (h c).2.2.1.trans (h' c).2.2.1,
    (h c).2.2.2.trans (h' c).2.2.2⟩

/-- Two systems of tails with the same bands have the same core at every coupon. -/
theorem core_eq (h : SameBands τ τ') (c : Fin D.graph.coupons) : τ.core c = τ'.core c :=
  core_eq_of_column_eq c (h c).2.1 (h c).2.2.1 (h c).2.2.2

/-- Systems of tails with the same bands are separated together. -/
theorem isSeparated (h : SameBands τ τ') (hτ : τ.IsSeparated) : τ'.IsSeparated where
  injOn c := by
    rw [← h.core_eq c, ← (h c).1]
    exact hτ.injOn c
  disjoint c c' hne := by
    rw [← h.core_eq c, ← h.core_eq c', ← (h c).1, ← (h c').1]
    exact hτ.disjoint c c' hne
  strand c r s hs q hq e := by
    rw [← h.core_eq c] at hq
    rw [← (h c).1] at e
    exact hτ.strand c r s hs q hq e

/-- Systems of tails with the same bands are cut from the same bottom. -/
theorem bottom_eq (h : SameBands τ τ') (hτ : τ.IsSeparated) (hτ' : τ'.IsSeparated) :
    τ.bottom hτ = τ'.bottom hτ' :=
  Boundary.eq_of_pts_eq (by rw [bottom_pts, bottom_pts, feet_eq_of_chart_eq h])

/-- Systems of tails with the same bands can stand for each other in an isotopy of cuts. -/
theorem cutsIsotopic {τ₁ τ₂ : D.TailSystem} {A₁ A₂ : Boundary C} (h : SameBands τ τ₁)
    (h' : SameBands τ' τ₂) (H : CutsIsotopic τ τ' A₁ A₂) : CutsIsotopic τ₁ τ₂ A₁ A₂ :=
  H.congr (fun δ => cutStrand_congr h δ) (fun δ => cutStrand_congr h' δ) rfl rfl

end SameBands

/-! ### A system with one ruled tail replaced -/

/-- The system `σ` is the system `τ` with the core `K` and the rows `w` of the tail of the
coupon `c` replaced by `K'` and `w'`: at the other coupons it has the bands of `τ`, and at `c`
it has the column, the width, the length and the foot of the band of `τ` and the chart of the
replaced tail. -/
def IsRuleOf (τ : D.TailSystem) (c : Fin D.graph.coupons) (K w K' w' : ℝ → ℝ × ℝ)
    (σ : D.TailSystem) : Prop :=
  (∀ c', c' ≠ c → (σ c').chart = (τ c').chart ∧ (σ c').column = (τ c').column ∧
    (σ c').halfWidth = (τ c').halfWidth ∧ (σ c').depth = (τ c').depth) ∧
  (σ c).chart = (τ c).ruleChart K w K' w' ∧ (σ c).column = (τ c).column ∧
    (σ c).halfWidth = (τ c).halfWidth ∧ (σ c).depth = (τ c).depth

variable {τ σ σ' : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w K' w' K'' w'' : ℝ → ℝ × ℝ}

/-- A system of tails is itself with the core and rows of a tail replaced by themselves. -/
theorem isRuleOf_self (τ : D.TailSystem) (c : Fin D.graph.coupons) (K w : ℝ → ℝ × ℝ) :
    IsRuleOf τ c K w K w τ :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, Tail.ruleChart_self.symm, rfl, rfl, rfl⟩

/-- The system with the core and the rows of a ruled tail replaced. -/
theorem isRuleOf_update_rule (h : (τ c).IsRuled t₁ K w) (hK' : ContDiff ℝ ∞ K')
    (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
    (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' z + ξ • w' z ∈ openSquare) :
    IsRuleOf τ c K w K' w'
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) := by
  refine ⟨fun c' hc' => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne hc']
    exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals rw [Function.update_self]; rfl

/-- Two systems with the same replaced core and rows have the same bands. -/
theorem IsRuleOf.sameBands (h : IsRuleOf τ c K w K' w' σ) (h' : IsRuleOf τ c K w K' w' σ') :
    SameBands σ σ' := by
  intro c'
  rcases eq_or_ne c' c with rfl | hne
  · exact ⟨h.2.1.trans h'.2.1.symm, h.2.2.1.trans h'.2.2.1.symm,
      h.2.2.2.1.trans h'.2.2.2.1.symm, h.2.2.2.2.trans h'.2.2.2.2.symm⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.1 c' hne
    obtain ⟨b1, b2, b3, b4⟩ := h'.1 c' hne
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩

/-- The tail of the coupon in a system with a replaced core and rows is ruled by them. -/
theorem IsRuleOf.isRuled (hσ : IsRuleOf τ c K w K' w' σ) (h : (τ c).IsRuled t₁ K w)
    (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') : (σ c).IsRuled t₁ K' w' where
  contDiff_core := hK'
  contDiff_row := hw'
  neg_depth_lt := by rw [hσ.2.2.2.2]; exact h.neg_depth_lt
  lt_zero := h.lt_zero
  chart_eq q hq := by
    rw [hσ.2.1, hσ.2.2.1, hσ.2.2.2.2]
    exact Tail.ruleChart_of_le h hq

/-- **Replacing the core and the rows once more.** If `σ` is the system `τ` with the core and
rows of the tail of `c` replaced by `K'` and `w'`, and `σ'` is `σ` with these replaced by `K''`
and `w''`, then `σ'` is `τ` with its core and rows replaced by `K''` and `w''`. -/
theorem IsRuleOf.trans (hσ : IsRuleOf τ c K w K' w' σ) (hσ' : IsRuleOf σ c K' w' K'' w'' σ') :
    IsRuleOf τ c K w K'' w'' σ' := by
  refine ⟨fun c' hc' => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hσ.1 c' hc'
    obtain ⟨b1, b2, b3, b4⟩ := hσ'.1 c' hc'
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  · rw [hσ'.2.1]
    funext q
    unfold Tail.ruleChart
    rw [hσ.2.1, hσ.2.2.1, hσ.2.2.2.2]
    unfold Tail.ruleChart
    rw [add_assoc, atHeight_add, add_zero]
    congr 2
    module
  · exact hσ'.2.2.1.trans hσ.2.2.1
  · exact hσ'.2.2.2.1.trans hσ.2.2.2.1
  · exact hσ'.2.2.2.2.trans hσ.2.2.2.2

/-- Two systems with the core and rows of the tail of `c` of `τ` replaced: the second is the
first with its core and rows replaced. -/
theorem IsRuleOf.of_isRuleOf (hσ : IsRuleOf τ c K w K' w' σ)
    (hσ' : IsRuleOf τ c K w K'' w'' σ') : IsRuleOf σ c K' w' K'' w'' σ' := by
  refine ⟨fun c' hc' => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hσ.1 c' hc'
    obtain ⟨b1, b2, b3, b4⟩ := hσ'.1 c' hc'
    exact ⟨b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm, b4.trans a4.symm⟩
  · rw [hσ'.2.1]
    funext q
    unfold Tail.ruleChart
    rw [hσ.2.1, hσ.2.2.1, hσ.2.2.2.2]
    unfold Tail.ruleChart
    rw [add_assoc, atHeight_add, add_zero]
    congr 2
    module
  · exact hσ'.2.2.1.trans hσ.2.2.1.symm
  · exact hσ'.2.2.2.1.trans hσ.2.2.2.1.symm
  · exact hσ'.2.2.2.2.trans hσ.2.2.2.2.symm

/-- The system with the core and the rows of the tail of a system with replaced core and rows
replaced once more. -/
theorem IsRuleOf.update_rule (hσ : IsRuleOf τ c K w K' w' σ) (h' : (σ c).IsRuled t₁ K' w')
    (hK'' : ContDiff ℝ ∞ K'') (hw'' : ContDiff ℝ ∞ w'') {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + (σ c).depth) (htop : ∀ z, z₁ ≤ z → K'' z = K' z ∧ w'' z = w' z)
    (hm : 0 < m) (hfoot : ∀ z, z < m → K'' z = K' z ∧ w'' z = w' z)
    (hrow : ∀ z ∈ Icc 0 z₁, w'' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(σ c).halfWidth) (σ c).halfWidth,
      K'' z + ξ • w'' z ∈ openSquare) :
    IsRuleOf τ c K w K'' w''
      (Function.update σ c ((σ c).rule h' K'' w'' hK'' hw'' hz₁ htop hm hfoot hrow hsq)) :=
  hσ.trans (isRuleOf_update_rule h' hK'' hw'' hz₁ htop hm hfoot hrow hsq)

/-! ### The feet and the static set of a system with one ruled tail replaced -/

/-- Two tails of a coupon with bands of the same length whose charts agree at one point below
the band end at the same place of the centre line of the bottom face. -/
theorem shift_eq_of_chart_apply_eq {T T' : D.Tail c} (hd : T.depth = T'.depth)
    (h : T.chart (0, -T.depth - 1) = T'.chart (0, -T.depth - 1)) : T.shift = T'.shift := by
  have h1 := T.chart_foot (0, -T.depth - 1) (by simp only; linarith [T.margin_pos])
  have h2 := T'.chart_foot (0, -T.depth - 1) (by simp only; linarith [T'.margin_pos])
  rw [h, h2] at h1
  simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1.symm

/-- A system with a replaced core and rows that agree with the old ones near the foot has the
tails of the old system ending at the same places. -/
theorem IsRuleOf.shift_eq (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (c' : Fin D.graph.coupons) :
    (σ c').shift = (τ c').shift := by
  rcases eq_or_ne c' c with rfl | hne
  · refine shift_eq_of_chart_apply_eq hσ.2.2.2.2 ?_
    rw [hσ.2.1, hσ.2.2.2.2]
    obtain ⟨e1, e2⟩ := hfoot (((0, -(τ c').depth - 1) : ℝ × ℝ).2 + (τ c').depth)
      (by simp only; linarith)
    exact Tail.ruleChart_of_eq e1 e2
  · obtain ⟨a1, -, -, a4⟩ := hσ.1 c' hne
    exact shift_eq_of_chart_eq a1 a4

/-- A system with the core and rows of one tail replaced has the columns of the old system at all
coupons. -/
theorem IsRuleOf.column_eq (hσ : IsRuleOf τ c K w K' w' σ) (c' : Fin D.graph.coupons) :
    (σ c').column = (τ c').column := by
  rcases eq_or_ne c' c with rfl | hne
  · exact hσ.2.2.1
  · exact (hσ.1 c' hne).2.1

/-- A system with the core and rows of one tail replaced has the half-widths of the old system at
all coupons. -/
theorem IsRuleOf.halfWidth_eq (hσ : IsRuleOf τ c K w K' w' σ) (c' : Fin D.graph.coupons) :
    (σ c').halfWidth = (τ c').halfWidth := by
  rcases eq_or_ne c' c with rfl | hne
  · exact hσ.2.2.2.1
  · exact (hσ.1 c' hne).2.2.1

/-- A system with the core and rows of one tail replaced has the depths of the old system at all
coupons. -/
theorem IsRuleOf.depth_eq (hσ : IsRuleOf τ c K w K' w' σ) (c' : Fin D.graph.coupons) :
    (σ c').depth = (τ c').depth := by
  rcases eq_or_ne c' c with rfl | hne
  · exact hσ.2.2.2.2
  · exact (hσ.1 c' hne).2.2.2

/-- A system with the core and rows of one tail replaced has the cores of the old system at all
coupons. -/
theorem IsRuleOf.core_eq (hσ : IsRuleOf τ c K w K' w' σ) (c' : Fin D.graph.coupons) :
    σ.core c' = τ.core c' :=
  core_eq_of_column_eq c' (hσ.column_eq c') (hσ.halfWidth_eq c') (hσ.depth_eq c')

/-- In a system with the core and rows of one tail replaced, the continuation of every leg runs down
the column that it has in the old system. -/
theorem IsRuleOf.legColumn_eq (hσ : IsRuleOf τ c K w K' w' σ) (ℓ : D.graph.Leg) :
    σ.legColumn ℓ = τ.legColumn ℓ := by
  unfold legColumn Tail.cableColumn
  rw [hσ.column_eq, hσ.halfWidth_eq]
  rfl

/-- A system with a replaced core and rows that agree with the old ones near the foot has the
feet of the old system. -/
theorem IsRuleOf.feet_eq (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) : σ.feet = τ.feet := by
  have key : σ.foot = τ.foot := by
    funext ℓ
    unfold foot
    rw [hσ.legColumn_eq, hσ.shift_eq hm hfoot]
  unfold feet
  rw [key]

/-- A system with a replaced core and rows that agree with the old ones near the foot is cut
from the bottom of the old system. -/
theorem IsRuleOf.bottom_eq (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hs : σ.IsSeparated) (hτ : τ.IsSeparated) :
    σ.bottom hs = τ.bottom hτ :=
  Boundary.eq_of_pts_eq (by rw [bottom_pts, bottom_pts, hσ.feet_eq hm hfoot])

/-- A system with a replaced core and rows that agree with the old ones near the foot has the left
ends of the intervals of the feet of the old system. -/
theorem IsRuleOf.footLeft_eq (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (c' : Fin D.graph.coupons) :
    σ.footLeft c' = τ.footLeft c' := by
  unfold footLeft
  rw [hσ.shift_eq hm hfoot, hσ.column_eq, hσ.halfWidth_eq]

/-- A system with a replaced core and rows that agree with the old ones near the foot has the right
ends of the intervals of the feet of the old system. -/
theorem IsRuleOf.footRight_eq (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (c' : Fin D.graph.coupons) :
    σ.footRight c' = τ.footRight c' := by
  unfold footRight
  rw [hσ.shift_eq hm hfoot, hσ.column_eq, hσ.halfWidth_eq]

/-- A system with a replaced core and rows that agree with the old ones near the foot has its
feet to the right of the points of the bottom when the old system has. -/
theorem IsRuleOf.isRightFooted (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hτ : τ.IsRightFooted) :
    σ.IsRightFooted := fun a ha c' => by
  rw [hσ.footLeft_eq hm hfoot]
  exact hτ a ha c'

/-- A system with a replaced core and rows that agree with the old ones near the foot has its
coupons in the order of the feet of the old system. -/
theorem IsRuleOf.isFootOrder (hσ : IsRuleOf τ c K w K' w' σ) {m : ℝ} (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) {l : List (Fin D.graph.coupons)}
    (hτ : τ.IsFootOrder l) : σ.IsFootOrder l :=
  ⟨hτ.1, hτ.2.imp fun {a b} hab => by
    rw [hσ.footRight_eq hm hfoot, hσ.footLeft_eq hm hfoot]
    exact hab⟩

/-- The tails of a system with a replaced smooth core and rows descend when the tails of the
old system do: the replacement does not change the heights. -/
theorem IsRuleOf.isMonotone (hσ : IsRuleOf τ c K w K' w' σ) (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w')
    (hτ : ∀ d, (τ d).IsMonotone) (d : Fin D.graph.coupons) : (σ d).IsMonotone := by
  intro q hq
  have hq' : q ∈ (τ d).band := by
    unfold Tail.band at hq ⊢
    rwa [hσ.column_eq, hσ.halfWidth_eq, hσ.depth_eq] at hq
  rcases eq_or_ne d c with rfl | hne
  · have key : ∀ F : ℝ × ℝ → ℝ × ℝ × ℝ, DifferentiableAt ℝ F q →
        (fderiv ℝ F q (0, 1)).2.2 = fderiv ℝ (fun q => (F q).2.2) q (0, 1) := by
      intro F hF
      have h1 : HasFDerivAt (fun q => (F q).2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ F q))) q :=
        hF.hasFDerivAt.snd.snd
      rw [h1.fderiv]
      rfl
    have e : (fun q => ((τ d).ruleChart K w K' w' q).2.2) = fun q => ((τ d).chart q).2.2 := by
      funext q
      simp [Tail.ruleChart, atHeight]
    rw [hσ.2.1, key _ ((Tail.contDiff_ruleChart hK hw hK' hw').differentiable (by simp) q), e,
      ← key _ ((τ d).chart_contDiff.differentiable (by simp) q)]
    exact hτ d q hq'
  · rw [(hσ.1 d hne).1]
    exact hτ d q hq'

/-- A system with a replaced core and rows that agree with the old ones from the height `z₁`
has the static set of the old system. -/
theorem IsRuleOf.staticSet_eq (hσ : IsRuleOf τ c K w K' w' σ) {z₁ : ℝ}
    (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) : σ.staticSet c z₁ = τ.staticSet c z₁ := by
  unfold staticSet
  congr 1
  · congr 1
    refine iUnion_congr fun c' => iUnion_congr fun hc => ?_
    rw [hσ.core_eq, (hσ.1 c' hc).1]
  · rw [hσ.core_eq, hσ.depth_eq]
    refine image_congr fun q hq => ?_
    rw [hσ.2.1]
    exact Tail.ruleChart_of_eq (htop _ hq.2).1 (htop _ hq.2).2

end Bands

section Value

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} {hθ : TensorCat.IsRibbon θ}
  {p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)} {σ : List (Fin D.graph.coupons)}
  {τ τ' : D.TailSystem} {A₁ : Boundary V}

/-- Having cuts of the same value is transitive through a separated system of tails that is cut
from the same centred bottom, with the feet read in the same order. -/
theorem CutsSameVal.trans_of_isSeparated {τ'' : D.TailSystem}
    (h : CutsSameVal hθ p σ τ τ' A₁ A₁) (h' : CutsSameVal hθ p σ τ' τ'' A₁ A₁)
    (hs : τ'.IsSeparated) (hb : τ'.bottom hs = A₁) (hA₁ : A₁.IsCentred)
    (hw : A₁.colWord = A.colWord ++ D.footWords σ) : CutsSameVal hθ p σ τ τ'' A₁ A₁ := by
  obtain ⟨δ₁, hδ₁, hc⟩ := hs.exists_forall_cut
  rw [hb] at hc
  exact h.trans h' hA₁ hw ⟨δ₁, hδ₁, hc⟩

end Value

end TailSystem

end Diagram

end RibbonGraphB

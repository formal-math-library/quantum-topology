/-
The value of a cutting depends on its tails only through the charts and the sizes of the bands.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SameVal

/-!
# Cuttings along tails with the same bands

A tail carries, besides the chart, the column, the width and the length of its band, the size
of the two ends where its chart is prescribed. The cut of a diagram does not use that size. So
two cuttings of a ribbon diagram whose tails have the same charts, columns, widths and lengths,
with the coupons in the same order, have the same value
(`RibbonGraphB.Diagram.Cutting.val_eq_of_chart_eq`).
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

namespace Diagram

namespace TailSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {τ τ' : D.TailSystem}

/-- Two tails of a coupon with the same chart and bands of the same length end at the same
place of the centre line of the bottom face. -/
theorem shift_eq_of_chart_eq {c : Fin D.graph.coupons} {T T' : D.Tail c}
    (hchart : T.chart = T'.chart) (hd : T.depth = T'.depth) : T.shift = T'.shift := by
  have h1 := T.chart_foot (0, -T.depth - 1) (by simp only; linarith [T.margin_pos])
  have h2 := T'.chart_foot (0, -T.depth - 1) (by simp only; linarith [T'.margin_pos])
  rw [hchart, h2] at h1
  simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1.symm

/-- Two systems of tails with the same charts, columns, widths and lengths of the bands have the
same feet. -/
theorem feet_eq_of_chart_eq (h : ∀ c, (τ c).chart = (τ' c).chart ∧
    (τ c).column = (τ' c).column ∧ (τ c).halfWidth = (τ' c).halfWidth ∧
    (τ c).depth = (τ' c).depth) : τ.feet = τ'.feet := by
  have key : τ.foot = τ'.foot := by
    funext ℓ
    have hc : τ.legColumn ℓ = τ'.legColumn ℓ := by
      unfold legColumn Tail.cableColumn
      rw [(h ℓ.coupon).2.1, (h ℓ.coupon).2.2.1]
      rfl
    unfold foot
    rw [hc, shift_eq_of_chart_eq (h ℓ.coupon).1 (h ℓ.coupon).2.2.2]
  unfold feet
  rw [key]

end TailSystem

namespace Cutting

open TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Cuttings along tails with the same bands have the same value.** If the tails of two
cuttings of a diagram have the same charts, columns, widths and lengths of the bands, and the
coupons stand in the same order, the two cuttings have the same value. -/
theorem val_eq_of_chart_eq {X X' : D.Cutting}
    (h : ∀ c, (X.tails c).chart = (X'.tails c).chart ∧
      (X.tails c).column = (X'.tails c).column ∧
      (X.tails c).halfWidth = (X'.tails c).halfWidth ∧ (X.tails c).depth = (X'.tails c).depth)
    (hσ : X.order = X'.order) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hA : A.IsCentred) (hB : B.IsCentred) : X.val hθ p hA hB = X'.val hθ p hA hB := by
  have hsep := X.isClear.isSeparated
  have hb : X.tails.bottom hsep = X.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, X.isCut.pts_eq])
  have hb' : X.tails.bottom hsep = X'.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, X'.isCut.pts_eq, feet_eq_of_chart_eq h])
  exact val_eq_of_cutsIsotopic hθ
    ((hsep.cutsIsotopic_refl hA hB).congr (fun _ => ⟨rfl, rfl⟩) (fun δ => cutStrand_congr h δ)
      hb hb') hσ p hA hB

end Cutting

end Diagram

end RibbonGraphB

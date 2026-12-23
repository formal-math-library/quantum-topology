/-
Every diagram between rows is deformable to one that shows a row of all its coupons.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushPicture
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# A row window

All coupons of a diagram between rows are pushed down descending tails to one height near the
bottom face, where they stand in a row, with ribbons between them that do not turn back.

## Main results

* `RibbonGraphB.Diagram.exists_pushSetting`: the pushes can be set up.
* `RibbonGraphB.Diagram.exists_rowWindow`: every diagram with a coupon is deformable to one with
  a row window.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown
open RibbonDiagramB (boundary ends rowY rowEnd)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

namespace Diagram

/-- **The pushes can be set up** for every diagram between rows. -/
theorem exists_pushSetting (T : Diagram (boundary X) (boundary Y)) :
    Nonempty (PushSetting T) := by
  -- an interval of the centre line right of all points
  obtain ⟨d, hd, hdlt⟩ := TailExists.exists_pos_forall_finite (ι := Fin (ends X).length)
    (P := fun j d => RibbonDiagramB.rowY X j < 1 - d) fun j => by
      have := (RibbonDiagramB.rowY_mem X j).2
      exact ⟨(1 - rowY X j) / 2, by linarith, fun δ _ h => by linarith⟩
  set a := 1 - min d (1 / 4) with ha
  have hmin : 0 < min d (1 / 4) := lt_min hd (by norm_num)
  have hmin' := min_le_right d (1 / 4)
  have hja : ∀ j, rowY X j < a := fun j => hdlt j _ hmin (min_le_left _ _)
  obtain ⟨δ, hδ, -, hfc, hcf, -, -, hcoupon⟩ := T.exists_collar
  obtain ⟨τ, m, hm, hmle, hmargin, hclear, hmono, hband, hoff, hfeet, horder⟩ :=
    T.exists_tailSystem_margin (a := a) (b := (a + 1) / 2) (δ := min (δ / 3) (1 / 4))
      (by linarith) (by linarith) (by linarith) (lt_min (by linarith) (by norm_num))
      fun p hp y hy hpy => by
        obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff X).1 hp
        have : rowY X j = y := congrArg Prod.snd hpy
        linarith [hja j, hy.1]
  have hmδ : m ≤ δ / 3 := hmle.trans (min_le_left _ _)
  have hm4 : m ≤ 1 / 4 := hmle.trans (min_le_right _ _)
  obtain ⟨η₀, hη₀, hη₀', hfoot, hhigh⟩ := TailSystem.exists_heightRadius hm hmargin hmono
    fun c q hq => by
      have := (hcoupon (unitSquare.domRestrict (T.plaque c), Arrow.mk (T.colouring.coupon c))
        ⟨c, rfl⟩ ⟨q, hq⟩).1
      simp only [domRestrict_apply] at this
      linarith
  obtain ⟨W, hW, hWg⟩ := TailSystem.exists_legWindows hclear hmono hband hoff hη₀
  -- the radius of the tubes and the numbers
  obtain ⟨η₁, hη₁, hη₁le⟩ := TailExists.exists_pos_forall_finite (ι := Fin T.graph.coupons)
    (P := fun c η => ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      (z ∈ (W.straightened (right_mem_Icc.2 zero_le_one)).figure.1 ∧
          z.1 ∈ frontTube (τ c).chart '' τ.pushTube η c) ↔
        ∃ ℓ : T.graph.Leg, ℓ.coupon = c ∧
          z ∈ T.straightLegFigure (frontTube (τ c).chart) η ℓ) fun c => by
      obtain ⟨η', h', -, h⟩ := W.exists_straightTube c
      exact ⟨η', h', fun η h0 hle => h η ⟨h0, hle⟩⟩
  set η := min (min η₁ W.η) (m / 32) with hη
  have hη0 : 0 < η := lt_min (lt_min hη₁ W.radius.pos) (by linarith)
  have hηW : η ≤ W.η := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨N, hNm, hNη⟩ := TailSystem.exists_pushNumbers hm hm4 hmargin hη0
    (by linarith [min_le_right (min η₁ W.η) (m / 32)])
  -- the first squeezes and the descents
  obtain ⟨ε₁, hε₁, hε₁le⟩ := TailExists.exists_pos_forall_finite (ι := T.graph.Leg)
    (P := fun ℓ ε => ℓ.top = false →
      ∃ f, (N.sizes ℓ.coupon).IsDescent ε (T.legX ℓ) f) fun ℓ => by
      by_cases hℓ : ℓ.top = false
      · obtain ⟨ε₀, hε₀, h⟩ := PushSizes.exists_descent (P := N.sizes ℓ.coupon) (y := T.legX ℓ)
          (N.hasRoom _) (Ioo_subset_Icc_self (T.legPos_mem_Ioo _ _ (T.legX_mem_legPos ℓ))) (by
            show T.legX ℓ ≤ (τ ℓ.coupon).column - 2 * ((τ ℓ.coupon).halfWidth / 2)
            linarith [W.gap_lt_column ℓ hℓ, W.gap_pos])
        exact ⟨ε₀, hε₀, fun ε h0 hle _ => h ε ⟨h0, hle⟩⟩
      · exact ⟨1, one_pos, fun _ _ _ h => absurd h hℓ⟩
  obtain ⟨ε₂, hε₂, hε₂le⟩ := TailExists.exists_pos_forall_finite (ι := Fin T.graph.coupons)
    (P := fun c ε => ε ≤ (N.sizes c).radius) fun c =>
      ⟨_, (N.sizes c).radius_pos, fun _ _ h => h⟩
  set ε := min (min ε₁ ε₂) (η / 8) with hε
  have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (by linarith)
  have hf : ∀ ℓ : T.graph.Leg, ∃ f : ℝ → ℝ,
      ℓ.top = false → (N.sizes ℓ.coupon).IsDescent ε (T.legX ℓ) f := fun ℓ => by
    by_cases hℓ : ℓ.top = false
    · obtain ⟨f, hf⟩ :=
        hε₁le ℓ ε hε0 ((min_le_left _ _).trans (min_le_left _ _)) hℓ
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => 0, fun h => absurd h hℓ⟩
  choose f hf using hf
  exact ⟨{
    tails := τ, windows := W, numbers := N, ε := ε, descent := f
    radius := W.radius.mono N.η_pos (hNη.le.trans hηW)
    tube := fun c => hη₁le c N.η N.η_pos
      (hNη.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    foot_or_high := fun c v hv => by
      rw [hNm]
      exact hfoot c v (Metric.thickening_mono ((hNη.le.trans hηW).trans hW) _ hv)
    high := fun c v hv => by
      rw [hNm]
      exact hhigh c v (Metric.thickening_mono ((hNη.le.trans hηW).trans hW) _ hv)
    low_figure := fun z hz => by
      rw [hNm] at hz
      rw [W.mem_straightened_figure_iff_of_low hWg (by linarith)
        (fun c v hv => hhigh c v (Metric.thickening_mono hW _ hv)) hz]
      exact ⟨fun h => hfc z h (by linarith), fun h => hcf z h (by linarith)⟩
    ε_pos := hε0
    ε_le := by rw [hNη]; exact min_le_right _ _
    ε_le_radius := fun c => hε₂le c ε hε0 ((min_le_left _ _).trans (min_le_right _ _))
    isDescent := hf
    left_of_feet := fun c j => (hja j).trans (hfeet c).1
    order := horder }⟩

/-- **Every diagram with a coupon is deformable to one with a row window.** -/
theorem exists_rowWindow (T : Diagram (boundary X) (boundary Y)) (hpos : 0 < T.graph.coupons) :
    ∃ (T' : Diagram (boundary X) (boundary Y)) (L : Fin T.graph.coupons → CouponBlock C)
      (P : RowPicture L) (lo bot top hi : ℝ),
      T.IsDeformableTo T' ∧ 0 < lo ∧ hi < 1 ∧ lo < 2 * bot - top ∧ 2 * top - bot < hi ∧
        P.IsOrdered lo bot top hi ∧ T'.IsRowWindow P lo bot top hi := by
  obtain ⟨S⟩ := T.exists_pushSetting
  obtain ⟨T', hdef, hfig⟩ := S.exists_diagram
  obtain ⟨h1, -, -, -, -, h6⟩ := S.window_bounds
  have hk := S.numbers.scale_lt.1
  refine ⟨T', S.rowData.shape, S.rowData.picture, S.lo, S.numbers.bot, S.top, S.hi, hdef, h1, h6,
    ?_, ?_, S.isOrdered, S.isRowWindow hpos hfig⟩ <;>
    simp only [PushSetting.lo, PushSetting.top, PushSetting.hi] <;> linarith

end Diagram

end RibbonGraphB

end

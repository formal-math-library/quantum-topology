/-
The normal form of the tails of two cuttings: ruled bands that agree near the coupons.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.Heightify
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut
import Canon.Lemmas.RibbonGraph.TailIndep.SameVal
import Canon.Lemmas.RibbonGraph.TailIndep.Straighten

/-!
# Ruled tails for two cuttings

Two systems of tails of one diagram that are clear for all narrower bands and descend, with the
same middle columns, can be brought to a common normal form without changing the isotopy
classes of their cuts. The bands are narrowed; the columns are run so that, below a row near
the coupons, the charts measure the height in the cube; and below a lower row the rows of the
bands are straightened. The rows are chosen so close to the coupons, where the charts of both
systems are the squares of the coupons, that the two new systems have the same charts down to a
row below the row from which they are ruled.

## Main definitions and results

* `RibbonGraphB.Diagram.TailSystem.exists_ruled_pair`: the normal form of two systems of tails.
* `RibbonGraphB.Diagram.Cutting.withTails`: the cutting along another system of tails whose
  feet lie within the feet of the cutting.
* `RibbonGraphB.Diagram.Cutting.exists_ruled`: two cuttings whose tails have the same feet and
  widths have the cuts of two cuttings with ruled tails that agree near the coupons.
* `RibbonGraphB.Diagram.Cutting.exists_ruled_val`: the same, for the values of the cuttings.
-/

open CategoryTheory MonoidalCategory Set RowRescale
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

section Tails

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons}

/-- Two tails of a coupon with the same middle column and depth whose charts agree from the row
`r` on have the same axis and the same directions of the rows at the axis from the height
`r + depth` on. -/
theorem axis_eq_of_chart_eq {T T' : D.Tail c} (hcol : T'.column = T.column)
    (hd : T'.depth = T.depth) {r : ℝ} (h : ∀ q : ℝ × ℝ, r ≤ q.2 → T'.chart q = T.chart q)
    {z : ℝ} (hz : r + T.depth ≤ z) : T'.axis z = T.axis z ∧ T'.axisRow z = T.axisRow z := by
  unfold axis axisRow
  rw [hcol, hd, h (T.column, z - T.depth) (by simp only; linarith),
    fderiv_one_zero_congr_row T.chart_contDiff T'.chart_contDiff (t := z - T.depth)
      (fun x => h (x, z - T.depth) (by simp only; linarith)) T.column]
  exact ⟨rfl, rfl⟩

end Tail

namespace TailSystem

variable {τ τ' : D.TailSystem}

/-- **The normal form of two systems of tails.** Let `τ` and `τ'` be systems of tails of a
diagram between centred boundaries that are clear for all narrower bands and descend, with the
same middle columns. Then there are rows `r < t₁` and `ε > 0` such that for every half width
`0 < w ≤ ε` there are systems of tails `σ` and `σ'`, clear for all narrower bands and
descending, with the middle columns, the widths and the feet of the bands of `τ` and `τ'`
narrowed to the half width `w`, which are ruled below the row `t₁` along their axes, have the
same depths, greater than `-r`, and the same charts from the row `r` on, and whose cuts are
isotopic to the cuts along the narrowed bands of `τ` and `τ'`. -/
theorem exists_ruled_pair (hτ : τ.IsFanClear) (hτ' : τ'.IsFanClear)
    (hmono : ∀ c, (τ c).IsMonotone) (hmono' : ∀ c, (τ' c).IsMonotone)
    (hcol : ∀ c, (τ' c).column = (τ c).column) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ t₁ r ε : ℝ, r < t₁ ∧ 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ (σ σ' : D.TailSystem) (hσ : σ.IsFanClear) (hσ' : σ'.IsFanClear),
        (∀ c, (σ c).column = (τ c).column ∧ (σ c).halfWidth = (τ c).narrowWidth w ∧
          (σ c).shift = (τ c).shift ∧ (σ c).IsMonotone ∧
          (σ c).IsRuled t₁ (σ c).axis (σ c).axisRow ∧ -(σ c).depth < r) ∧
        (∀ c, (σ' c).column = (τ' c).column ∧ (σ' c).halfWidth = (τ' c).narrowWidth w ∧
          (σ' c).shift = (τ' c).shift ∧ (σ' c).IsMonotone ∧
          (σ' c).IsRuled t₁ (σ' c).axis (σ' c).axisRow ∧ (σ' c).depth = (σ c).depth) ∧
        (∀ c (q : ℝ × ℝ), r ≤ q.2 → (σ' c).chart q = (σ c).chart q) ∧
        CutsIsotopic (τ.narrow fun _ => w) σ
          ((τ.narrow fun _ => w).bottom (hτ.narrow _).isClear.isSeparated)
          (σ.bottom hσ.isClear.isSeparated) ∧
        CutsIsotopic (τ'.narrow fun _ => w) σ'
          ((τ'.narrow fun _ => w).bottom (hτ'.narrow _).isClear.isSeparated)
          (σ'.bottom hσ'.isClear.isSeparated) := by
  -- a common margin
  obtain ⟨m, hm, hmle⟩ := TangleB.exists_pos_forall_le_of_finite
    (fun c => min (τ c).margin (τ' c).margin) fun c => lt_min (τ c).margin_pos (τ' c).margin_pos
  have hmT : ∀ c, m ≤ (τ c).margin := fun c => (hmle c).trans (min_le_left _ _)
  have hmT' : ∀ c, m ≤ (τ' c).margin := fun c => (hmle c).trans (min_le_right _ _)
  -- the descent of the middle columns near the coupons
  have hΔ : ∀ c, 0 < ((τ c).chart ((τ c).column, -(m / 2))).2.2 -
      ((τ c).chart ((τ c).column, -(3 * m / 4))).2.2 := by
    intro c
    have hd : m < (τ c).depth := lt_of_le_of_lt (hmT c) (τ c).margin_lt
    have h1 : ((τ c).chart ((τ c).column, -(3 * m / 4))).2.2 <
        ((τ c).chart ((τ c).column, -(m / 2))).2.2 :=
      (hmono c).strictMonoOn_height (a := -(3 * m / 4)) (b := -(m / 2))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  obtain ⟨u, hu, hule⟩ := TangleB.exists_pos_forall_le_of_finite
    (fun c => min ((((τ c).chart ((τ c).column, -(m / 2))).2.2 -
      ((τ c).chart ((τ c).column, -(3 * m / 4))).2.2) / 8) (m / 64))
    fun c => lt_min (div_pos (hΔ c) (by norm_num)) (by linarith)
  have hum : ∀ c : Fin D.graph.coupons, 64 * u ≤ m := fun c => by
    have := (hule c).trans (min_le_right _ _)
    linarith
  have huΔ : ∀ c, ((τ c).chart ((τ c).column, -(3 * m / 4))).2.2 + 4 * u <
      ((τ c).chart ((τ c).column, -(m / 2))).2.2 := fun c => by
    have := (hule c).trans (min_le_left _ _)
    linarith
  -- the changes of parameter
  have hpair := fun c => Tail.exists_isReparam_height₂ (τ c) (τ' c) (hcol c) (hmono c) (hmono' c)
    hm (hmT c) (hmT' c) hu (hum c) (huΔ c)
  choose φ φ' ε₀ hε₀ hd' hφ hφ' hlev hagr using hpair
  have hτ₁ := hτ.reparam hφ
  have hτ₁' := hτ'.reparam hφ'
  -- the straightenings
  obtain ⟨ε₁, hε₁, h₁⟩ := hτ₁.exists_straighten hA hB (t₁ := fun _ => -(m / 2) - 3 * u)
    (a := fun _ => -(m / 2) - 2 * u) (b := fun _ => -(m / 2) - u) (ε := ε₀)
    (fun c => by
      show -(((τ c).chart ((τ c).column, -(m / 2))).2.2 + m / 2) < -(m / 2) - 3 * u
      linarith [hd' c])
    (fun c => by linarith) (fun c => by linarith) (fun c => by linarith [hum c])
    (fun c => by
      show -(m / 2) - 2 * u ≤ -u
      linarith [hum c])
    hε₀ (fun c q hq hq' => (hlev c q hq hq').1)
  obtain ⟨ε₂, hε₂, h₂⟩ := hτ₁'.exists_straighten hA hB (t₁ := fun _ => -(m / 2) - 3 * u)
    (a := fun _ => -(m / 2) - 2 * u) (b := fun _ => -(m / 2) - u) (ε := ε₀)
    (fun c => by
      show -(((τ c).chart ((τ c).column, -(m / 2))).2.2 + m / 2) < -(m / 2) - 3 * u
      linarith [hd' c])
    (fun c => by linarith) (fun c => by linarith) (fun c => by linarith [hum c])
    (fun c => by
      show -(m / 2) - 2 * u ≤ -u
      linarith [hum c])
    hε₀ (fun c q hq hq' => (hlev c q (by rw [← hcol c]; exact hq) hq').2)
  refine ⟨-(m / 2) - 3 * u, -(m / 2) - 4 * u, min ε₁ ε₂, by linarith, lt_min hε₁ hε₂,
    fun w hw hwε => ?_⟩
  obtain ⟨σ, hσ, hσ1, hσch, hσmono, hσruled, hσiso⟩ :=
    h₁ (fun _ => w) fun c => ⟨hw, hwε.trans (min_le_left _ _)⟩
  obtain ⟨σ', hσ', hσ'1, hσ'ch, hσ'mono, hσ'ruled, hσ'iso⟩ :=
    h₂ (fun _ => w) fun c => ⟨hw, hwε.trans (min_le_right _ _)⟩
  refine ⟨σ, σ', hσ, hσ', fun c => ⟨(hσ1 c).1, (hσ1 c).2.1, (hσ1 c).2.2.2.1,
    hσmono (isMonotone_reparam hφ hmono) c, hσruled c, ?_⟩,
    fun c => ⟨(hσ'1 c).1, (hσ'1 c).2.1, (hσ'1 c).2.2.2.1,
      hσ'mono (isMonotone_reparam hφ' hmono') c, hσ'ruled c, ?_⟩, fun c q hq => ?_, ?_, ?_⟩
  · rw [(hσ1 c).2.2.1]
    show -(((τ c).chart ((τ c).column, -(m / 2))).2.2 + m / 2) < -(m / 2) - 4 * u
    linarith [hd' c]
  · rw [(hσ'1 c).2.2.1, (hσ1 c).2.2.1]
    rfl
  · rw [hσ'ch c q, hσch c q]
    have hc : (reparam hφ' c).column = (reparam hφ c).column := hcol c
    rw [hc]
    exact straightChart_congr_row (reparam hφ c).chart_contDiff (reparam hφ' c).chart_contDiff
      _ _ (t := q.2) (fun x => hagr c (x, q.2) hq) q.1
  · have hφn : ∀ c, ((τ.narrow fun _ => w) c).IsReparam (φ c)
        (((τ c).chart ((τ c).column, -(m / 2))).2.2 + m / 2) u := fun c =>
      ⟨(hφ c).contDiff, (hφ c).pos, (hφ c).margin_pos, (hφ c).margin_lt, (hφ c).margin_le,
        (hφ c).top, (hφ c).bot⟩
    have h1 : CutsIsotopic (τ.narrow fun _ => w) ((reparam hφ).narrow fun _ => w)
        ((τ.narrow fun _ => w).bottom (hτ.narrow _).isClear.isSeparated)
        (((reparam hφ).narrow fun _ => w).bottom (hτ₁.narrow _).isClear.isSeparated) :=
      cutsIsotopic_reparam (hτ.narrow fun _ => w) hφn hA hB
    exact h1.trans hσiso (isCentred_bottom _ hA) hB
      (hτ₁.narrow _).isClear.isSeparated.exists_forall_cut
  · have hφn : ∀ c, ((τ'.narrow fun _ => w) c).IsReparam (φ' c)
        (((τ c).chart ((τ c).column, -(m / 2))).2.2 + m / 2) u := fun c =>
      ⟨(hφ' c).contDiff, (hφ' c).pos, (hφ' c).margin_pos, (hφ' c).margin_lt, (hφ' c).margin_le,
        (hφ' c).top, (hφ' c).bot⟩
    have h1 : CutsIsotopic (τ'.narrow fun _ => w) ((reparam hφ').narrow fun _ => w)
        ((τ'.narrow fun _ => w).bottom (hτ'.narrow _).isClear.isSeparated)
        (((reparam hφ').narrow fun _ => w).bottom (hτ₁'.narrow _).isClear.isSeparated) :=
      cutsIsotopic_reparam (hτ'.narrow fun _ => w) hφn hA hB
    exact h1.trans hσ'iso (isCentred_bottom _ hA) hB
      (hτ₁'.narrow _).isClear.isSeparated.exists_forall_cut

end TailSystem

namespace Cutting

open TailSystem

/-- The cutting along another system of tails of the diagram, clear for all narrower bands and
descending, with the middle columns of the tails of the cutting and with feet within the feet of
the cutting: the same coupons in the same order, and a diagram cut along the new tails. -/
def withTails (X : D.Cutting) (σ : D.TailSystem) (hσ : σ.IsFanClear)
    (hmono : ∀ c, (σ c).IsMonotone) (hcol : ∀ c, (σ c).column = (X.tails c).column)
    (hleft : ∀ c, X.tails.footLeft c ≤ σ.footLeft c)
    (hright : ∀ c, σ.footRight c ≤ X.tails.footRight c) : D.Cutting where
  tails := σ
  order := X.order
  bottom := σ.bottom hσ.isClear.isSeparated
  diagram := (exists_isCut_bottom hσ.isClear.isSeparated).choose
  isFanClear := hσ
  isMonotone := hmono
  column_eq c := (hcol c).trans (X.column_eq c)
  isRightFooted a ha c := (X.isRightFooted a ha c).trans_le (hleft c)
  isFootOrder := ⟨X.isFootOrder.1, X.isFootOrder.2.imp fun {c c'} hcc' =>
    ((hright c).trans_lt hcc').trans_le (hleft c')⟩
  isCut := (exists_isCut_bottom hσ.isClear.isSeparated).choose_spec
  colWord_bottom := σ.colWord_eq
    ⟨X.isFootOrder.1, X.isFootOrder.2.imp fun {c c'} hcc' =>
      ((hright c).trans_lt hcc').trans_le (hleft c')⟩
    (fun a ha c => (X.isRightFooted a ha c).trans_le (hleft c)) rfl

/-- **Two cuttings have cuts with ruled tails that agree near the coupons.** Let `Y` and `Y'`
be cuttings of a diagram between centred boundaries whose tails have the same feet of the middle
columns and the same widths. Then there are cuttings `Z` and `Z'` with the coupons in the orders
of `Y` and `Y'`, whose cuts are isotopic to the cuts of `Y` and `Y'`, and rows `r < t₁` such
that the tails of `Z` and `Z'` are ruled below the row `t₁` along their axes, have the same
widths, depths and feet, and have the same charts from the row `r` on, which lies above the
lower edges of the bands; from the height `r + depth` on their axes and the directions of their
rows at the axes agree. -/
theorem exists_ruled (Y Y' : D.Cutting)
    (hal : ∀ c, (Y'.tails c).shift = (Y.tails c).shift ∧
      (Y'.tails c).halfWidth = (Y.tails c).halfWidth)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (Z Z' : D.Cutting) (t₁ r : ℝ), Z.order = Y.order ∧ Z'.order = Y'.order ∧
      CutsIsotopic Y.tails Z.tails Y.bottom Z.bottom ∧
      CutsIsotopic Y'.tails Z'.tails Y'.bottom Z'.bottom ∧ r < t₁ ∧
      ∀ c, (Z.tails c).IsRuled t₁ (Z.tails c).axis (Z.tails c).axisRow ∧
        (Z'.tails c).IsRuled t₁ (Z'.tails c).axis (Z'.tails c).axisRow ∧
        (Z'.tails c).halfWidth = (Z.tails c).halfWidth ∧
        (Z'.tails c).depth = (Z.tails c).depth ∧ (Z'.tails c).shift = (Z.tails c).shift ∧
        -(Z.tails c).depth < r ∧
        (∀ z, r + (Z.tails c).depth ≤ z → (Z'.tails c).axis z = (Z.tails c).axis z ∧
          (Z'.tails c).axisRow z = (Z.tails c).axisRow z) ∧
        ∀ q : ℝ × ℝ, r ≤ q.2 → (Z'.tails c).chart q = (Z.tails c).chart q := by
  have hcol : ∀ c, (Y'.tails c).column = (Y.tails c).column := fun c =>
    (Y'.column_eq c).trans (Y.column_eq c).symm
  obtain ⟨t₁, r, ε, hrt, hε, h⟩ := exists_ruled_pair Y.isFanClear Y'.isFanClear Y.isMonotone
    Y'.isMonotone hcol hA hB
  obtain ⟨σ, σ', hσ, hσ', hσ1, hσ'1, hch, hiso, hiso'⟩ := h ε hε le_rfl
  -- the feet of the new tails lie within the feet of the cuttings
  have hleft : ∀ c, Y.tails.footLeft c ≤ σ.footLeft c := fun c => by
    have h1 := (Y.tails c).narrowWidth_le ε
    change (Y.tails c).shift + (Y.tails c).column - (Y.tails c).halfWidth ≤
      (σ c).shift + (σ c).column - (σ c).halfWidth
    rw [(hσ1 c).1, (hσ1 c).2.1, (hσ1 c).2.2.1]
    linarith
  have hright : ∀ c, σ.footRight c ≤ Y.tails.footRight c := fun c => by
    have h1 := (Y.tails c).narrowWidth_le ε
    change (σ c).shift + (σ c).column + (σ c).halfWidth ≤
      (Y.tails c).shift + (Y.tails c).column + (Y.tails c).halfWidth
    rw [(hσ1 c).1, (hσ1 c).2.1, (hσ1 c).2.2.1]
    linarith
  have hleft' : ∀ c, Y'.tails.footLeft c ≤ σ'.footLeft c := fun c => by
    have h1 := (Y'.tails c).narrowWidth_le ε
    change (Y'.tails c).shift + (Y'.tails c).column - (Y'.tails c).halfWidth ≤
      (σ' c).shift + (σ' c).column - (σ' c).halfWidth
    rw [(hσ'1 c).1, (hσ'1 c).2.1, (hσ'1 c).2.2.1]
    linarith
  have hright' : ∀ c, σ'.footRight c ≤ Y'.tails.footRight c := fun c => by
    have h1 := (Y'.tails c).narrowWidth_le ε
    change (σ' c).shift + (σ' c).column + (σ' c).halfWidth ≤
      (Y'.tails c).shift + (Y'.tails c).column + (Y'.tails c).halfWidth
    rw [(hσ'1 c).1, (hσ'1 c).2.1, (hσ'1 c).2.2.1]
    linarith
  -- the cuts
  have hb : Y.tails.bottom Y.isClear.isSeparated = Y.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, Y.isCut.pts_eq])
  have hb' : Y'.tails.bottom Y'.isClear.isSeparated = Y'.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, Y'.isCut.pts_eq])
  have hY : CutsIsotopic Y.tails σ Y.bottom (σ.bottom hσ.isClear.isSeparated) :=
    ((Y.isFanClear.cutsIsotopic_narrow (fun _ => ε) hA hB).trans hiso (isCentred_bottom _ hA) hB
      (Y.isFanClear.narrow _).isClear.isSeparated.exists_forall_cut).congr
        (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hb rfl
  have hY' : CutsIsotopic Y'.tails σ' Y'.bottom (σ'.bottom hσ'.isClear.isSeparated) :=
    ((Y'.isFanClear.cutsIsotopic_narrow (fun _ => ε) hA hB).trans hiso' (isCentred_bottom _ hA)
      hB (Y'.isFanClear.narrow _).isClear.isSeparated.exists_forall_cut).congr
        (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hb' rfl
  refine ⟨Y.withTails σ hσ (fun c => (hσ1 c).2.2.2.1) (fun c => (hσ1 c).1) hleft hright,
    Y'.withTails σ' hσ' (fun c => (hσ'1 c).2.2.2.1) (fun c => (hσ'1 c).1) hleft' hright',
    t₁, r, rfl, rfl, hY, hY', hrt, fun c => ?_⟩
  have hcσ : (σ' c).column = (σ c).column := by
    rw [(hσ'1 c).1, (hσ1 c).1, hcol c]
  refine ⟨(hσ1 c).2.2.2.2.1, (hσ'1 c).2.2.2.2.1, ?_, (hσ'1 c).2.2.2.2.2, ?_, (hσ1 c).2.2.2.2.2,
    fun z hz => Tail.axis_eq_of_chart_eq hcσ (hσ'1 c).2.2.2.2.2 (hch c) hz, hch c⟩
  · show (σ' c).halfWidth = (σ c).halfWidth
    rw [(hσ'1 c).2.1, (hσ1 c).2.1, Tail.narrowWidth, Tail.narrowWidth, (hal c).2]
  · show (σ' c).shift = (σ c).shift
    rw [(hσ'1 c).2.2.1, (hσ1 c).2.2.1, (hal c).1]

end Cutting

end Tails

section Value

open TangleB.RibbonCat TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Two cuttings have the values of two cuttings with ruled tails that agree near the
coupons.** Let `Y` and `Y'` be cuttings of a diagram between centred boundaries whose tails
have the same feet of the middle columns and the same widths. Then there are cuttings `Z` and
`Z'` with the coupons in the orders of `Y` and `Y'` and with the values of `Y` and `Y'`, and
rows `r < t₁` such that the tails of `Z` and `Z'` are ruled below the row `t₁` along their
axes, have the same widths, depths and feet, and have the same charts from the row `r` on, which
lies above the lower edges of the bands; from the height `r + depth` on their axes and the
directions of their rows at the axes agree. -/
theorem Cutting.exists_ruled_val (Y Y' : D.Cutting)
    (hal : ∀ c, (Y'.tails c).shift = (Y.tails c).shift ∧
      (Y'.tails c).halfWidth = (Y.tails c).halfWidth)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (Z Z' : D.Cutting) (t₁ r : ℝ), Z.order = Y.order ∧ Z'.order = Y'.order ∧
      (∀ p, Z.val hθ p hA hB = Y.val hθ p hA hB) ∧
      (∀ p, Z'.val hθ p hA hB = Y'.val hθ p hA hB) ∧ r < t₁ ∧
      ∀ c, (Z.tails c).IsRuled t₁ (Z.tails c).axis (Z.tails c).axisRow ∧
        (Z'.tails c).IsRuled t₁ (Z'.tails c).axis (Z'.tails c).axisRow ∧
        (Z'.tails c).halfWidth = (Z.tails c).halfWidth ∧
        (Z'.tails c).depth = (Z.tails c).depth ∧ (Z'.tails c).shift = (Z.tails c).shift ∧
        -(Z.tails c).depth < r ∧
        (∀ z, r + (Z.tails c).depth ≤ z → (Z'.tails c).axis z = (Z.tails c).axis z ∧
          (Z'.tails c).axisRow z = (Z.tails c).axisRow z) ∧
        ∀ q : ℝ × ℝ, r ≤ q.2 → (Z'.tails c).chart q = (Z.tails c).chart q := by
  obtain ⟨Z, Z', t₁, r, hσ, hσ', hiso, hiso', hrt, h⟩ := Cutting.exists_ruled Y Y' hal hA hB
  exact ⟨Z, Z', t₁, r, hσ, hσ',
    fun p => (Cutting.val_eq_of_cutsIsotopic hθ hiso hσ.symm p hA hB).symm,
    fun p => (Cutting.val_eq_of_cutsIsotopic hθ hiso' hσ'.symm p hA hB).symm, hrt, h⟩

end Value

end Diagram

end RibbonGraphB

end

/-
Moving the feet of a cutting does not change its value.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Width
import Canon.Lemmas.RibbonGraph.TailIndep.FootSlide
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut

/-!
# Moving the feet of a cutting

The feet of the tails of a cutting of a ribbon diagram can be moved along the centre line of the
bottom face, as long as the blocks of the feet of the coupons stay in the same order to the right
of the points of the bottom of the diagram. The result is again a cutting, with the coupons in
the same order, and it has the same value.

Two cuttings with the coupons in the same order can therefore be brought to a common position at
the feet without changing their values: the bands are narrowed to common half widths, as small
as we please, and the feet of the second cutting are moved onto the feet of the first.

* `RibbonGraphB.Diagram.TailSystem.IsSlide.isFanClear_slide`: a system of tails that is clear for
  all narrower bands stays so when its feet are moved.
* `RibbonGraphB.Diagram.Cutting.slide`: the cutting with its feet moved, and
  `RibbonGraphB.Diagram.Cutting.val_slide`: it has the same value.
* `RibbonGraphB.Diagram.Cutting.exists_isSlide_narrow`: the feet of a cutting can be moved onto
  the feet of another cutting with the coupons in the same order, after both have been narrowed.
* `RibbonGraphB.Diagram.Cutting.exists_aligned`: two cuttings with the coupons in the same order
  have the values of two cuttings with the same half widths and the same feet.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

section Tails

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace IsSlide

variable {τ : D.TailSystem} {m : ℝ} {Δ : Fin D.graph.coupons → ℝ} (h : τ.IsSlide m Δ)

/-- Moving the feet does not change the fans of the coupons. -/
@[simp] theorem slide_fan (c : Fin D.graph.coupons) : (slide h).fan c = τ.fan c := rfl

/-- **A system of descending tails that is clear for all narrower bands stays so when its feet
are moved.** -/
theorem isFanClear_slide (hτ : τ.IsFanClear) (hmono : ∀ c, (τ c).IsMonotone) :
    (slide h).IsFanClear := by
  have hS : ∀ c, ∀ q ∈ (τ c).region, m ≤ q.2 + (τ c).depth → m ≤ ((τ c).chart q).2.2 :=
    fun c q hq hle => (τ c).le_chart_height_of_mem_region (hmono c) h.pos.le (h.lt_margin c)
      (h.plaque c) hq hle
  have hcol : ∀ c, ∀ q ∈ (τ c).region, q.2 + (τ c).depth < m →
      q.1 ∈ Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth) :=
    fun c q hq hlt => (τ c).fst_mem_of_mem_region hq (hlt.trans (h.lt_margin c))
  have hband : ∀ c, (τ c).band ⊆ (τ c).region := fun c => (τ c).subset_region_right
  refine ⟨(h.isClear_slide hτ.isClear hmono).strand_notMem, fun c c' hne => ?_, fun c => ?_⟩
  · have hd := hτ.disjoint c c' hne
    rcases h.blocks c c' hne with hb | hb
    · have ho := h.order c c' hb
      unfold footLeft footRight at hb ho
      exact (τ c).disjoint_image_slideChart (τ c') h.pos (h.lt_margin c) (h.lt_margin c')
        (fun q hq => hS c q (hband c hq)) (fun q hq => hS c' q (τ.fan_subset_region c' hq))
        (fun q hq => hcol c q (hband c hq)) (fun q hq => hcol c' q (τ.fan_subset_region c' hq))
        hb (by linarith) hd
    · have ho := h.order c' c hb
      unfold footLeft footRight at hb ho
      exact ((τ c').disjoint_image_slideChart (τ c) h.pos (h.lt_margin c') (h.lt_margin c)
        (fun q hq => hS c' q (τ.fan_subset_region c' hq)) (fun q hq => hS c q (hband c hq))
        (fun q hq => hcol c' q (τ.fan_subset_region c' hq)) (fun q hq => hcol c q (hband c hq))
        hb (by linarith) hd.symm).symm
  · refine (τ c).injOn_slideChart h.pos (h.lt_margin c) (fun q hq => hS c q ?_) (hτ.injOn c)
    rcases hq with hq | hq
    · exact τ.fan_subset_region c hq
    · exact hband c hq

end IsSlide

end TailSystem

namespace Cutting

open TailSystem

variable {m : ℝ} {Δ : Fin D.graph.coupons → ℝ}

/-- The cutting with the feet of its tails moved by `Δ` below the height `m`: the same coupons
in the same order, and a diagram cut along the moved tails. -/
def slide (X : D.Cutting) (h : X.tails.IsSlide m Δ) : D.Cutting :=
  (TailSystem.slide h).cutting X.order (h.isFanClear_slide X.isFanClear X.isMonotone)
    (h.isMonotone_slide X.isMonotone) X.column_eq h.isRightFooted_slide
    (h.isFootOrder_slide X.isFootOrder)

/-- The tails of the cutting `X.slide h` are the tails of `X` with their feet moved. -/
@[simp] theorem slide_tails (X : D.Cutting) (h : X.tails.IsSlide m Δ) :
    (X.slide h).tails = TailSystem.slide h := rfl

/-- Moving the feet of a cutting does not change the order of its coupons. -/
@[simp] theorem slide_order (X : D.Cutting) (h : X.tails.IsSlide m Δ) :
    (X.slide h).order = X.order := rfl

/-- **The feet of a cutting can be moved onto the feet of another cutting.** Let `X` and `X'` be
cuttings of a diagram with the coupons in the same order, and let both be narrowed to half
widths `w` that are positive and at most the half widths of the bands of both. Then the feet of
the narrowed `X'` can be moved by the differences of the shifts of the tails of `X` and `X'`. -/
theorem exists_isSlide_narrow (X X' : D.Cutting) (hσ : X.order = X'.order)
    {w : Fin D.graph.coupons → ℝ} (hw : ∀ c, 0 < w c) (hwX : ∀ c, w c ≤ (X.tails c).halfWidth)
    (hwX' : ∀ c, w c ≤ (X'.tails c).halfWidth) :
    ∃ m, (X'.narrow w).tails.IsSlide m fun c => (X.tails c).shift - (X'.tails c).shift := by
  have hcol : ∀ c, (X'.tails c).column = (X.tails c).column := fun c =>
    (X'.column_eq c).trans (X.column_eq c).symm
  have hL : ∀ c, (X'.narrow w).tails.footLeft c + ((X.tails c).shift - (X'.tails c).shift) =
      (X.narrow w).tails.footLeft c := fun c => by
    change (X'.tails c).shift + (X'.tails c).column - ((X'.tails c).narrow (w c)).halfWidth +
      ((X.tails c).shift - (X'.tails c).shift) =
      (X.tails c).shift + (X.tails c).column - ((X.tails c).narrow (w c)).halfWidth
    rw [(X'.tails c).narrow_halfWidth (hw c) (hwX' c),
      (X.tails c).narrow_halfWidth (hw c) (hwX c), hcol c]
    ring
  have hR : ∀ c, (X'.narrow w).tails.footRight c + ((X.tails c).shift - (X'.tails c).shift) =
      (X.narrow w).tails.footRight c := fun c => by
    change (X'.tails c).shift + (X'.tails c).column + ((X'.tails c).narrow (w c)).halfWidth +
      ((X.tails c).shift - (X'.tails c).shift) =
      (X.tails c).shift + (X.tails c).column + ((X.tails c).narrow (w c)).halfWidth
    rw [(X'.tails c).narrow_halfWidth (hw c) (hwX' c),
      (X.tails c).narrow_halfWidth (hw c) (hwX c), hcol c]
    ring
  refine exists_isSlide (X'.narrow w).tails (X'.narrow w).isRightFooted
    (X'.narrow w).isFootOrder (fun c => ?_) (fun c => ?_) (fun a ha c => ?_) ?_
  · rw [hL]
    exact ((X.narrow w).tails c).foot_pos
  · rw [hR]
    exact ((X.narrow w).tails c).foot_lt
  · rw [hL]
    exact (X.narrow w).isRightFooted a ha c
  · have h := (X.narrow w).isFootOrder.2
    rw [narrow_order, hσ] at h
    rw [narrow_order]
    exact h.imp fun {c c'} hcc' => by rw [hR, hL]; exact hcc'

end Cutting

end Tails

section Value

open TangleB.RibbonCat TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Moving the feet of a cutting does not change its value.** -/
theorem Cutting.val_slide (X : D.Cutting) {m : ℝ} {Δ : Fin D.graph.coupons → ℝ}
    (h : X.tails.IsSlide m Δ) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hA : A.IsCentred) (hB : B.IsCentred) : (X.slide h).val hθ p hA hB = X.val hθ p hA hB := by
  have hb : X.tails.bottom X.isClear.isSeparated = X.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, X.isCut.pts_eq])
  have hc : CutsIsotopic X.tails (X.slide h).tails X.bottom (X.slide h).bottom :=
    (h.cutsIsotopic_slide X.isClear X.isMonotone hA hB).congr (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl⟩) hb rfl
  exact (Cutting.val_eq_of_cutsIsotopic hθ hc rfl p hA hB).symm

/-- **Two cuttings with the coupons in the same order can be brought to a common position at the
feet.** For cuttings `X` and `X'` of a diagram with the coupons in the same order and a positive
number `w₀`, there are cuttings `Y` and `Y'` with the coupons in that order and with the values
of `X` and `X'`, whose tails have, at every coupon, the same half width, smaller than `w₀`, and
the same shift; the charts of the tails of `Y` are those of `X`. -/
theorem Cutting.exists_aligned (X X' : D.Cutting) (hσ : X.order = X'.order) (hA : A.IsCentred)
    (hB : B.IsCentred) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ Y Y' : D.Cutting, Y.order = X.order ∧ Y'.order = X.order ∧
      (∀ p, Y.val hθ p hA hB = X.val hθ p hA hB) ∧
      (∀ p, Y'.val hθ p hA hB = X'.val hθ p hA hB) ∧
      ∀ c, (Y.tails c).chart = (X.tails c).chart ∧
        (Y'.tails c).halfWidth = (Y.tails c).halfWidth ∧ (Y.tails c).halfWidth < w₀ ∧
        (Y'.tails c).shift = (Y.tails c).shift := by
  set w : Fin D.graph.coupons → ℝ := fun c =>
    min (w₀ / 2) (min (X.tails c).halfWidth (X'.tails c).halfWidth) with hwdef
  have hw : ∀ c, 0 < w c := fun c =>
    lt_min (half_pos hw₀) (lt_min (X.tails c).halfWidth_pos (X'.tails c).halfWidth_pos)
  have hwX : ∀ c, w c ≤ (X.tails c).halfWidth := fun c =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hwX' : ∀ c, w c ≤ (X'.tails c).halfWidth := fun c =>
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, h⟩ := X.exists_isSlide_narrow X' hσ hw hwX hwX'
  refine ⟨X.narrow w, (X'.narrow w).slide h, rfl, hσ.symm, fun p => X.val_narrow hθ w p hA hB,
    fun p => ((X'.narrow w).val_slide hθ h p hA hB).trans (X'.val_narrow hθ w p hA hB),
    fun c => ⟨rfl, ?_, ?_, ?_⟩⟩
  · change ((X'.tails c).narrow (w c)).halfWidth = ((X.tails c).narrow (w c)).halfWidth
    rw [(X'.tails c).narrow_halfWidth (hw c) (hwX' c),
      (X.tails c).narrow_halfWidth (hw c) (hwX c)]
  · change ((X.tails c).narrow (w c)).halfWidth < w₀
    rw [(X.tails c).narrow_halfWidth (hw c) (hwX c)]
    exact (min_le_left _ _).trans_lt (half_lt_self hw₀)
  · change (X'.tails c).shift + ((X.tails c).shift - (X'.tails c).shift) = (X.tails c).shift
    ring

end Value

end Diagram

end RibbonGraphB

end

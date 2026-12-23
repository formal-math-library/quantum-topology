/-
Narrowing the bands of a cutting does not change its value.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.Tail.IsCut
import Canon.Lemmas.RibbonGraph.Tail.Narrow
import Canon.Lemmas.RibbonGraph.TailIndep.ClearFamily
import Canon.Lemmas.RibbonGraph.TailIndep.ValIsotopy

/-!
# Narrowing the bands of a cutting

When the bands of a system of tails that is clear for all narrower bands are narrowed, the
continuations of the legs of the coupons move inside the fans of the coupons, and the feet move
along the centre line of the bottom face. The systems of tails with the bands of the intermediate
half widths form a smooth family of separated systems, so the cut does not change up to isotopy.

* `RibbonGraphB.Diagram.TailSystem.narrowFamily`: the family of the systems with narrower bands.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.cutsIsotopic_narrow`: the cuts along a system of
  tails and along the system with narrowed bands are isotopic.
* `RibbonGraphB.Diagram.TailSystem.cutting`: the cutting along a system of tails that is clear
  for all narrower bands, with the coupons in the order of its feet.
* `RibbonGraphB.Diagram.Cutting.narrow`: the cutting with narrowed bands, and
  `RibbonGraphB.Diagram.Cutting.val_narrow`: it has the same value.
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

variable (τ : D.TailSystem) (w : Fin D.graph.coupons → ℝ)

/-- The half width of the band of the coupon `c` at the time `s` of the narrowing of the bands
of `τ` to the half widths `w`. -/
def narrowingWidth (s : ℝ) (c : Fin D.graph.coupons) : ℝ :=
  (τ c).halfWidth + Real.smoothTransition s * ((τ c).narrowWidth (w c) - (τ c).halfWidth)

/-- The half widths of the narrowing bands are positive at every time. -/
theorem narrowingWidth_pos (s : ℝ) (c : Fin D.graph.coupons) : 0 < τ.narrowingWidth w s c := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have hp := (τ c).narrowWidth_pos (w c)
  have hle := (τ c).narrowWidth_le (w c)
  unfold narrowingWidth
  nlinarith

/-- The half widths of the narrowing bands are at most those of the bands of `τ`. -/
theorem narrowingWidth_le (s : ℝ) (c : Fin D.graph.coupons) :
    τ.narrowingWidth w s c ≤ (τ c).halfWidth := by
  have h0 := Real.smoothTransition.nonneg s
  have hle := (τ c).narrowWidth_le (w c)
  unfold narrowingWidth
  nlinarith

/-- The bands of a system of tails narrowing to the half widths `w`: at the time `s` the part
`Real.smoothTransition s` of the way. -/
def narrowFamily (s : ℝ) : D.TailSystem :=
  τ.narrow (τ.narrowingWidth w s)

/-- In `τ.narrowFamily w s`, the band of the coupon `c` has half width `τ.narrowingWidth w s c`. -/
theorem narrowFamily_halfWidth (s : ℝ) (c : Fin D.graph.coupons) :
    (τ.narrowFamily w s c).halfWidth = τ.narrowingWidth w s c :=
  (τ c).narrowWidth_of_le (τ.narrowingWidth_pos w s c) (τ.narrowingWidth_le w s c)

/-- The narrowing bands are a smooth family of systems of tails. -/
theorem isSmoothOn_narrowFamily (U : Set ℝ) : IsSmoothOn (τ.narrowFamily w) U where
  chart c := ((τ c).chart_contDiff.comp contDiff_snd).contDiffOn
  column _ := contDiffOn_const
  halfWidth c := by
    have h : (fun s => (τ.narrowFamily w s c).halfWidth) = fun s => τ.narrowingWidth w s c :=
      funext fun s => τ.narrowFamily_halfWidth w s c
    rw [h]
    exact (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).contDiffOn
  depth _ := contDiffOn_const

variable {τ}

/-- **Narrowing the bands of a system of tails that is clear for all narrower bands does not
change the isotopy class of the cut.** For all small splicing widths, the framed tangles of the
diagram cut along the system and of the diagram cut along the system with narrowed bands are
isotopic with free ends. -/
theorem IsFanClear.cutsIsotopic_narrow (h : τ.IsFanClear) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    CutsIsotopic τ (τ.narrow w) (τ.bottom h.isClear.isSeparated)
      ((τ.narrow w).bottom (h.narrow w).isClear.isSeparated) := by
  have key := (τ.isSmoothOn_narrowFamily w (Ioo (-1 : ℝ) 2)).cutsIsotopic_of_isSeparated
    (fun s _ => (h.narrow _).isClear.isSeparated) hA hB
    (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  -- the two ends of the family have the bands of `τ` and of `τ.narrow w`
  have h0 : ∀ c, (τ.narrowFamily w 0 c).halfWidth = (τ c).halfWidth := fun c => by
    rw [narrowFamily_halfWidth, narrowingWidth, Real.smoothTransition.zero, zero_mul, add_zero]
  have h1 : ∀ c, (τ.narrowFamily w 1 c).halfWidth = (τ.narrow w c).halfWidth := fun c => by
    rw [narrowFamily_halfWidth, narrowingWidth, Real.smoothTransition.one, one_mul]
    change _ = (τ c).narrowWidth (w c)
    ring
  have hcol : ∀ {τ₁ τ₂ : D.TailSystem}, (∀ c, (τ₁ c).column = (τ₂ c).column ∧
      (τ₁ c).halfWidth = (τ₂ c).halfWidth ∧ (τ₁ c).shift = (τ₂ c).shift) →
      τ₁.feet = τ₂.feet := by
    intro τ₁ τ₂ e
    have hf : τ₁.foot = τ₂.foot := by
      funext ℓ
      unfold foot legColumn Tail.cableColumn
      rw [(e ℓ.coupon).1, (e ℓ.coupon).2.1, (e ℓ.coupon).2.2]
      rfl
    unfold feet
    rw [hf]
  refine key.congr
    (fun δ => cutStrand_congr (τ := τ.narrowFamily w 0) (τ' := τ)
      (fun c => ⟨rfl, rfl, h0 c, rfl⟩) δ)
    (fun δ => cutStrand_congr (τ := τ.narrowFamily w 1) (τ' := τ.narrow w)
      (fun c => ⟨rfl, rfl, h1 c, rfl⟩) δ)
    (Boundary.eq_of_pts_eq ?_) (Boundary.eq_of_pts_eq ?_)
  · change A.pts ∪ (τ.narrowFamily w 0).feet = A.pts ∪ τ.feet
    exact congrArg _ (hcol fun c => ⟨rfl, h0 c, rfl⟩)
  · change A.pts ∪ (τ.narrowFamily w 1).feet = A.pts ∪ (τ.narrow w).feet
    exact congrArg _ (hcol fun c => ⟨rfl, h1 c, rfl⟩)

/-- Narrowing the bands moves the left ends of the intervals of the feet to the right. -/
theorem footLeft_le_narrow (τ : D.TailSystem) (c : Fin D.graph.coupons) :
    τ.footLeft c ≤ (τ.narrow w).footLeft c := by
  have h := (τ c).narrowWidth_le (w c)
  change (τ c).shift + (τ c).column - (τ c).halfWidth ≤
    (τ c).shift + (τ c).column - (τ c).narrowWidth (w c)
  linarith

/-- Narrowing the bands moves the right ends of the intervals of the feet to the left. -/
theorem footRight_narrow_le (τ : D.TailSystem) (c : Fin D.graph.coupons) :
    (τ.narrow w).footRight c ≤ τ.footRight c := by
  have h := (τ c).narrowWidth_le (w c)
  change (τ c).shift + (τ c).column + (τ c).narrowWidth (w c) ≤
    (τ c).shift + (τ c).column + (τ c).halfWidth
  linarith

/-- If the feet of a system of tails lie to the right of the points of the bottom of the diagram,
then so do the feet of the system with narrowed bands. -/
theorem IsRightFooted.narrow (h : τ.IsRightFooted) : (τ.narrow w).IsRightFooted :=
  fun a ha c => (h a ha c).trans_le (τ.footLeft_le_narrow w c)

/-- A list that holds the coupons in the order of their feet still does so when the bands are
narrowed. -/
theorem IsFootOrder.narrow {σ : List (Fin D.graph.coupons)} (h : τ.IsFootOrder σ) :
    (τ.narrow w).IsFootOrder σ :=
  ⟨h.1, h.2.imp fun {c c'} hcc' =>
    ((τ.footRight_narrow_le w c).trans_lt hcc').trans_le (τ.footLeft_le_narrow w c')⟩

/-- The cutting along a system of tails that is clear for all narrower bands, descends, has its
middle columns at the columns that the diagram prescribes and its feet to the right of the points
of the bottom of the diagram, with the blocks of the feet of the coupons in the order `σ`: a
diagram cut along the tails, over the points of the bottom of the diagram and the feet. -/
def cutting (τ : D.TailSystem) (σ : List (Fin D.graph.coupons)) (hfan : τ.IsFanClear)
    (hmono : ∀ c, (τ c).IsMonotone) (hcol : ∀ c, (τ c).column = D.tailColumn c)
    (hr : τ.IsRightFooted) (ho : τ.IsFootOrder σ) : D.Cutting where
  tails := τ
  order := σ
  bottom := τ.bottom hfan.isClear.isSeparated
  diagram := (exists_isCut_bottom hfan.isClear.isSeparated).choose
  isFanClear := hfan
  isMonotone := hmono
  column_eq := hcol
  isRightFooted := hr
  isFootOrder := ho
  isCut := (exists_isCut_bottom hfan.isClear.isSeparated).choose_spec
  colWord_bottom := τ.colWord_eq ho hr rfl

/-- The system of tails of the cutting `τ.cutting σ hfan hmono hcol hr ho` is `τ`. -/
@[simp] theorem cutting_tails (τ : D.TailSystem) (σ : List (Fin D.graph.coupons))
    (hfan : τ.IsFanClear) (hmono : ∀ c, (τ c).IsMonotone)
    (hcol : ∀ c, (τ c).column = D.tailColumn c) (hr : τ.IsRightFooted) (ho : τ.IsFootOrder σ) :
    (τ.cutting σ hfan hmono hcol hr ho).tails = τ := rfl

/-- The order of the coupons of the cutting `τ.cutting σ hfan hmono hcol hr ho` is `σ`. -/
@[simp] theorem cutting_order (τ : D.TailSystem) (σ : List (Fin D.graph.coupons))
    (hfan : τ.IsFanClear) (hmono : ∀ c, (τ c).IsMonotone)
    (hcol : ∀ c, (τ c).column = D.tailColumn c) (hr : τ.IsRightFooted) (ho : τ.IsFootOrder σ) :
    (τ.cutting σ hfan hmono hcol hr ho).order = σ := rfl

end TailSystem

namespace Cutting

open TailSystem

/-- The cutting with the bands narrowed to the half widths `w`: the same coupons in the same
order, and a diagram cut along the narrowed tails. -/
def narrow (X : D.Cutting) (w : Fin D.graph.coupons → ℝ) : D.Cutting :=
  (X.tails.narrow w).cutting X.order (X.isFanClear.narrow w)
    (fun c => (X.isMonotone c).narrow (w c)) X.column_eq (X.isRightFooted.narrow w)
    (X.isFootOrder.narrow w)

/-- The tails of the narrowed cutting `X.narrow w` are the tails of `X` with the bands narrowed to
the half widths `w`. -/
@[simp] theorem narrow_tails (X : D.Cutting) (w : Fin D.graph.coupons → ℝ) :
    (X.narrow w).tails = X.tails.narrow w := rfl

/-- Narrowing the bands of a cutting does not change the order of its coupons. -/
@[simp] theorem narrow_order (X : D.Cutting) (w : Fin D.graph.coupons → ℝ) :
    (X.narrow w).order = X.order := rfl

end Cutting

end Tails

section Value

open TangleB.RibbonCat TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Narrowing the bands of a cutting does not change its value.** -/
theorem Cutting.val_narrow (X : D.Cutting) (w : Fin D.graph.coupons → ℝ)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    (X.narrow w).val hθ p hA hB = X.val hθ p hA hB := by
  have hb : X.tails.bottom X.isClear.isSeparated = X.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, X.isCut.pts_eq])
  have h : CutsIsotopic X.tails (X.narrow w).tails X.bottom (X.narrow w).bottom :=
    (X.isFanClear.cutsIsotopic_narrow w hA hB).congr (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
      hb rfl
  exact (Cutting.val_eq_of_cutsIsotopic hθ h rfl p hA hB).symm

end Value

end Diagram

end RibbonGraphB

end

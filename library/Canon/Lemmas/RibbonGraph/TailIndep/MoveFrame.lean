/-
Narrowing the bands of a cutting before the core and the rows of one ruled tail are replaced.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut
import Canon.Lemmas.RibbonGraph.TailIndep.RuleOf

/-!
# The frame of the replacement of one ruled tail

Replacing the core and the rows of one ruled tail of a cutting of a ribbon diagram does not
change the value of the cutting. This file reduces the statement to one about systems of tails
with room around the feet of the coupon: the bands of both cuttings are narrowed to a sixteenth
of the half width of the band of the coupon, which does not change the values, and the foot of
the band of the coupon before the narrowing is the room.

* `RibbonGraphB.Diagram.Tail.narrow_rule`: narrowing the band of a tail commutes with replacing
  the core and the rows of its ruled part.
* `RibbonGraphB.Diagram.Cutting.val_eq_of_cutsSameVal_narrow`: two cuttings whose cuts along
  the narrowed tails have the same value have the same value.
* `RibbonGraphB.Diagram.Cutting.val_eq_of_update_rule_of_narrow`: the reduction.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

section Tails

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} {T : D.Tail c} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- A ruled tail with a narrowed band is ruled. -/
theorem IsRuled.narrow (h : T.IsRuled t₁ K w) (u : ℝ) : (T.narrow u).IsRuled t₁ K w :=
  ⟨h.contDiff_core, h.contDiff_row, h.neg_depth_lt, h.lt_zero, h.chart_eq⟩

/-- Narrowing the band of a tail and replacing the core and the rows of its ruled part can be
done in either order. -/
theorem narrow_rule (h : T.IsRuled t₁ K w) {K' w' : ℝ → ℝ × ℝ} (hK' : ContDiff ℝ ∞ K')
    (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + T.depth)
    (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T.halfWidth) T.halfWidth, K' z + ξ • w' z ∈ openSquare)
    (u : ℝ) {T' : D.Tail c} (e : T' = T.narrow u) (h' : T'.IsRuled t₁ K w)
    (hz₁' : z₁ < t₁ + T'.depth)
    (hsq' : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T'.halfWidth) T'.halfWidth,
      K' z + ξ • w' z ∈ openSquare) :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).narrow u =
      T'.rule h' K' w' hK' hw' hz₁' htop hm hfoot hrow hsq' := by
  subst e
  rfl

end Tail

end Tails

section Value

open TangleB.RibbonCat TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Cutting

/-- **Two cuttings with the coupons in the same order have the same value as soon as the cuts
along their tails with narrowed bands have the same value.** -/
theorem val_eq_of_cutsSameVal_narrow {X Y : D.Cutting} (hσ : X.order = Y.order)
    (u u' : Fin D.graph.coupons → ℝ) {p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)}
    (h : CutsSameVal hθ p X.order (X.tails.narrow u) (Y.tails.narrow u')
      ((X.tails.narrow u).bottom (X.isFanClear.narrow u).isClear.isSeparated)
      ((Y.tails.narrow u').bottom (Y.isFanClear.narrow u').isClear.isSeparated))
    (hA : A.IsCentred) (hB : B.IsCentred) : X.val hθ p hA hB = Y.val hθ p hA hB := by
  rw [← X.val_narrow hθ u p hA hB, ← Y.val_narrow hθ u' p hA hB]
  exact val_eq_of_cutsSameVal (X := X.narrow u) (X' := Y.narrow u') h hσ hA hB

/-- **The frame of the replacement of one ruled tail.** To show that replacing the core and
the rows of one ruled tail of a cutting does not change the value, it is enough to show that
the cuts along two clear systems of tails `τ` and `τ'` have the same value (`hcore`) when the
tails of `τ` descend, its feet lie to the right of the points of the bottom of the diagram, in
the order `σ₁ ++ c :: σ₂`, the system `τ'` is `τ` with the core and the rows of the ruled tail
of `c` replaced strictly between two heights `m' < z₀`, and the feet of `c` have room: for a
half width `r` that is at least `16` times that of the band of `c`, the block of the centre
line of the bottom face of half width `r` around the foot of the band lies to the right of the
points of the bottom and of the feet of the coupons of `σ₁`, and to the left of the feet of the
coupons of `σ₂`.

The two systems are those of the two cuttings with all bands narrowed to a sixteenth of the
half width of the band of `c`. -/
theorem val_eq_of_update_rule_of_narrow
    (hcore : ∀ {τ τ' : D.TailSystem} (hτ : τ.IsClear) (hτ' : τ'.IsClear),
      (∀ d, (τ d).IsMonotone) → τ.IsRightFooted →
      ∀ {c : Fin D.graph.coupons} {σ₁ σ₂ : List (Fin D.graph.coupons)},
      τ.IsFootOrder (σ₁ ++ c :: σ₂) → ∀ {r : ℝ}, 16 * (τ c).halfWidth ≤ r →
      (∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r) →
      (∀ c' ∈ σ₁, τ.footRight c' < (τ c).shift + (τ c).column - r) →
      (∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r < τ.footLeft c') →
      0 < (τ c).shift + (τ c).column - r → (τ c).shift + (τ c).column + r < 1 →
      ∀ {t₁ : ℝ} {K w K₁ w₁ : ℝ → ℝ × ℝ}, (τ c).IsRuled t₁ K w → ContDiff ℝ ∞ K₁ →
      ContDiff ℝ ∞ w₁ → ∀ {m' z₀ z₁ : ℝ}, 0 < m' → m' < z₀ → z₀ < z₁ →
      z₁ < t₁ + (τ c).depth → (∀ z, z ∉ Ioo m' z₀ → K₁ z = K z ∧ w₁ z = w z) →
      (∀ z ∈ Icc 0 z₁, w₁ z ≠ 0) →
      (∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
        K₁ z + ξ • w₁ z ∈ openSquare) →
      IsRuleOf τ c K w K₁ w₁ τ' →
      ∀ (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)), A.IsCentred → B.IsCentred →
        CutsSameVal hθ p (σ₁ ++ c :: σ₂) τ τ' (τ.bottom hτ.isSeparated)
          (τ'.bottom hτ'.isSeparated))
    (X Y : D.Cutting) (hσ : X.order = Y.order) (c : Fin D.graph.coupons) {t₁ : ℝ}
    {K w K₁ w₁ : ℝ → ℝ × ℝ} (h : (X.tails c).IsRuled t₁ K w) (hK₁ : ContDiff ℝ ∞ K₁)
    (hw₁ : ContDiff ℝ ∞ w₁) {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (X.tails c).depth)
    (htop : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₁ z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K₁ z = K z ∧ w₁ z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(X.tails c).halfWidth) (X.tails c).halfWidth,
      K₁ z + ξ • w₁ z ∈ openSquare)
    (hY : Y.tails = Function.update X.tails c
      ((X.tails c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop hm hfoot hrow hsq))
    {m' z₀ : ℝ} (hm' : m < m') (hz₀ : z₀ < z₁)
    (hmid : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z ∧ w₁ z = w z)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = Y.val hθ p hA hB := by
  have eYc : Y.tails c = (X.tails c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop hm hfoot hrow hsq := by
    rw [hY, Function.update_self]
  have eYne : ∀ c', c' ≠ c → Y.tails c' = X.tails c' := fun c' hne => by
    rw [hY, Function.update_of_ne hne]
  rcases le_or_gt z₀ m' with hle | hmz
  · -- nothing is replaced
    have hall : ∀ z, K₁ z = K z ∧ w₁ z = w z := fun z =>
      hmid z fun hz => absurd (hz.1.trans hz.2) (not_lt.2 hle)
    refine val_eq_of_chart_eq hθ (fun c' => ?_) hσ p hA hB
    rcases eq_or_ne c' c with rfl | hne
    · rw [eYc]
      refine ⟨?_, rfl, rfl, rfl⟩
      funext q
      exact (Tail.ruleChart_of_eq (hall _).1 (hall _).2).symm
    · rw [eYne c' hne]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hr0 : 0 < (X.tails c).halfWidth := (X.tails c).halfWidth_pos
  set u : Fin D.graph.coupons → ℝ := fun _ => (X.tails c).halfWidth / 16 with hu
  have hwc : (X.tails.narrow u c).halfWidth = (X.tails c).halfWidth / 16 :=
    (X.tails c).narrow_halfWidth (w := (X.tails c).halfWidth / 16) (by positivity)
      (by linarith)
  obtain ⟨σ₁, σ₂, hord⟩ := List.append_of_mem (X.isFootOrder.1 c)
  have hfo : (X.tails.narrow u).IsFootOrder (σ₁ ++ c :: σ₂) := hord ▸ X.isFootOrder.narrow u
  -- the narrowed system of the second cutting is that of the first with the tail replaced
  have hrule : IsRuleOf (X.tails.narrow u) c K w K₁ w₁ (Y.tails.narrow u) := by
    refine ⟨fun c' hne => ?_, ?_, ?_, ?_, ?_⟩
    · rw [narrow_apply, narrow_apply, eYne c' hne]
      exact ⟨rfl, rfl, rfl, rfl⟩
    all_goals rw [narrow_apply, narrow_apply, eYc]; rfl
  -- the room on the centre line of the bottom face
  have hpw := X.isFootOrder.2
  rw [hord, List.pairwise_append] at hpw
  have hl : ∀ c' ∈ σ₁, (X.tails.narrow u).footRight c' <
      (X.tails.narrow u c).shift + (X.tails.narrow u c).column - (X.tails c).halfWidth :=
    fun c' hc' => (X.tails.footRight_narrow_le u c').trans_lt
      (hpw.2.2 c' hc' c List.mem_cons_self)
  have hr : ∀ c' ∈ σ₂, (X.tails.narrow u c).shift + (X.tails.narrow u c).column +
      (X.tails c).halfWidth < (X.tails.narrow u).footLeft c' := fun c' hc' =>
    (List.rel_of_pairwise_cons hpw.2.1 hc').trans_le (X.tails.footLeft_le_narrow u c')
  have hsame := hcore (X.isFanClear.narrow u).isClear (Y.isFanClear.narrow u).isClear
    (fun c' => (X.isMonotone c').narrow (u c')) (X.isRightFooted.narrow u) hfo
    (r := (X.tails c).halfWidth) (by rw [hwc]; linarith) (fun a ha => X.isRightFooted a ha c)
    hl hr (X.tails c).foot_pos (X.tails c).foot_lt (h.narrow (u c)) hK₁ hw₁ (hm.trans hm')
    hmz hz₀ hz₁ hmid hrow
    (fun z hz ξ hξ => hsq z hz ξ
      ⟨by linarith [hξ.1, (X.tails c).narrow_halfWidth_le (u c)],
        by linarith [hξ.2, (X.tails c).narrow_halfWidth_le (u c)]⟩)
    hrule p hA hB
  exact val_eq_of_cutsSameVal_narrow hθ hσ u u (hord ▸ hsame) hA hB

end Cutting

end Value

end Diagram

end RibbonGraphB

end

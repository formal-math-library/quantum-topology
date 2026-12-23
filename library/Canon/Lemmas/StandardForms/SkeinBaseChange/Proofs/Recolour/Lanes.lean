/-
The lanes of the legs in boxes at the coupons.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.BoxPoints

/-!
# Lanes

A leg of a coupon has a lane in the box of the coupon: the coordinates of a tube are carried to the
place of the leg, with the height moved by `3 / 4`, upwards for a top leg and downwards for a
bottom leg. Where the legs are vertical, the lanes of different legs do not meet and a ribbon
meets a lane only along its axis, in its own lane.

## Main definitions

* `StandardForms.SkeinBaseChange.StandardBoxes.laneMap`: the coordinates of a lane.
* `StandardForms.SkeinBaseChange.StandardBoxes.laneDomain`: where a lane follows a vertical leg.

## Main results

* `StandardForms.SkeinBaseChange.StandardBoxes.laneMap_injective`: lanes do not meet.
* `StandardForms.SkeinBaseChange.StandardBoxes.eq_of_laneMap_eq_strand`: ribbons in lanes.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C} {N : Set (ℝ × ℝ × ℝ)}

/-- The width of the place of a leg. -/
def laneWidth {Γ : RibbonGraphB} (ℓ : Γ.Leg) : ℝ :=
  (listPlace (Γ.legs ℓ.coupon ℓ.top).length ℓ.idx).2.2.2

/-- Places have positive width. -/
theorem laneWidth_pos {Γ : RibbonGraphB} (ℓ : Γ.Leg) : 0 < laneWidth ℓ :=
  (app_listPlace_snd _ _ (1 / 2) (1 / 2)).2

/-- The place of a leg, in the coordinate across it. -/
theorem app_listPlace_eq_column {Γ : RibbonGraphB} (ℓ : Γ.Leg) (a v : ℝ) :
    ((listPlace (Γ.legs ℓ.coupon ℓ.top).length ℓ.idx).app (a, v + 1 / 2)).2 =
      column ℓ + laneWidth ℓ * v := by
  rw [(app_listPlace_snd _ _ a (v + 1 / 2)).1, add_sub_cancel_right]
  rfl

/-- Legs of one base with a common point of their places are equal. -/
theorem eq_of_column_eq {Γ : RibbonGraphB} {ℓ ℓ' : Γ.Leg} (hc : ℓ.coupon = ℓ'.coupon)
    (ht : ℓ.top = ℓ'.top) {v v' : ℝ} (hv : v ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (hv' : v' ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h : column ℓ + laneWidth ℓ * v = column ℓ' + laneWidth ℓ' * v') : ℓ = ℓ' ∧ v = v' := by
  obtain ⟨c, top, i⟩ := ℓ
  obtain ⟨c', top', j⟩ := ℓ'
  subst hc ht
  have hmem : ∀ {w : ℝ}, w ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → w + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · have := app_listPlace_lt hij j.isLt (1 / 2) (1 / 2) (hmem hv) (hmem hv')
    rw [app_listPlace_eq_column ⟨c, top, i⟩, app_listPlace_eq_column ⟨c, top, j⟩] at this
    exact absurd h this.ne
  · obtain rfl : i = j := Fin.ext hij
    exact ⟨rfl, mul_left_cancel₀ (laneWidth_pos _).ne' (add_left_cancel h)⟩
  · have := app_listPlace_lt hij i.isLt (1 / 2) (1 / 2) (hmem hv') (hmem hv)
    rw [app_listPlace_eq_column ⟨c, top, i⟩, app_listPlace_eq_column ⟨c, top, j⟩] at this
    exact absurd h.symm this.ne

/-- The height of a lane over the coordinates of a tube. -/
def laneHeight (top : Bool) (z : ℝ) : ℝ :=
  z + outward top * (3 / 4)

/-- The coordinates of a tube over the heights at which a lane follows a vertical leg. -/
def laneDomain (top : Bool) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ q.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    laneHeight top q.2.2 ∈ Icc (-1 : ℝ) 2 ∧
    if top then 17 / 36 < laneHeight top q.2.2 else laneHeight top q.2.2 < 5 / 18}

namespace StandardBoxes

variable (B : StandardBoxes S N)

/-- The coordinates of the lane of the leg of an end, in the box of the coupon. -/
def laneMap (b : Fin S.graph.ribbons × Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  B.box (B.leg b).coupon (1 / 2 + q.1, column (B.leg b) + laneWidth (B.leg b) * q.2.1,
    laneHeight (B.leg b).top q.2.2)

/-- The point of a lane in the coordinates of the box, as a strip. -/
theorem laneMap_eq_stripMap (b : Fin S.graph.ribbons × Bool) (prof : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    B.laneMap b (p.1 - 1 / 2, prof p.2.1 - 1 / 2, p.2.2) = B.box (B.leg b).coupon
      (stripMap prof (S.graph.legs (B.leg b).coupon (B.leg b).top).length (B.leg b).idx
        (outward (B.leg b).top * (3 / 4)) p) := by
  simp only [laneMap, stripMap, laneHeight, ← app_listPlace_eq_column _ (1 / 2 : ℝ),
    sub_add_cancel, add_sub_cancel]

/-- The coordinates in the box of the points of a lane lie in the widely collared cube. -/
theorem mem_collaredCube_of_mem_laneDomain (b : Fin S.graph.ribbons × Bool) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ laneDomain (B.leg b).top) :
    (1 / 2 + q.1, column (B.leg b) + laneWidth (B.leg b) * q.2.1,
      laneHeight (B.leg b).top q.2.2) ∈ collaredCube 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hq
  refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_, ⟨h3.1, by linarith [h3.2]⟩⟩
  rw [← app_listPlace_eq_column _ (1 / 2 : ℝ)]
  exact Ioo_subset_Icc_self
    (app_listPlace_mem _ _ _ ⟨by linarith [h2.1], by linarith [h2.2]⟩)

/-- Lanes are smooth. -/
theorem contDiff_laneMap (b : Fin S.graph.ribbons × Bool) : ContDiff ℝ ∞ (B.laneMap b) :=
  (B.isBoxes.contDiff _).comp ((contDiff_const.add contDiff_fst).prodMk
    ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
      ((contDiff_snd.comp contDiff_snd).add contDiff_const)))

/-- The velocities of a lane. -/
theorem fderiv_laneMap (b : Fin S.graph.ribbons × Bool) (q w : ℝ × ℝ × ℝ) :
    fderiv ℝ (B.laneMap b) q w = fderiv ℝ (B.box (B.leg b).coupon)
      (1 / 2 + q.1, column (B.leg b) + laneWidth (B.leg b) * q.2.1,
        laneHeight (B.leg b).top q.2.2) (w.1, laneWidth (B.leg b) * w.2.1, w.2.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (1 / 2 + q.1,
      column (B.leg b) + laneWidth (B.leg b) * q.2.1, laneHeight (B.leg b).top q.2.2)) _ q :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).const_add (1 / 2)).prodMk
      (((((hasFDerivAt_fst (𝕜 := ℝ)).comp q hasFDerivAt_snd).const_mul
        (laneWidth (B.leg b))).const_add (column (B.leg b))).prodMk
          (((hasFDerivAt_snd (𝕜 := ℝ)).comp q hasFDerivAt_snd).add_const
            (outward (B.leg b).top * (3 / 4))))
  rw [show B.laneMap b = B.box (B.leg b).coupon ∘ fun q : ℝ × ℝ × ℝ => (1 / 2 + q.1,
      column (B.leg b) + laneWidth (B.leg b) * q.2.1, laneHeight (B.leg b).top q.2.2) from rfl,
    ((B.isBoxes.differentiable _ _).hasFDerivAt.comp q h).fderiv]
  simp

/-- The axis of a lane is the vertical leg. -/
theorem laneMap_axis (b : Fin S.graph.ribbons × Bool) {z : ℝ}
    (hz : if (B.leg b).top then 17 / 36 < laneHeight (B.leg b).top z
      else laneHeight (B.leg b).top z < 5 / 18) :
    B.laneMap b (0, 0, z) = B.box (B.leg b).coupon (B.legPoint b (laneHeight (B.leg b).top z)) ∧
      (1 / 2 + (0 : ℝ), column (B.leg b) + laneWidth (B.leg b) * 0,
        laneHeight (B.leg b).top z) = B.legPoint b (laneHeight (B.leg b).top z) := by
  have h : (1 / 2 + (0 : ℝ), column (B.leg b) + laneWidth (B.leg b) * 0,
      laneHeight (B.leg b).top z) = B.legPoint b (laneHeight (B.leg b).top z) := by
    rw [legPoint, standardLeg_vertical, add_zero, mul_zero, add_zero]
    cases hb : (B.leg b).top <;> simp [hb] at hz ⊢ <;> exact hz.le
  exact ⟨congrArg (B.box _) h, h⟩

/-- **Lanes do not meet.** -/
theorem laneMap_injective {b b' : Fin S.graph.ribbons × Bool} {q q' : ℝ × ℝ × ℝ}
    (hq : q ∈ laneDomain (B.leg b).top) (hq' : q' ∈ laneDomain (B.leg b').top)
    (h : B.laneMap b q = B.laneMap b' q') : b = b' ∧ q = q' := by
  have hc : (B.leg b).coupon = (B.leg b').coupon := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint_range hne) (show B.laneMap b q ∈ _ from mem_range_self _)
      (by rw [h]; exact mem_range_self _)
  unfold laneMap at h
  rw [hc] at h
  obtain ⟨h1, h2, h3⟩ : 1 / 2 + q.1 = 1 / 2 + q'.1 ∧
      column (B.leg b) + laneWidth (B.leg b) * q.2.1 =
        column (B.leg b') + laneWidth (B.leg b') * q'.2.1 ∧
      laneHeight (B.leg b).top q.2.2 = laneHeight (B.leg b').top q'.2.2 := by
    simpa using B.injective _ h
  have ht : (B.leg b).top = (B.leg b').top := by
    have e1 := hq.2.2.2
    have e2 := hq'.2.2.2
    rw [h3] at e1
    cases hb : (B.leg b).top <;> cases hb' : (B.leg b').top <;> simp [hb, hb'] at e1 e2 ⊢ <;>
      linarith
  obtain ⟨hℓ, hv⟩ := eq_of_column_eq hc ht hq.2.1 hq'.2.1 h2
  refine ⟨by rw [← B.legEnd_leg b, ← B.legEnd_leg b', hℓ], Prod.ext (add_left_cancel h1)
    (Prod.ext hv ?_)⟩
  rw [laneHeight, laneHeight, ← ht] at h3
  exact add_right_cancel h3

/-- **Ribbons in lanes.** A ribbon meets a lane only along its axis, in its own lane. -/
theorem eq_of_laneMap_eq_strand {b : Fin S.graph.ribbons × Bool} {r : Fin S.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ laneDomain (B.leg b).top)
    (h : B.laneMap b q = S.strand r s) :
    r = b.1 ∧ q.1 = 0 ∧ q.2.1 = 0 ∧ s ∈ uIcc (level b.2) (B.last b) ∧
      B.height b s = laneHeight (B.leg b).top q.2.2 := by
  obtain ⟨e, hc, hse, hp⟩ :=
    B.exists_height_of_mem hs (B.mem_collaredCube_of_mem_laneDomain b hq) h.symm
  obtain ⟨h1, h2, h3⟩ : 1 / 2 + q.1 = 1 / 2 ∧
      column (B.leg b) + laneWidth (B.leg b) * q.2.1 =
        standardLeg (B.leg (r, e)).top (column (B.leg (r, e))) (B.height (r, e) s) ∧
      laneHeight (B.leg b).top q.2.2 = B.height (r, e) s := by
    simpa [legPoint] using hp
  have ht : (B.leg b).top = (B.leg (r, e)).top := by
    have e1 := hq.2.2.2
    have e2 := (B.height_mem (b := (r, e)) hse).1
    rw [h3] at e1
    cases hb : (B.leg b).top <;> cases hb' : (B.leg (r, e)).top <;>
      simp [hb, hb', legStart, outward] at e1 e2 ⊢ <;> linarith
  rw [standardLeg_vertical, ← add_zero (column (B.leg (r, e))),
    ← mul_zero (laneWidth (B.leg (r, e)))] at h2
  · obtain ⟨hℓ, hv⟩ := eq_of_column_eq hc.symm ht hq.2.1 (by norm_num) h2
    obtain rfl : b = (r, e) := by rw [← B.legEnd_leg b, ← B.legEnd_leg (r, e), hℓ]
    exact ⟨rfl, by linarith, hv, hse, h3.symm⟩
  · have e1 := hq.2.2.2
    rw [h3, ht] at e1
    cases hb : (B.leg (r, e)).top <;> simp [hb] at e1 ⊢ <;> exact e1.le

end StandardBoxes

end StandardForms.SkeinBaseChange

end

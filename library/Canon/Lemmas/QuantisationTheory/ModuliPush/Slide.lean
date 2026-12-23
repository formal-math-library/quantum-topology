/-
A slide of a point across the axis of the plane, and its implant in a space.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.UnitInterval

/-!
# Sliding a point across a line

The slide at time `t` moves the point `(0, -1)` of the plane vertically to `(0, 2 t - 1)` and
fixes every point at distance at least `3` from `(0, -1)`.  The slides are homeomorphisms and keep
the vertical lines.  Through an open embedding of the plane they act on a Hausdorff space, fixing
the points off the image of the closed ball.

## Main results

* `QuantisationTheory.ModuliPush.slide`, `QuantisationTheory.ModuliPush.slide_foot`.
* `QuantisationTheory.ModuliPush.fst_symm_slide`, `snd_symm_slide_lt`: the preimage of the axis under
  the last slide is a graph over it which passes below `(0, -1)`.
* `QuantisationTheory.ModuliPush.implant`, `continuous_implant`: the action through an embedding.
-/

open Set Metric Topology
open scoped unitInterval NNReal

noncomputable section

namespace QuantisationTheory.ModuliPush

/-- The point that is slid. -/
def foot : ℝ × ℝ := (0, -1)

/-- The point to which the last slide moves it. -/
def head : ℝ × ℝ := (0, 1)

/-- The height of the slide over a point. -/
def bump (v : ℝ × ℝ) : ℝ :=
  max 0 (1 - dist v foot / 3)

theorem bump_of_le {v : ℝ × ℝ} (h : 3 ≤ dist v foot) : bump v = 0 :=
  max_eq_left (by linarith)

theorem abs_bump_sub_le (v w : ℝ × ℝ) : |bump v - bump w| ≤ ‖v - w‖ / 3 := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have h := abs_dist_sub_le v w foot
  rw [dist_eq_norm v w] at h
  calc |1 - dist v foot / 3 - (1 - dist w foot / 3)| = |dist v foot - dist w foot| / 3 := by
        rw [← abs_of_pos (show (0 : ℝ) < 3 by norm_num), ← abs_div, ← abs_neg]
        congr 1
        rw [abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
        ring
    _ ≤ ‖v - w‖ / 3 := by gcongr

/-- The slide at time `t`, as a map. -/
def slideFun (t : I) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1, v.2 + 2 * t * bump v)

theorem approximatesLinearOn_slideFun (t : I) :
    ApproximatesLinearOn (slideFun t)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)) univ (2 / 3) := by
  intro v _ w _
  have e : slideFun t v - slideFun t w - (v - w) = (0, 2 * t * (bump v - bump w)) :=
    Prod.ext (by simp [slideFun]) (by simp [slideFun]; ring)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, e, Prod.norm_def,
    norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by linarith [t.2.1] : (0 : ℝ) ≤ 2 * t)]
  push_cast
  nlinarith [abs_bump_sub_le v w, t.2.1, t.2.2, norm_nonneg (v - w), abs_nonneg (bump v - bump w)]

/-- The slide at time `t`. -/
def slide (t : I) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (approximatesLinearOn_slideFun t).toHomeomorph _ <| Or.inr <| by
    have h : ‖((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖₊ = 1 :=
      ContinuousLinearMap.nnnorm_id
    rw [h, inv_one, div_lt_one₀] <;> norm_num

theorem slide_apply (t : I) (v : ℝ × ℝ) : slide t v = (v.1, v.2 + 2 * t * bump v) := rfl

theorem slide_zero : slide 0 = 1 :=
  Homeomorph.ext fun v => by simp [slide_apply]

theorem slide_foot (t : I) : slide t foot = (0, 2 * (t : ℝ) - 1) := by
  simp [slide_apply, bump, foot]
  ring

theorem slide_one_foot : slide 1 foot = head := by
  rw [slide_foot]
  norm_num [head]

theorem slide_of_le (t : I) {v : ℝ × ℝ} (h : 3 ≤ dist v foot) : slide t v = v := by
  simp [slide_apply, bump_of_le h]

theorem continuous_slide : Continuous fun x : I × (ℝ × ℝ) => slide x.1 x.2 := by
  simp only [slide_apply, bump]
  fun_prop

theorem fst_symm_slide (t : I) (v : ℝ × ℝ) : ((slide t).symm v).1 = v.1 := by
  conv_rhs => rw [← (slide t).apply_symm_apply v, slide_apply]

/-- The preimage of the origin lies below the foot. -/
theorem snd_symm_slide_lt : ((slide 1).symm (0, 0)).2 < -1 := by
  set v := (slide 1).symm (0, 0) with hv
  have h1 : v.1 = 0 := fst_symm_slide _ _
  have h2 : v.2 + 2 * bump v = 0 := by
    have := congrArg Prod.snd ((slide 1).apply_symm_apply (0, 0))
    rw [← hv, slide_apply] at this
    simpa using this
  by_contra h
  push Not at h
  have hd : dist v foot = v.2 + 1 := by
    rw [Prod.dist_eq, h1]
    simp [foot, Real.dist_eq, abs_of_nonneg (show (0 : ℝ) ≤ v.2 + 1 by linarith),
      show (0 : ℝ) ≤ v.2 + 1 by linarith]
  rcases le_or_gt (v.2 + 1) 3 with h3 | h3
  · rw [bump, hd, max_eq_right (by linarith)] at h2
    linarith
  · rw [bump_of_le (by linarith [hd])] at h2
    linarith

variable {X : Type*} [TopologicalSpace X] {ψ : ℝ × ℝ → X}

/-- A map of the plane, carried to `X` along `ψ` and continued by the identity. -/
def implant (ψ : ℝ × ℝ → X) (h : ℝ × ℝ → ℝ × ℝ) : X → X :=
  Function.extend ψ (ψ ∘ h) id

omit [TopologicalSpace X] in
theorem implant_apply (hψ : Function.Injective ψ) (h : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) :
    implant ψ h (ψ v) = ψ (h v) :=
  hψ.extend_apply _ _ v

omit [TopologicalSpace X] in
theorem implant_eq_self (hψ : Function.Injective ψ) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ∀ v, 3 ≤ dist v foot → h v = v) {x : X} (hx : x ∉ ψ '' closedBall foot 3) :
    implant ψ h x = x := by
  by_cases hr : ∃ v, ψ v = x
  · obtain ⟨v, rfl⟩ := hr
    rw [implant_apply hψ, hh v (le_of_lt ?_)]
    exact not_le.1 fun hv => hx ⟨v, mem_closedBall.2 hv, rfl⟩
  · exact Function.extend_apply' _ _ _ hr

/-- A continuous family of maps of the plane fixed off the ball gives a continuous family. -/
theorem continuous_implant [T2Space X] (hψ : IsOpenEmbedding ψ) {Z : Type*} [TopologicalSpace Z]
    {h : Z → ℝ × ℝ → ℝ × ℝ} (hc : Continuous fun x : Z × (ℝ × ℝ) => h x.1 x.2)
    (hh : ∀ z v, 3 ≤ dist v foot → h z v = v) :
    Continuous fun x : Z × X => implant ψ (h x.1) x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, x⟩
  by_cases hx : x ∈ ψ '' closedBall foot 3
  · obtain ⟨v, -, rfl⟩ := hx
    have ho : IsOpenEmbedding (Prod.map id ψ : Z × (ℝ × ℝ) → Z × X) :=
      IsOpenEmbedding.id.prodMap hψ
    refine (ho.continuousAt_iff (x := (z, v))).1 ?_
    have e : (fun x : Z × X => implant ψ (h x.1) x.2) ∘ Prod.map id ψ =
        fun x => ψ (h x.1 x.2) := funext fun x => implant_apply hψ.injective _ _
    rw [e]
    exact (hψ.continuous.comp hc).continuousAt
  · have hK : IsClosed (ψ '' closedBall foot 3) :=
      ((isCompact_closedBall _ _).image hψ.continuous).isClosed
    refine (continuous_snd.continuousAt (x := (z, x))).congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds (x := (z, x)) hx]
      with y hy
    exact (implant_eq_self hψ.injective (hh y.1) hy).symm

theorem slide_symm_of_le (t : I) {v : ℝ × ℝ} (h : 3 ≤ dist v foot) : (slide t).symm v = v :=
  (slide t).injective (by rw [Homeomorph.apply_symm_apply, slide_of_le t h])

omit [TopologicalSpace X] in
/-- A point off the range of `ψ` is off the image of the ball. -/
theorem notMem_image_ball {x : X} (hx : x ∉ range ψ) : x ∉ ψ '' closedBall foot 3 :=
  fun h => hx (image_subset_range _ _ h)

/-- The slide at time `t`, acting on `X` through the open embedding `ψ`. -/
def slideOn [T2Space X] (hψ : IsOpenEmbedding ψ) (t : I) : X ≃ₜ X where
  toFun := implant ψ (slide t)
  invFun := implant ψ (slide t).symm
  left_inv x := by
    by_cases hx : x ∈ range ψ
    · obtain ⟨v, rfl⟩ := hx
      rw [implant_apply hψ.injective, implant_apply hψ.injective, Homeomorph.symm_apply_apply]
    · rw [implant_eq_self hψ.injective (fun v => slide_of_le t) (notMem_image_ball hx),
        implant_eq_self hψ.injective (fun v => slide_symm_of_le t) (notMem_image_ball hx)]
  right_inv x := by
    by_cases hx : x ∈ range ψ
    · obtain ⟨v, rfl⟩ := hx
      rw [implant_apply hψ.injective, implant_apply hψ.injective, Homeomorph.apply_symm_apply]
    · rw [implant_eq_self hψ.injective (fun _ => slide_symm_of_le t) (notMem_image_ball hx),
        implant_eq_self hψ.injective (fun v => slide_of_le t) (notMem_image_ball hx)]
  continuous_toFun :=
    (continuous_implant hψ (h := fun _ : Unit => slide t) ((slide t).continuous.comp continuous_snd)
      fun _ _ => slide_of_le t).comp (continuous_const.prodMk continuous_id (f := fun _ => ()))
  continuous_invFun :=
    (continuous_implant hψ (h := fun _ : Unit => (slide t).symm)
      ((slide t).symm.continuous.comp continuous_snd) fun _ _ => slide_symm_of_le t).comp
        (continuous_const.prodMk continuous_id (f := fun _ => ()))

theorem slideOn_apply [T2Space X] (hψ : IsOpenEmbedding ψ) (t : I) (v : ℝ × ℝ) :
    slideOn hψ t (ψ v) = ψ (slide t v) :=
  implant_apply hψ.injective _ v

theorem slideOn_symm_apply [T2Space X] (hψ : IsOpenEmbedding ψ) (t : I) (v : ℝ × ℝ) :
    (slideOn hψ t).symm (ψ v) = ψ ((slide t).symm v) :=
  implant_apply hψ.injective _ v

theorem slideOn_symm_of_notMem [T2Space X] (hψ : IsOpenEmbedding ψ) (t : I) {x : X}
    (hx : x ∉ ψ '' closedBall foot 3) : (slideOn hψ t).symm x = x :=
  implant_eq_self hψ.injective (fun _ => slide_symm_of_le t) hx

theorem slideOn_zero [T2Space X] (hψ : IsOpenEmbedding ψ) : slideOn hψ 0 = 1 := by
  ext x
  by_cases hx : x ∈ range ψ
  · obtain ⟨v, rfl⟩ := hx
    rw [slideOn_apply, slide_zero]
    rfl
  · exact implant_eq_self hψ.injective (fun v => slide_of_le 0) (notMem_image_ball hx)

theorem continuous_slideOn [T2Space X] (hψ : IsOpenEmbedding ψ) :
    Continuous fun x : I × X => slideOn hψ x.1 x.2 :=
  continuous_implant hψ continuous_slide fun t _ => slide_of_le t

end QuantisationTheory.ModuliPush

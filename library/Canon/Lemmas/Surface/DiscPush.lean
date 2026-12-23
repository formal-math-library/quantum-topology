/-
The radial push of a surface along a disc.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# The radial push along a disc

Let `D` be an injective map of the plane into `N`.  The push moves the points `D v` with `‖v‖ < 2`
along their rays out to the circle of radius `2` and fixes all other points; it keeps the closed
unit disc out of the image, and for an open embedding into a Hausdorff space it is continuous off
that disc.

## Main definitions and results

* `Surface.radialPush`, `Surface.discPush`: the radial push of the plane, and the push of `N`
  along `D`.
* `Surface.continuousOn_discPush`: the push is continuous off the closed unit disc.
-/

open Set Metric Topology

namespace Surface

/-- The radial push of the plane at time `s`: the point `v` is multiplied by
`(1 - s) + s * max 2 ‖v‖ / ‖v‖`.  At time `0` this is the identity, at time `1` the points of norm
less than `2` have been pushed out to the circle of radius `2`, and the points of norm at least
`2` do not move. -/
noncomputable def radialPush (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 - s) + s * (max 2 ‖v‖ / ‖v‖)) • v

/-- At time `0` the radial push is the identity. -/
theorem radialPush_zero (v : EuclideanSpace ℝ (Fin 2)) : radialPush 0 v = v := by
  simp [radialPush]

/-- The radial push fixes the points of norm at least `2`. -/
theorem radialPush_of_two_le {v : EuclideanSpace ℝ (Fin 2)} (hv : 2 ≤ ‖v‖) (s : ℝ) :
    radialPush s v = v := by
  have hv0 : ‖v‖ ≠ 0 := by linarith
  rw [radialPush, max_eq_right hv, div_self hv0, mul_one, sub_add_cancel, one_smul]

/-- The radial push does not decrease the norm. -/
theorem norm_le_norm_radialPush {s : ℝ} (hs0 : 0 ≤ s) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) : ‖v‖ ≤ ‖radialPush s v‖ := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : 1 ≤ max 2 ‖v‖ / ‖v‖ := by
    rw [le_div_iff₀ hv0, one_mul]
    exact le_max_right _ _
  have h2 : 1 ≤ (1 - s) + s * (max 2 ‖v‖ / ‖v‖) := by nlinarith
  rw [radialPush, norm_smul, Real.norm_eq_abs]
  calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
    _ ≤ |(1 - s) + s * (max 2 ‖v‖ / ‖v‖)| * ‖v‖ :=
      mul_le_mul_of_nonneg_right (h2.trans (le_abs_self _)) hv0.le

/-- At time `1` the radial push has moved every point to norm at least `2`. -/
theorem two_le_norm_radialPush_one {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    2 ≤ ‖radialPush 1 v‖ := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hm : 0 < max 2 ‖v‖ := lt_max_of_lt_left two_pos
  rw [radialPush, norm_smul, Real.norm_eq_abs, sub_self, zero_add, one_mul,
    abs_of_pos (div_pos hm hv0), div_mul_cancel₀ _ hv0.ne']
  exact le_max_left _ _

/-- The radial push is continuous in the time and the point, off the origin. -/
theorem continuousOn_radialPush :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => radialPush q.1 q.2) {q | q.2 ≠ 0} := by
  unfold radialPush
  refine ContinuousOn.smul (ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => norm_ne_zero_iff.2 hq)))
    (by fun_prop)

variable {N : Type*} {D : EuclideanSpace ℝ (Fin 2) → N}

open Classical in
/-- The radial push carried to a space `N` by a map `D` of the plane into `N`: the point `D v`
is moved to `D (radialPush s v)`, and the points off the image of `D` do not move. -/
noncomputable def discPush (D : EuclideanSpace ℝ (Fin 2) → N) (s : ℝ) (x : N) : N :=
  if x ∈ range D then D (radialPush s (Function.invFun D x)) else x

/-- The push of a point of the image of an injective map `D`. -/
theorem discPush_apply (hD : Function.Injective D) (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    discPush D s (D v) = D (radialPush s v) := by
  rw [discPush, if_pos (mem_range_self v), Function.leftInverse_invFun hD v]

/-- The push does not move the points off the image of `D`. -/
theorem discPush_of_notMem {x : N} (hx : x ∉ range D) (s : ℝ) : discPush D s x = x := by
  rw [discPush, if_neg hx]

/-- At time `0` the push is the identity. -/
theorem discPush_zero (hD : Function.Injective D) (x : N) : discPush D 0 x = x := by
  by_cases hx : x ∈ range D
  · obtain ⟨v, rfl⟩ := hx
    rw [discPush_apply hD, radialPush_zero]
  · exact discPush_of_notMem hx 0

/-- The push does not move the points off the image of the open disc of radius `2`. -/
theorem discPush_of_notMem_image_ball (hD : Function.Injective D) {x : N}
    (hx : x ∉ D '' ball 0 2) (s : ℝ) : discPush D s x = x := by
  by_cases hx' : x ∈ range D
  · obtain ⟨v, rfl⟩ := hx'
    have hv : 2 ≤ ‖v‖ := by
      by_contra hv
      exact hx ⟨v, mem_ball_zero_iff.2 (not_le.1 hv), rfl⟩
    rw [discPush_apply hD, radialPush_of_two_le hv]
  · exact discPush_of_notMem hx' s

/-- The push keeps the points off the image of the closed unit disc off it. -/
theorem discPush_notMem_image_closedBall (hD : Function.Injective D) {s : ℝ} (hs0 : 0 ≤ s)
    {x : N} (hx : x ∉ D '' closedBall 0 1) : discPush D s x ∉ D '' closedBall 0 1 := by
  by_cases hx' : x ∈ range D
  · obtain ⟨v, rfl⟩ := hx'
    have hv : 1 < ‖v‖ := by
      by_contra hv
      exact hx ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 hv), rfl⟩
    have hv0 : v ≠ 0 := fun h => by
      rw [h, norm_zero] at hv
      linarith
    rw [discPush_apply hD]
    rintro ⟨w, hw, hwv⟩
    rw [hD hwv] at hw
    linarith [norm_le_norm_radialPush hs0 hv0, mem_closedBall_zero_iff.1 hw]
  · rwa [discPush_of_notMem hx' s]

/-- At time `1` the push has moved the points off the image of the closed unit disc off the image
of the open disc of radius `2`. -/
theorem discPush_one_notMem_image_ball (hD : Function.Injective D) {x : N}
    (hx : x ∉ D '' closedBall 0 1) : discPush D 1 x ∉ D '' ball 0 2 := by
  by_cases hx' : x ∈ range D
  · obtain ⟨v, rfl⟩ := hx'
    have hv0 : v ≠ 0 := fun h => hx ⟨v, by simp [h], rfl⟩
    rw [discPush_apply hD]
    rintro ⟨w, hw, hwv⟩
    rw [hD hwv] at hw
    linarith [two_le_norm_radialPush_one hv0, mem_ball_zero_iff.1 hw]
  · rw [discPush_of_notMem hx' 1]
    exact fun h => hx' (image_subset_range _ _ h)

/-- The push along an open embedding `D` of the plane into a Hausdorff space is continuous in
the time and the point, off the image of the closed unit disc. -/
theorem continuousOn_discPush [TopologicalSpace N] [T2Space N] (hD : IsOpenEmbedding D) :
    ContinuousOn (fun q : ℝ × N => discPush D q.1 q.2) {q | q.2 ∉ D '' closedBall 0 1} := by
  have hinj := hD.injective
  have hinv : ContinuousOn (Function.invFun D) (range D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (range D).domRestrict (Function.invFun D) =
        fun x => hD.isEmbedding.toHomeomorph.symm x := by
      funext x
      obtain ⟨v, hv⟩ := x.2
      have hx : x = hD.isEmbedding.toHomeomorph v := Subtype.ext hv.symm
      rw [hx, Homeomorph.symm_apply_apply]
      exact Function.leftInverse_invFun hinj v
    rw [h]
    exact hD.isEmbedding.toHomeomorph.symm.continuous
  have hcl : IsClosed (D '' closedBall 0 2) :=
    ((isCompact_closedBall 0 2).image hD.continuous).isClosed
  refine continuousOn_of_locally_continuousOn fun q hq => ?_
  by_cases hq' : q.2 ∈ range D
  · refine ⟨univ ×ˢ range D, isOpen_univ.prod hD.isOpen_range, ⟨mem_univ _, hq'⟩, ?_⟩
    have h1 : ContinuousOn (fun q : ℝ × N => (q.1, Function.invFun D q.2))
        ({q | q.2 ∉ D '' closedBall 0 1} ∩ univ ×ˢ range D) :=
      continuousOn_fst.prodMk (hinv.comp continuousOn_snd fun q hq => hq.2.2)
    have h2 : ContinuousOn (fun q : ℝ × N => D (radialPush q.1 (Function.invFun D q.2)))
        ({q | q.2 ∉ D '' closedBall 0 1} ∩ univ ×ˢ range D) := by
      refine hD.continuous.comp_continuousOn (continuousOn_radialPush.comp h1 ?_)
      rintro ⟨s, x⟩ ⟨hx, -, v, rfl⟩
      change Function.invFun D (D v) ≠ 0
      rw [Function.leftInverse_invFun hinj v]
      exact fun h => hx ⟨v, by simp [h], rfl⟩
    refine h2.congr ?_
    rintro ⟨s, x⟩ ⟨-, -, hx⟩
    exact if_pos hx
  · refine ⟨univ ×ˢ (D '' closedBall 0 2)ᶜ, isOpen_univ.prod hcl.isOpen_compl,
      ⟨mem_univ _, fun h => hq' (image_subset_range _ _ h)⟩, ?_⟩
    refine continuousOn_snd.congr ?_
    rintro ⟨s, x⟩ ⟨-, -, hx⟩
    exact discPush_of_notMem_image_ball hinj
      (fun h => hx (image_mono ball_subset_closedBall h)) s

end Surface

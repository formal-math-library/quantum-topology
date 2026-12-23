/-
Two lines cut at their origins and reconnected crosswise: the pieces of a surgery along a framed
zero-sphere.
-/
import Canon.Manifold.FramedSphere
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Two lines reconnected

Let `L = ℝ¹ ⊔ ℝ¹` be two lines, each with its standard orientation.  The map
`Manifold.twoLinesFrame : S⁰ × ℝ¹ → L`, which carries `(1, y)` to the point `-y` of the first line
and `(-1, y)` to the point `y` of the second line, is an orientation-reversing diffeomorphism, so
that its restriction to `S⁰ × D¹` is a framed `0`-sphere in `L`, with one foot on each line
(`Manifold.FramedSphere.exists_embedding_two_lines`).

Surgery along it cuts both lines at the origin and reconnects the four rays crosswise; the result
is again two lines.  The file provides the two maps that exhibit this:

* `Manifold.twoLinesHandle : ℝ¹ × S⁰ → L`, the handle, which is `twoLinesFrame` with the factors
  exchanged;
* `Manifold.twoLinesCut : L → L`, which away from the two origins keeps the negative rays and
  exchanges the positive rays of the two lines.
-/

open scoped Manifold Topology ContDiff
open Module Metric Set

noncomputable section

namespace Manifold

/-! ### The zero-sphere -/

/-- Two points of the zero-sphere with the same coordinate are equal. -/
theorem sphere_zero_ext {x y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (h : (x : EuclideanSpace ℝ (Fin 1)) 0 = (y : EuclideanSpace ℝ (Fin 1)) 0) : x = y :=
  Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; exact h)

/-- The coordinate of a point of the zero-sphere is positive or negative. -/
theorem coe_sphere_zero_apply_pos_or_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    0 < (x : EuclideanSpace ℝ (Fin 1)) 0 ∨ (x : EuclideanSpace ℝ (Fin 1)) 0 < 0 := by
  rcases coe_sphere_zero_apply_eq_one_or x with h | h <;> rw [h] <;> norm_num

/-- The point `1` of the zero-sphere. -/
def sphereZeroPos : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The point `-1` of the zero-sphere. -/
def sphereZeroNeg : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 (-1), by simp⟩

/-- The coordinate of the point `sphereZeroPos` of the zero-sphere is `1`. -/
@[simp]
theorem coe_sphereZeroPos_apply : (sphereZeroPos : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
  simp [sphereZeroPos]

/-- The coordinate of the point `sphereZeroNeg` of the zero-sphere is `-1`. -/
@[simp]
theorem coe_sphereZeroNeg_apply : (sphereZeroNeg : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  simp [sphereZeroNeg]

/-- The coordinate of the first factor is continuous on `S⁰ × X`. -/
theorem continuous_coe_sphere_zero_apply_fst {X : Type*} [TopologicalSpace X] :
    Continuous (fun q : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × X =>
      (q.1 : EuclideanSpace ℝ (Fin 1)) 0) :=
  (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
    (continuous_subtype_val.comp continuous_fst)

/-! ### The frame -/

/-- The map `S⁰ × ℝ¹ → ℝ¹ ⊔ ℝ¹` carrying `(1, y)` to the point `-y` of the first line and
`(-1, y)` to the point `y` of the second line. -/
def twoLinesFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) :=
  if 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0 then Sum.inl (-p.2) else Sum.inr p.2

/-- On the sheet `x = 1` the frame is `y ↦ -y` into the first line. -/
theorem twoLinesFrame_of_pos
    {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)}
    (hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) : twoLinesFrame p = Sum.inl (-p.2) :=
  if_pos hp

/-- On the sheet `x = -1` the frame is `y ↦ y` into the second line. -/
theorem twoLinesFrame_of_neg
    {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)}
    (hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0) : twoLinesFrame p = Sum.inr p.2 :=
  if_neg (not_lt.2 hp.le)

/-- Near a point of the sheet `x = 1` the frame is the map `(x, y) ↦ x • -y` followed by the
inclusion of the first line. -/
theorem twoLinesFrame_eventuallyEq_of_pos
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1))
    (hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) :
    (fun q => Sum.inl (zeroSphereScale (-1) 0 q)) =ᶠ[𝓝 p] twoLinesFrame := by
  filter_upwards [(isOpen_lt continuous_const continuous_coe_sphere_zero_apply_fst).mem_nhds hp]
    with q hq
  rcases coe_sphere_zero_apply_eq_one_or q.1 with h | h
  · simp [twoLinesFrame_of_pos hq, zeroSphereScale_apply, h]
  · rw [h] at hq
    norm_num at hq

/-- Near a point of the sheet `x = -1` the frame is the map `(x, y) ↦ x • -y` followed by the
inclusion of the second line. -/
theorem twoLinesFrame_eventuallyEq_of_neg
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1))
    (hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    (fun q => Sum.inr (zeroSphereScale (-1) 0 q)) =ᶠ[𝓝 p] twoLinesFrame := by
  filter_upwards [(isOpen_lt continuous_coe_sphere_zero_apply_fst continuous_const).mem_nhds hp]
    with q hq
  rcases coe_sphere_zero_apply_eq_one_or q.1 with h | h
  · rw [h] at hq
    norm_num at hq
  · simp [twoLinesFrame_of_neg hq, zeroSphereScale_apply, h]

/-- The frame is smooth. -/
theorem contMDiff_twoLinesFrame :
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ twoLinesFrame := by
  intro p
  rcases coe_sphere_zero_apply_pos_or_neg p.1 with hp | hp
  · exact ((ContMDiff.inl.comp (contMDiff_zeroSphereScale (-1) 0)) p).congr_of_eventuallyEq
      (twoLinesFrame_eventuallyEq_of_pos p hp).symm
  · exact ((ContMDiff.inr.comp (contMDiff_zeroSphereScale (-1) 0)) p).congr_of_eventuallyEq
      (twoLinesFrame_eventuallyEq_of_neg p hp).symm

/-- The frame reverses orientation at every point. -/
theorem Orientation.preservesAt_neg_twoLinesFrame
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)) :
    ((sphereOrientation 0).prod (Orientation.euclidean 1)).PreservesAt
      (-((Orientation.euclidean 1).sum (Orientation.euclidean 1))) twoLinesFrame p := by
  have hZ := Orientation.preservesAt_neg_zeroSphereScale_of_neg (a := -1) (by norm_num) 0 p
  rw [Orientation.neg_sum]
  rcases coe_sphere_zero_apply_pos_or_neg p.1 with hp | hp
  · exact ((Orientation.preservesAt_inl_comp_iff _ _ _ _ p).2 hZ).congr_of_eventuallyEq
      (twoLinesFrame_eventuallyEq_of_pos p hp)
  · exact ((Orientation.preservesAt_inr_comp_iff _ _ _ _ p).2 hZ).congr_of_eventuallyEq
      (twoLinesFrame_eventuallyEq_of_neg p hp)

/-- The frame is injective. -/
theorem twoLinesFrame_injective : Function.Injective twoLinesFrame := by
  intro p q h
  rcases coe_sphere_zero_apply_eq_one_or p.1 with hp | hp <;>
    rcases coe_sphere_zero_apply_eq_one_or q.1 with hq | hq
  · rw [twoLinesFrame_of_pos (by rw [hp]; norm_num), twoLinesFrame_of_pos (by rw [hq]; norm_num)]
      at h
    exact Prod.ext (sphere_zero_ext (hp.trans hq.symm)) (neg_injective (Sum.inl_injective h))
  · rw [twoLinesFrame_of_pos (by rw [hp]; norm_num), twoLinesFrame_of_neg (by rw [hq]; norm_num)]
      at h
    exact absurd h Sum.inl_ne_inr
  · rw [twoLinesFrame_of_neg (by rw [hp]; norm_num), twoLinesFrame_of_pos (by rw [hq]; norm_num)]
      at h
    exact absurd h Sum.inr_ne_inl
  · rw [twoLinesFrame_of_neg (by rw [hp]; norm_num), twoLinesFrame_of_neg (by rw [hq]; norm_num)]
      at h
    exact Prod.ext (sphere_zero_ext (hp.trans hq.symm)) (Sum.inr_injective h)

/-- The restriction of the frame to `S⁰ × D¹` is a framed `0`-sphere in the two lines: the
interval `[-1, 1]` of the first line, reversed, and the interval `[-1, 1]` of the second line. -/
theorem FramedSphere.exists_embedding_two_lines :
    ∃ S : FramedSphere.Embedding ((Orientation.euclidean 1).sum (Orientation.euclidean 1)) 0 1,
      ∀ p, S.toFun p = twoLinesFrame (p.1, p.2) :=
  ⟨{ toFun := fun p => twoLinesFrame (p.1, p.2)
     injective' := fun p q h => by
       have h' := twoLinesFrame_injective h
       exact Prod.ext (Prod.mk.inj h').1 (Subtype.ext (Prod.mk.inj h').2)
     exists_extension' := ⟨twoLinesFrame, contMDiff_twoLinesFrame, fun _ => rfl,
       fun _ => Orientation.preservesAt_neg_twoLinesFrame _⟩ }, fun _ => rfl⟩

/-! ### The coordinate -/

/-- The coordinate of a point of the two lines `ℝ¹ ⊔ ℝ¹`. -/
def twoLinesCoord : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) → ℝ :=
  Sum.elim (fun t => t 0) (fun t => t 0)

/-- The coordinate is continuous on the two lines. -/
theorem continuous_twoLinesCoord : Continuous twoLinesCoord :=
  Continuous.sumElim (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous

/-- Exchanging the two lines does not change the coordinate. -/
theorem twoLinesCoord_swap (z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)) :
    twoLinesCoord z.swap = twoLinesCoord z := by
  cases z <;> rfl

/-- The frame carries the two points `(±1, 0)` to the origins of the two lines, which are the
points of coordinate zero. -/
theorem range_twoLinesFrame_zero :
    range (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 => twoLinesFrame (u, 0)) =
      {z | twoLinesCoord z = 0} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    rcases coe_sphere_zero_apply_pos_or_neg u with h | h
    · simp [twoLinesFrame_of_pos (p := (u, (0 : EuclideanSpace ℝ (Fin 1)))) h, twoLinesCoord]
    · simp [twoLinesFrame_of_neg (p := (u, (0 : EuclideanSpace ℝ (Fin 1)))) h, twoLinesCoord]
  · intro hz
    rcases z with t | t
    · refine ⟨sphereZeroPos, ?_⟩
      have ht : t = 0 := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        exact hz
      change twoLinesFrame (sphereZeroPos, (0 : EuclideanSpace ℝ (Fin 1))) = Sum.inl t
      rw [twoLinesFrame_of_pos (by simp), ht, neg_zero]
    · refine ⟨sphereZeroNeg, ?_⟩
      have ht : t = 0 := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        exact hz
      change twoLinesFrame (sphereZeroNeg, (0 : EuclideanSpace ℝ (Fin 1))) = Sum.inr t
      rw [twoLinesFrame_of_neg (by simp), ht]

/-! ### The handle -/

/-- The handle `ℝ¹ × S⁰ → ℝ¹ ⊔ ℝ¹`: the frame with its two factors exchanged.  It carries
`(x, 1)` to the point `-x` of the first line and `(x, -1)` to the point `x` of the second line. -/
def twoLinesHandle
    (q : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) :=
  twoLinesFrame (q.2, q.1)

/-- The handle is smooth. -/
theorem contMDiff_twoLinesHandle : ContMDiff ((𝓡 1).prod (𝓡 0)) (𝓡 1) ∞ twoLinesHandle :=
  contMDiff_twoLinesFrame.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- The handle is injective. -/
theorem twoLinesHandle_injective : Function.Injective twoLinesHandle := fun p q h => by
  have h' := twoLinesFrame_injective h
  exact Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1

/-- The handle is a diffeomorphism of `ℝ¹ × S⁰` onto the two lines. -/
def twoLinesHandleDiffeomorph :
    Diffeomorph ((𝓡 1).prod (𝓡 0)) (𝓡 1)
      (EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)) ∞ where
  toFun := twoLinesHandle
  invFun := Sum.elim (fun t => (-t, sphereZeroPos)) (fun t => (t, sphereZeroNeg))
  left_inv q := by
    rcases coe_sphere_zero_apply_eq_one_or q.2 with h | h
    · rw [twoLinesHandle, twoLinesFrame_of_pos (p := (q.2, q.1)) (by rw [h]; norm_num)]
      exact Prod.ext (neg_neg _) (sphere_zero_ext (by rw [h]; simp))
    · rw [twoLinesHandle, twoLinesFrame_of_neg (p := (q.2, q.1)) (by rw [h]; norm_num)]
      exact Prod.ext rfl (sphere_zero_ext (by rw [h]; simp))
  right_inv z := by
    rcases z with t | t
    · change twoLinesFrame (sphereZeroPos, -t) = Sum.inl t
      rw [twoLinesFrame_of_pos (by simp), neg_neg]
    · change twoLinesFrame (sphereZeroNeg, t) = Sum.inr t
      rw [twoLinesFrame_of_neg (by simp)]
  contMDiff_toFun := contMDiff_twoLinesHandle
  contMDiff_invFun := ContMDiff.sumElim
    ((contDiff_neg.contMDiff).prodMk contMDiff_const) (contMDiff_id.prodMk contMDiff_const)

/-- The differential of the handle is bijective at every point. -/
theorem bijective_mfderiv_twoLinesHandle
    (q : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 0)) (𝓡 1) twoLinesHandle q) :=
  (twoLinesHandleDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q).bijective

/-- The handle carries `{0} × S⁰` to the origins of the two lines. -/
theorem twoLinesHandle_image_zero :
    twoLinesHandle '' (({0} : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
        (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))) =
      {z | twoLinesCoord z = 0} := by
  rw [← range_twoLinesFrame_zero]
  ext z
  constructor
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact ⟨q.2, by rw [twoLinesHandle, mem_singleton_iff.1 hq]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(0, u), ⟨rfl, mem_univ _⟩, rfl⟩

/-! ### The cut -/

/-- The map of the two lines to themselves which keeps the points of negative coordinate and
carries a point of nonnegative coordinate to the same point of the other line. -/
def twoLinesCut (z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) :=
  if twoLinesCoord z < 0 then z else z.swap

/-- The cut keeps the points of negative coordinate. -/
theorem twoLinesCut_of_neg {z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)}
    (hz : twoLinesCoord z < 0) : twoLinesCut z = z :=
  if_pos hz

/-- The cut carries a point of positive coordinate to the other line. -/
theorem twoLinesCut_of_pos {z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)}
    (hz : 0 < twoLinesCoord z) : twoLinesCut z = z.swap :=
  if_neg (not_lt.2 hz.le)

/-- The cut does not change the coordinate. -/
theorem twoLinesCoord_twoLinesCut (z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)) :
    twoLinesCoord (twoLinesCut z) = twoLinesCoord z := by
  unfold twoLinesCut
  split_ifs
  · rfl
  · exact twoLinesCoord_swap z

/-- Away from the two origins the cut is an involution. -/
theorem twoLinesCut_twoLinesCut {z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)}
    (hz : twoLinesCoord z ≠ 0) : twoLinesCut (twoLinesCut z) = z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [twoLinesCut_of_neg h, twoLinesCut_of_neg h]
  · rw [twoLinesCut_of_pos h, twoLinesCut_of_pos (by rwa [twoLinesCoord_swap]), Sum.swap_swap]

/-- Near a point of negative coordinate the cut is the identity. -/
theorem twoLinesCut_eventuallyEq_of_neg
    {z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)} (hz : twoLinesCoord z < 0) :
    id =ᶠ[𝓝 z] twoLinesCut := by
  filter_upwards [(isOpen_lt continuous_twoLinesCoord continuous_const).mem_nhds hz] with y hy
  exact (twoLinesCut_of_neg hy).symm

/-- Near a point of positive coordinate the cut exchanges the two lines. -/
theorem twoLinesCut_eventuallyEq_of_pos
    {z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)} (hz : 0 < twoLinesCoord z) :
    Sum.swap =ᶠ[𝓝 z] twoLinesCut := by
  filter_upwards [(isOpen_lt continuous_const continuous_twoLinesCoord).mem_nhds hz] with y hy
  exact (twoLinesCut_of_pos hy).symm

/-- The cut is smooth away from the two origins. -/
theorem contMDiffOn_twoLinesCut :
    ContMDiffOn (𝓡 1) (𝓡 1) ∞ twoLinesCut {z | twoLinesCoord z = 0}ᶜ := by
  intro z hz
  rcases lt_or_gt_of_ne hz with h | h
  · exact (contMDiffAt_id.congr_of_eventuallyEq
      (twoLinesCut_eventuallyEq_of_neg h).symm).contMDiffWithinAt
  · exact ((ContMDiff.swap z).congr_of_eventuallyEq
      (twoLinesCut_eventuallyEq_of_pos h).symm).contMDiffWithinAt

/-- The cut is injective away from the two origins. -/
theorem injOn_twoLinesCut : InjOn twoLinesCut {z | twoLinesCoord z = 0}ᶜ := by
  intro z hz z' hz' h
  rw [← twoLinesCut_twoLinesCut hz, h, twoLinesCut_twoLinesCut hz']

/-- The cut carries the complement of the two origins onto itself. -/
theorem twoLinesCut_image_compl :
    twoLinesCut '' {z | twoLinesCoord z = 0}ᶜ = {z | twoLinesCoord z = 0}ᶜ := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact fun h => hy ((twoLinesCoord_twoLinesCut y).symm.trans h)
  · intro hz
    exact ⟨twoLinesCut z, fun h => hz ((twoLinesCoord_twoLinesCut z).symm.trans h),
      twoLinesCut_twoLinesCut hz⟩

/-- Away from the two origins the cut preserves the orientation of the two lines. -/
theorem Orientation.preservesAt_twoLinesCut
    {z : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)} (hz : twoLinesCoord z ≠ 0) :
    ((Orientation.euclidean 1).sum (Orientation.euclidean 1)).PreservesAt
      ((Orientation.euclidean 1).sum (Orientation.euclidean 1)) twoLinesCut z := by
  rcases lt_or_gt_of_ne hz with h | h
  · exact (Orientation.preservesAt_id _ z).congr_of_eventuallyEq
      (twoLinesCut_eventuallyEq_of_neg h)
  · exact (Orientation.preserves_sumSwap _ _ z).congr_of_eventuallyEq
      (twoLinesCut_eventuallyEq_of_pos h)

/-- The cut carries the point `(θu, v)` of the handle, `θ > 0`, to the point `(u, θv)` of the
frame. -/
theorem twoLinesCut_twoLinesHandle (u v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) {θ : ℝ}
    (hθ : 0 < θ) :
    twoLinesCut (twoLinesHandle (θ • (u : EuclideanSpace ℝ (Fin 1)), v)) =
      twoLinesFrame (u, θ • (v : EuclideanSpace ℝ (Fin 1))) := by
  rcases coe_sphere_zero_apply_eq_one_or u with hu | hu <;>
    rcases coe_sphere_zero_apply_eq_one_or v with hv | hv
  · have huv : u = v := sphere_zero_ext (hu.trans hv.symm)
    subst huv
    rw [twoLinesHandle, twoLinesFrame_of_pos (by rw [hu]; norm_num),
      twoLinesCut_of_neg (by simp [twoLinesCoord, hu, hθ])]
  · rw [twoLinesHandle, twoLinesFrame_of_neg (by rw [hv]; norm_num),
      twoLinesFrame_of_pos (by rw [hu]; norm_num),
      twoLinesCut_of_pos (by simp [twoLinesCoord, hu, hθ])]
    refine congrArg Sum.inl ?_
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [hu, hv]
  · rw [twoLinesHandle, twoLinesFrame_of_pos (by rw [hv]; norm_num),
      twoLinesFrame_of_neg (by rw [hu]; norm_num),
      twoLinesCut_of_pos (by simp [twoLinesCoord, hu, hθ])]
    refine congrArg Sum.inr ?_
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [hu, hv]
  · have huv : u = v := sphere_zero_ext (hu.trans hv.symm)
    subst huv
    rw [twoLinesHandle, twoLinesFrame_of_neg (by rw [hu]; norm_num),
      twoLinesCut_of_neg (by simp [twoLinesCoord, hu, hθ])]

end Manifold

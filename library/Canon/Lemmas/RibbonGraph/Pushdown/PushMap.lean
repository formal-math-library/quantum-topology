/-
The map that pushes the square of a coupon down the band of a tail, in tube coordinates.
-/
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze

/-!
# The push in tube coordinates

In the coordinates `(x, y, z)` of the tube of a coupon the square is `{0} × [0, 1] × [0, 1]` and
the band goes down from its bottom base. Two squeezes of space push the square down the band:
the first shrinks it, fixing the point of the middle column on the bottom base, until it is
narrower than the band, and the second shrinks the band towards its lower end.

## Main definitions

* `RibbonGraphB.Pushdown.PushSizes`: the numbers on which the push depends.
* `RibbonGraphB.Pushdown.PushSizes.pushMap`: the push, with the time as a parameter.

## Main results

* `RibbonGraphB.Pushdown.PushSizes.pushMap_square`: at time `1` the push is a homothety near the
  square.
* `RibbonGraphB.Pushdown.PushSizes.exists_pushMap_plane`: the push keeps the plane `x = 0` and
  its normal direction.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- In a box the squeeze of the line stays between the centre and the point. -/
theorem squeezeLine_mem_Icc {r a b c w t : ℝ} (hct : c ≤ t) (hw : w ∈ Icc (0 : ℝ) 1) :
    squeezeLine r a b c w t ∈ Icc c t := by
  have h1 : 0 ≤ w * plateau r a b t := mul_nonneg hw.1 (plateau_nonneg r a b t)
  have h2 : w * plateau r a b t ≤ 1 :=
    mul_le_one₀ hw.2 (plateau_nonneg r a b t) (plateau_le_one r a b t)
  have h3 := mul_nonneg h1 (sub_nonneg.2 hct)
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hct)
  rw [squeezeLine]
  constructor <;> linarith

/-- Next to the centre plane of first coordinates the squeeze multiplies the first coordinate and
does not change the others. -/
theorem boxSqueeze_plane {r : ℝ} (hr : 0 < r) {a b c : ℝ × ℝ × ℝ} {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hc : c.1 = 0) (ha : a.1 ≤ 0) (hb : 0 ≤ b.1) (q : ℝ × ℝ) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc a.1 b.1,
      boxSqueeze r a b c s (x, q) = (κ * x, (boxSqueeze r a b c s (0, q)).2) := by
  set Z := squeezeLine r a.2.2 b.2.2 c.2.2 (s * plateau r a.2.1 b.2.1 q.1) q.2 with hZ
  set W := s * plateau r a.2.1 b.2.1 q.1 * plateau r a.2.2 b.2.2 Z with hW
  have hW0 : 0 ≤ W :=
    mul_nonneg (mul_nonneg hs.1 (plateau_nonneg _ _ _ _)) (plateau_nonneg _ _ _ _)
  have hW1 : W < 1 :=
    lt_of_le_of_lt ((mul_le_of_le_one_right (mul_nonneg hs.1 (plateau_nonneg _ _ _ _))
      (plateau_le_one _ _ _ _)).trans (mul_le_of_le_one_right hs.1 (plateau_le_one _ _ _ _))) hs.2
  have hkey : ∀ x ∈ Icc a.1 b.1, boxSqueeze r a b c s (x, q) =
      ((1 - W) * x, squeezeLine r a.2.1 b.2.1 c.2.1 (s * plateau r a.2.2 b.2.2 Z) q.1, Z) := by
    intro x hx
    have hH : squeezeHeight r a b c s (x, q) = (x, q.1, Z) := by
      simp [squeezeHeight, plateau_eq_one hr hx.1 hx.2, hZ]
    have hF : squeezeFirst r a b c s (x, q.1, Z) = ((1 - W) * x, q.1, Z) := by
      simp [squeezeFirst, squeezeLine, plateau_eq_one hr hx.1 hx.2, hc, hW]
      ring
    have hm : (1 - W) * x ∈ Icc a.1 b.1 := by
      rcases le_total 0 x with h | h
      · exact ⟨ha.trans (mul_nonneg (by linarith) h),
          (mul_le_of_le_one_left h (by linarith)).trans hx.2⟩
      · refine ⟨hx.1.trans ?_, (mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans hb⟩
        have := mul_nonpos_of_nonneg_of_nonpos hW0 h
        linarith
    rw [boxSqueeze, hH, hF]
    simp [squeezeSecond, plateau_eq_one hr hm.1 hm.2]
  refine ⟨1 - W, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
  rw [hkey x hx, hkey 0 ⟨ha, hb⟩]

namespace Pushdown

/-- A composite of two maps of space keeps the orientation where both do. -/
theorem det3_fderiv_comp_pos {g f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (v : ℝ × ℝ × ℝ)
    (h1 : 0 < det3 (fderiv ℝ f v (1, 0, 0)) (fderiv ℝ f v (0, 1, 0)) (fderiv ℝ f v (0, 0, 1)))
    (h2 : 0 < det3 (fderiv ℝ g (f v) (1, 0, 0)) (fderiv ℝ g (f v) (0, 1, 0))
      (fderiv ℝ g (f v) (0, 0, 1))) :
    0 < det3 (fderiv ℝ (fun w => g (f w)) v (1, 0, 0)) (fderiv ℝ (fun w => g (f w)) v (0, 1, 0))
      (fderiv ℝ (fun w => g (f w)) v (0, 0, 1)) := by
  have hF : fderiv ℝ (fun w => g (f w)) v = (fderiv ℝ g (f v)).comp (fderiv ℝ f v) :=
    fderiv_comp v (hg _) (hf v)
  rw [hF]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos h2 h1

/-- The numbers on which the push of a square down a band depends: the middle column `column` of
the band, a fourth `width` of its width, the second coordinate `low` towards which the band is
squeezed, a room `edge` above and below the square, the size `radius` of the ends of the second
squeeze, and the ratios `ratio` and `ratio'` of the two squeezes. -/
structure PushSizes where
  /-- The middle column of the band. -/
  column : ℝ
  /-- A fourth of the width of the band. -/
  width : ℝ
  /-- The centre of the squeeze of the band. -/
  low : ℝ
  /-- The room above and below the square. -/
  edge : ℝ
  /-- The size of the ends of the squeeze of the band. -/
  radius : ℝ
  /-- The ratio of the squeeze of the square. -/
  ratio : ℝ
  /-- The ratio of the squeeze of the band. -/
  ratio' : ℝ
  edge_pos : 0 < edge
  radius_pos : 0 < radius
  radius_le : radius ≤ width
  ratio_pos : 0 < ratio
  ratio_lt : ratio < width
  ratio'_pos : 0 < ratio'
  ratio'_lt : ratio' < 1
  two_width_le : 2 * width ≤ column
  column_le : column + 2 * width ≤ 1
  low_lt : low < -edge

namespace PushSizes

variable (P : PushSizes) {ε t : ℝ}

/-- The ratio of the first squeeze is less than one. -/
theorem ratio_lt_one : P.ratio < 1 := by
  linarith [P.ratio_lt, P.two_width_le, P.column_le, P.radius_pos, P.radius_le]

/-- The squeeze of the square, with ends of the size `ε`. -/
def squeezeSquare (ε s : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  boxSqueeze ε (-ε, -ε, -(P.edge / 2)) (ε, 1 + ε, 1 + P.edge / 2) (0, P.column, 0) s

/-- The squeeze of the band. -/
def squeezeBand (s : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  boxSqueeze P.radius (-P.radius, P.column - P.width, P.low)
    (P.radius, P.column + P.width, 1 + P.edge) (0, P.column, P.low) s

/-- **The push** at the time `t`: the two squeezes by `t` times their full weights. -/
def pushMap (ε t : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  P.squeezeBand (t * (1 - P.ratio')) (P.squeezeSquare ε (t * (1 - P.ratio)) v)

/-- The closed boxes outside which the push is the identity. -/
def pushSupport (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (1 + 2 * ε) ×ˢ
      Icc (-(P.edge / 2) - ε) (1 + P.edge / 2 + ε) ∪
    Icc (-(2 * P.radius)) (2 * P.radius) ×ˢ
      Icc (P.column - P.width - P.radius) (P.column + P.width + P.radius) ×ˢ
        Icc (P.low - P.radius) (1 + P.edge + P.radius)

/-- The support of the push is compact. -/
theorem isCompact_pushSupport : IsCompact (P.pushSupport ε) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).union
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

/-- The push is smooth in the time and the point. -/
theorem contDiff_pushMap (ε : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => P.pushMap ε z.1 z.2 := by
  have hw : ∀ k : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.1 * k := fun k =>
    contDiff_fst.mul contDiff_const
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
      P.squeezeSquare ε (z.1 * (1 - P.ratio)) z.2 :=
    (contDiff_boxSqueeze ε _ _ _).comp ((hw _).prodMk contDiff_snd)
  exact (contDiff_boxSqueeze P.radius _ _ _).comp ((hw _).prodMk h1)

/-- At the time `0` the push is the identity. -/
theorem pushMap_zero (ε : ℝ) (v : ℝ × ℝ × ℝ) : P.pushMap ε 0 v = v := by
  simp [pushMap, squeezeBand, squeezeSquare, boxSqueeze_zero]

variable (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1)

/-- The weights of the two squeezes lie in `[0, 1)`. -/
theorem weights_mem (ht : t ∈ Icc (0 : ℝ) 1) :
    t * (1 - P.ratio) ∈ Ico (0 : ℝ) 1 ∧ t * (1 - P.ratio') ∈ Ico (0 : ℝ) 1 :=
  ⟨⟨mul_nonneg ht.1 (by linarith [P.ratio_lt_one]),
      lt_of_le_of_lt (mul_le_of_le_one_left (by linarith [P.ratio_lt_one]) ht.2)
        (by linarith [P.ratio_pos])⟩,
    ⟨mul_nonneg ht.1 (by linarith [P.ratio'_lt]),
      lt_of_le_of_lt (mul_le_of_le_one_left (by linarith [P.ratio'_lt]) ht.2)
        (by linarith [P.ratio'_pos])⟩⟩

/-- The centre of the first squeeze lies in its box. -/
theorem centre_square (hε : 0 < ε) :
    ((-ε ≤ (0 : ℝ)) ∧ -ε ≤ P.column ∧ -(P.edge / 2) ≤ 0) ∧
      ((0 : ℝ) ≤ ε ∧ P.column ≤ 1 + ε ∧ (0 : ℝ) ≤ 1 + P.edge / 2) := by
  have := P.edge_pos
  have := P.radius_pos
  have := P.radius_le
  have := P.two_width_le
  have := P.column_le
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The centre of the second squeeze lies in its box. -/
theorem centre_band :
    ((-P.radius ≤ (0 : ℝ)) ∧ P.column - P.width ≤ P.column ∧ P.low ≤ P.low) ∧
      ((0 : ℝ) ≤ P.radius ∧ P.column ≤ P.column + P.width ∧ P.low ≤ 1 + P.edge) := by
  have := P.edge_pos
  have := P.radius_pos
  have := P.radius_le
  have := P.low_lt
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

include hε

/-- The first squeeze is injective. -/
theorem squeezeSquare_injective {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Function.Injective (P.squeezeSquare ε s) :=
  boxSqueeze_injective hε (P.centre_square hε).1 (P.centre_square hε).2 hs

omit hε in
/-- The second squeeze is injective. -/
theorem squeezeBand_injective {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Function.Injective (P.squeezeBand s) :=
  boxSqueeze_injective P.radius_pos P.centre_band.1 P.centre_band.2 hs

/-- Outside the support both squeezes fix the points. -/
theorem squeeze_eq_self {v : ℝ × ℝ × ℝ} (hv : v ∉ P.pushSupport ε) (s : ℝ) :
    P.squeezeSquare ε s v = v ∧ P.squeezeBand s v = v := by
  simp only [pushSupport, mem_union, not_or] at hv
  refine ⟨boxSqueeze_eq_self hε fun h => hv.1 ?_,
    boxSqueeze_eq_self P.radius_pos fun h => hv.2 ?_⟩
  · simp only [wideBox, mem_prod, mem_Ioo, mem_Icc] at h ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1,
      h.2.2.2]
  · simp only [wideBox, mem_prod, mem_Ioo, mem_Icc] at h ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1,
      h.2.2.2]

/-- Outside its support the push is the identity. -/
theorem pushMap_eq_self {v : ℝ × ℝ × ℝ} (hv : v ∉ P.pushSupport ε) : P.pushMap ε t v = v := by
  rw [pushMap, (P.squeeze_eq_self hε hv _).1, (P.squeeze_eq_self hε hv _).2]

include ht

/-- The push is injective. -/
theorem pushMap_injective : Function.Injective (P.pushMap ε t) :=
  (P.squeezeBand_injective (P.weights_mem ht).2).comp
    (P.squeezeSquare_injective hε (P.weights_mem ht).1)

/-- The push carries every set that contains its support into itself. -/
theorem mapsTo_pushMap {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : P.pushSupport ε ⊆ Ω) :
    MapsTo (P.pushMap ε t) Ω Ω := by
  intro v hv
  by_contra hno
  have hout : P.pushMap ε t v ∉ P.pushSupport ε := fun h => hno (hΩ h)
  exact hno ((P.pushMap_injective hε ht (P.pushMap_eq_self hε hout)).symm ▸ hv)

/-- The push keeps the orientation. -/
theorem det3_fderiv_pushMap_pos (v : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (P.pushMap ε t) v (1, 0, 0)) (fderiv ℝ (P.pushMap ε t) v (0, 1, 0))
      (fderiv ℝ (P.pushMap ε t) v (0, 0, 1)) := by
  obtain ⟨hs, hs'⟩ := P.weights_mem ht
  exact det3_fderiv_comp_pos
    ((contDiff_boxSqueeze_right P.radius _ _ _ _).differentiable (by simp))
    ((contDiff_boxSqueeze_right ε _ _ _ _).differentiable (by simp)) v
    (det3_fderiv_boxSqueeze_pos hε (P.centre_square hε).1 (P.centre_square hε).2 hs v)
    (det3_fderiv_boxSqueeze_pos P.radius_pos P.centre_band.1 P.centre_band.2 hs' _)

/-- Near the plane of first coordinate zero the push multiplies the first coordinate by a
positive factor and does not change the others. -/
theorem exists_pushMap_plane (hεr : ε ≤ P.radius) (q : ℝ × ℝ) :
    ∃ κ > (0 : ℝ), ∀ x ∈ Icc (-ε) ε,
      P.pushMap ε t (x, q) = (κ * x, (P.pushMap ε t (0, q)).2) := by
  obtain ⟨hs, hs'⟩ := P.weights_mem ht
  obtain ⟨κ, hκ, h1⟩ := boxSqueeze_plane hε (a := (-ε, -ε, -(P.edge / 2)))
    (b := (ε, 1 + ε, 1 + P.edge / 2)) (c := (0, P.column, 0)) hs rfl
    (neg_nonpos.2 hε.le) hε.le q
  set q' := (P.squeezeSquare ε (t * (1 - P.ratio)) (0, q)).2 with hq'
  obtain ⟨κ', hκ', h2⟩ := boxSqueeze_plane P.radius_pos
    (a := (-P.radius, P.column - P.width, P.low)) (b := (P.radius, P.column + P.width, 1 + P.edge))
    (c := (0, P.column, P.low)) hs' rfl (neg_nonpos.2 P.radius_pos.le) P.radius_pos.le q'
  refine ⟨κ' * κ, mul_pos hκ'.1 hκ.1, fun x hx => ?_⟩
  have hstep : ∀ y ∈ Icc (-ε) ε,
      P.pushMap ε t (y, q) = P.squeezeBand (t * (1 - P.ratio')) (κ * y, q') := fun y hy => by
    rw [pushMap, hq', squeezeSquare, h1 y hy]
  have hm : κ * x ∈ Icc (-P.radius) P.radius := by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hκ.1]
    exact ((mul_le_of_le_one_left (abs_nonneg x) hκ.2).trans (abs_le.2 hx)).trans hεr
  rw [hstep x hx, hstep 0 ⟨neg_nonpos.2 hε.le, hε.le⟩, mul_zero, squeezeBand, h2 _ hm]
  exact Prod.ext (mul_assoc κ' κ x).symm rfl

/-- On a vertical line through the square the push is a vertical map: the point at the height
`z` goes to the point on one vertical line whose height is a squeeze of a multiple of `z`. -/
theorem exists_pushMap_vertical {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ y' W : ℝ, (0 ≤ W ∧ W < 1) ∧ ∀ z ∈ Icc (-(P.edge / 2)) (1 + P.edge / 2),
      P.pushMap ε t (0, y, z) = (0, y', squeezeLine P.radius P.low (1 + P.edge) P.low W
        ((1 - t * (1 - P.ratio)) * z)) := by
  obtain ⟨hs, hs'⟩ := P.weights_mem ht
  set κ := 1 - t * (1 - P.ratio) with hκ
  set y₁ := P.column + κ * (y - P.column) with hy₁
  refine ⟨squeezeLine P.radius (P.column - P.width) (P.column + P.width) P.column
      (t * (1 - P.ratio')) y₁,
    t * (1 - P.ratio') * plateau P.radius (P.column - P.width) (P.column + P.width) y₁,
    ⟨mul_nonneg hs'.1 (plateau_nonneg _ _ _ _),
      (mul_le_of_le_one_right hs'.1 (plateau_le_one _ _ _ _)).trans_lt hs'.2⟩, fun z hz => ?_⟩
  have h1 : P.squeezeSquare ε (t * (1 - P.ratio)) (0, y, z) = (0, y₁, κ * z) := by
    rw [squeezeSquare, boxSqueeze_eq hε (P.centre_square hε).1 (P.centre_square hε).2 hs
      ⟨neg_nonpos.2 hε.le, hε.le⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hz]
    simp [hy₁, hκ]
  have hκ0 : 0 ≤ κ := by linarith [hs.2]
  have hκ1 : κ ≤ 1 := by linarith [hs.1]
  have hlow : P.low ≤ κ * z := by
    have := P.low_lt
    have := P.edge_pos
    have h := mul_le_mul_of_nonneg_left hz.1 hκ0
    have h' := mul_le_mul_of_nonneg_right hκ1 (half_pos P.edge_pos).le
    linarith
  have htop : κ * z ≤ 1 + P.edge := by
    have := P.edge_pos
    rcases le_total 0 z with h | h
    · linarith [mul_le_of_le_one_left h hκ1, hz.2]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hκ0 h]
  have hx : (0 : ℝ) ∈ Icc (-P.radius) P.radius :=
    ⟨neg_nonpos.2 P.radius_pos.le, P.radius_pos.le⟩
  set W := t * (1 - P.ratio') * plateau P.radius (P.column - P.width) (P.column + P.width) y₁
    with hW
  have hZ := squeezeLine_mem_Icc (r := P.radius) (a := P.low) (b := 1 + P.edge) (w := W) hlow
    ⟨mul_nonneg hs'.1 (plateau_nonneg _ _ _ _),
      ((mul_le_of_le_one_right hs'.1 (plateau_le_one _ _ _ _)).trans hs'.2.le)⟩
  rw [pushMap, h1, squeezeBand, boxSqueeze, squeezeHeight]
  simp only [plateau_eq_one P.radius_pos hx.1 hx.2, mul_one]
  rw [← hW, squeezeFirst]
  simp only [squeezeLine, sub_self, mul_zero]
  rw [squeezeSecond]
  have hZ1 := hZ.1
  have hZ2 := hZ.2.trans htop
  simp only [squeezeLine] at hZ1 hZ2
  simp [squeezeLine, plateau_eq_one P.radius_pos hx.1 hx.2,
    plateau_eq_one P.radius_pos hZ1 hZ2]

/-- The push carries the vertical direction at the square to an upward vertical vector. -/
theorem exists_fderiv_pushMap_up {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ d > (0 : ℝ), fderiv ℝ (P.pushMap ε t) (0, q) (0, 0, 1) = (0, 0, d) := by
  obtain ⟨hs, -⟩ := P.weights_mem ht
  obtain ⟨y', W, hW, hv⟩ := P.exists_pushMap_vertical hε ht hq.1
  set κ := 1 - t * (1 - P.ratio) with hκ
  have hF : Differentiable ℝ (P.pushMap ε t) :=
    ((P.contDiff_pushMap ε).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hline : HasDerivAt (fun z : ℝ => ((0 : ℝ), q.1, z)) (0, 0, 1) q.2 :=
    (hasDerivAt_const q.2 0).prodMk ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have h1 := (hF (0, q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2 hline
  have hg : Differentiable ℝ (squeezeLine P.radius P.low (1 + P.edge) P.low W) :=
    ((contDiff_squeezeLine _ _ _ _).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  have h2 : HasDerivAt
      (fun z : ℝ => ((0 : ℝ), y', squeezeLine P.radius P.low (1 + P.edge) P.low W (κ * z)))
      (0, 0, deriv (squeezeLine P.radius P.low (1 + P.edge) P.low W) (κ * q.2) * κ) q.2 :=
    (hasDerivAt_const q.2 0).prodMk ((hasDerivAt_const q.2 y').prodMk
      ((hg _).hasDerivAt.comp q.2 (by simpa using (hasDerivAt_id q.2).const_mul κ)))
  have he := P.edge_pos
  have hnear : (fun z : ℝ => ((0 : ℝ), y', squeezeLine P.radius P.low (1 + P.edge) P.low W
      (κ * z))) =ᶠ[𝓝 q.2] (P.pushMap ε t ∘ fun z : ℝ => ((0 : ℝ), q.1, z)) := by
    filter_upwards [Icc_mem_nhds (show -(P.edge / 2) < q.2 by linarith [hq.2.1])
      (show q.2 < 1 + P.edge / 2 by linarith [hq.2.2])] with z hz
    exact (hv z hz).symm
  refine ⟨_, mul_pos (deriv_squeezeLine_pos P.radius_pos le_rfl (P.centre_band.2.2.2) hW.1 hW.2)
    (by rw [hκ]; linarith [hs.2]), (h1.congr_of_eventuallyEq hnear).unique h2⟩

omit ht

/-- **At time `1` the push is a homothety near the square.** -/
theorem pushMap_square (hεr : ε ≤ P.radius) {x y z : ℝ} (hx : x ∈ Icc (-ε) ε)
    (hy : y ∈ Icc (-ε) (1 + ε)) (hz : z ∈ Icc (-(P.edge / 2)) (1 + P.edge / 2)) :
    P.pushMap ε 1 (x, y, z) = (P.ratio' * (P.ratio * x),
      P.column + P.ratio' * (P.ratio * (y - P.column)),
      P.low + P.ratio' * (P.ratio * z - P.low)) := by
  obtain ⟨hs, hs'⟩ := P.weights_mem (t := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
  have hk := P.ratio_pos
  have hk1 := P.ratio_lt_one
  have hsum := P.two_width_le
  have hsum' := P.column_le
  rw [pushMap, squeezeSquare, boxSqueeze_eq hε (P.centre_square hε).1 (P.centre_square hε).2 hs
    hx hy hz]
  have hv : ((0 : ℝ), P.column, (0 : ℝ)) +
      (1 - 1 * (1 - P.ratio)) • ((x, y, z) - ((0 : ℝ), P.column, (0 : ℝ))) =
        (P.ratio * x, P.column + P.ratio * (y - P.column), P.ratio * z) := by
    simp
  have hyc : |y - P.column| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hεr, P.radius_le, P.radius_pos]
  have hby : |P.ratio * (y - P.column)| ≤ P.width := by
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_of_le_one_right hk.le hyc).trans P.ratio_lt.le
  have hbx : |P.ratio * x| ≤ P.radius := by
    rw [abs_mul, abs_of_pos hk]
    exact ((mul_le_of_le_one_left (abs_nonneg x) hk1.le).trans (abs_le.2 hx)).trans hεr
  have hz1 : P.low ≤ P.ratio * z ∧ P.ratio * z ≤ 1 + P.edge := by
    have := P.low_lt
    have := P.edge_pos
    rcases le_total 0 z with h | h
    · constructor <;> linarith [mul_nonneg hk.le h, mul_le_of_le_one_left h hk1.le, hz.2]
    · have h3 : z ≤ P.ratio * z := by
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hk1.le) h
        linarith
      constructor <;> linarith [hz.1, mul_nonpos_of_nonneg_of_nonpos hk.le h]
  rw [hv, squeezeBand, boxSqueeze_eq P.radius_pos P.centre_band.1 P.centre_band.2 hs'
    (x := (P.ratio * x, P.column + P.ratio * (y - P.column), P.ratio * z))
    (by exact abs_le.1 hbx)
    (by exact ⟨by linarith [(abs_le.1 hby).1], by linarith [(abs_le.1 hby).2]⟩)
    (by exact hz1)]
  simp

/-- At time `1` the second coordinate and the height of the image of a point of the plane of
first coordinate zero over the unit interval, where the squeezed height is in the range of the
squeeze of the band. -/
theorem pushMap_snd {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : squeezeLine ε (-(P.edge / 2)) (1 + P.edge / 2) 0 (1 - P.ratio) z ∈
      Icc P.low (1 + P.edge)) :
    let Z := squeezeLine ε (-(P.edge / 2)) (1 + P.edge / 2) 0 (1 - P.ratio) z
    let Y := P.column + (1 - (1 - P.ratio) * plateau ε (-(P.edge / 2)) (1 + P.edge / 2) Z) *
      (y - P.column)
    let Z' := P.low + (1 - (1 - P.ratio') *
      plateau P.radius (P.column - P.width) (P.column + P.width) Y) * (Z - P.low)
    P.pushMap ε 1 (0, y, z) = (0, squeezeLine P.radius (P.column - P.width)
      (P.column + P.width) P.column
        ((1 - P.ratio') * plateau P.radius P.low (1 + P.edge) Z') Y, Z') := by
  intro Z Y Z'
  have hx : (0 : ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.2 hε.le, hε.le⟩
  have hx' : (0 : ℝ) ∈ Icc (-P.radius) P.radius :=
    ⟨neg_nonpos.2 P.radius_pos.le, P.radius_pos.le⟩
  have hy' : -ε ≤ y ∧ y ≤ 1 + ε := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 : P.squeezeSquare ε (1 - P.ratio) (0, y, z) = (0, Y, Z) := by
    rw [squeezeSquare, boxSqueeze, squeezeHeight]
    simp only [plateau_eq_one hε hx.1 hx.2, plateau_eq_one hε hy'.1 hy'.2, mul_one]
    rw [squeezeFirst]
    simp only [squeezeLine, sub_self, mul_zero]
    rw [squeezeSecond]
    simp only [squeezeLine, plateau_eq_one hε hx.1 hx.2, plateau_eq_one hε hy'.1 hy'.2, mul_one]
    simp only [Y, Z, squeezeLine, Prod.mk.injEq, true_and]
    exact ⟨by ring, trivial⟩
  rw [pushMap, one_mul, one_mul, h1, squeezeBand, boxSqueeze, squeezeHeight]
  simp only [plateau_eq_one P.radius_pos hx'.1 hx'.2, mul_one]
  have hZ' : squeezeLine P.radius P.low (1 + P.edge) P.low
      ((1 - P.ratio') * plateau P.radius (P.column - P.width) (P.column + P.width) Y) Z = Z' := by
    rw [squeezeLine_eq P.radius_pos hz.1 hz.2]
  rw [hZ', squeezeFirst]
  simp only [squeezeLine, sub_self, mul_zero]
  rw [squeezeSecond]
  simp [squeezeLine, plateau_eq_one P.radius_pos hx'.1 hx'.2]

end PushSizes

end Pushdown

end RibbonGraphB

end

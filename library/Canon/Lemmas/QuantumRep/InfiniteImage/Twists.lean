/-
The neck and bridge disc twists of a neighbourhood of the standard handlebody.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.PlusChart
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistArm
import Canon.Manifold.Orientation.Euclidean

/-!
# The two disc twists of the standard handlebody

The standard surface of genus `g ≥ 2` bounds the handlebody `defect g ≤ 0` of `ℝ³`.  The *neck
curve* (in the plane `x = x₀` between the holes `0` and `1`) and the *bridge curve* (in the
plane `y = 0` between the same holes) bound discs in the handlebody and meet in one point.  In
the chart `Surface.StandardModel.plusChart` of the plus-shaped region about that point the
surface is the round sphere of radius `2`, the neck annulus is the band `|X| < 1/(3g)` and the
bridge annulus is the band `|Y| < 1/(6g)`.

This file defines a neighbourhood `Surface.StandardModel.handleNbhd hg ε` of the handlebody,
the set `defect g < ε * handleWeight g` for a smooth positive weight which is the weight of the
plus chart near the two discs and `1` away from them, and the two disc twists as diffeomorphisms
of it: in the chart they are the rigid twists `Surface.axisTwist` about the `X`-axis and about
the `Y`-axis, of the same handedness.  They preserve the orientation of `ℝ³`, and they restrict
to orientation-preserving diffeomorphisms of the standard surface: the Dehn twists along the
neck curve and the bridge curve.

## Main definitions and statements

* `handleWeight g`, `handleSet g ε`, `handleNbhd hg ε`: the weight and the neighbourhood;
  `contDiff_handleWeight`, `handleWeight_pos`, `defect_nonpos_subset_handleSet`,
  `standard_subset_handleSet`, `mem_handleSet_iff_of_notMem`.
* `neckCore`, `bridgeCore`, `neckBand`, `bridgeBand`: the solid cylinders carrying the twists
  and the closed bands supporting them.
* `isTwistArm_neck`, `isTwistArm_bridge`: the two arms.
* `neckTwist`, `bridgeTwist`: the twists of the neighbourhood; `preserves_neckTwist`,
  `preserves_bridgeTwist`.
* `neckDehnTwist`, `bridgeDehnTwist`: their restrictions, in `Surface.diffeoGroup`;
  `neckTwist_eq_neckDehnTwist`, `bridgeTwist_eq_bridgeDehnTwist`: compatibility.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ} {ε : ℝ}

/-! ### Cut-off functions -/

/-- A smooth even cut-off function: `1` on `[-a, a]` and `0` off `(-b, b)`. -/
def twistCutoff (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((b ^ 2 - t ^ 2) / (b ^ 2 - a ^ 2))

/-- The cut-off function is smooth. -/
theorem contDiff_twistCutoff (a b : ℝ) : ContDiff ℝ ∞ (twistCutoff a b) := by
  unfold twistCutoff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- The cut-off function is non-negative. -/
theorem twistCutoff_nonneg (a b t : ℝ) : 0 ≤ twistCutoff a b t :=
  Real.smoothTransition.nonneg _

/-- The cut-off function is at most `1`. -/
theorem twistCutoff_le_one (a b t : ℝ) : twistCutoff a b t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off function is `1` on `[-a, a]`. -/
theorem twistCutoff_of_abs_le {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : |t| ≤ a) :
    twistCutoff a b t = 1 := by
  have h1 : t ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2
  have h2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  unfold twistCutoff
  rw [Real.smoothTransition.one_of_one_le]
  rw [one_le_div h2]
  linarith

/-- The cut-off function vanishes off `(-b, b)`. -/
theorem twistCutoff_of_le_abs {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : b ≤ |t|) :
    twistCutoff a b t = 0 := by
  have h1 : b ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (by linarith) h 2
  have h2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  unfold twistCutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le

/-! ### The constants -/

/-- The constants of the model in terms of `1 / g`. -/
theorem twist_consts (hg : 2 ≤ g) :
    0 < 1 / (g : ℝ) ∧ 1 / (g : ℝ) ≤ 1 / 2 ∧ 1 / (3 * (g : ℝ)) = 1 / (g : ℝ) / 3 ∧
      1 / (6 * (g : ℝ)) = 1 / (g : ℝ) / 6 ∧ 1 / (12 * (g : ℝ)) = 1 / (g : ℝ) / 12 := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hg0 (by norm_num)]
    linarith
  · field_simp
  · field_simp
  · field_simp

/-- The further constants of the cut-off functions in terms of `1 / g`. -/
theorem cutoff_consts (g : ℕ) :
    1 / (4 * (g : ℝ)) = 1 / (g : ℝ) / 4 ∧ 7 / (24 * (g : ℝ)) = 7 * (1 / (g : ℝ)) / 24 ∧
      1 / (9 * (g : ℝ)) = 1 / (g : ℝ) / 9 ∧ 1 / (8 * (g : ℝ)) = 1 / (g : ℝ) / 8 ∧
      8 / (9 * (g : ℝ)) = 8 * (1 / (g : ℝ)) / 9 ∧
      17 / (18 * (g : ℝ)) = 17 * (1 / (g : ℝ)) / 18 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### The weight and the neighbourhood -/

/-- The cut-off of the handle weight: a smooth function with values in `[0, 1]`, equal to `1`
on the slab `|x - x₀| ≤ 1/(4g)` and on the box `|y| ≤ 1/(9g)`, `|x - x₀| ≤ 8/(9g)`, and to `0`
off a closed subset of the two slabs of the plus chart. -/
def handleCutoff (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - (1 - twistCutoff (1 / (4 * g)) (7 / (24 * g)) (q 0 - neckCentre g)) *
    (1 - twistCutoff (1 / (9 * g)) (1 / (8 * g)) (q 1) *
      twistCutoff (8 / (9 * g)) (17 / (18 * g)) (q 0 - neckCentre g))

/-- **The weight of the handle neighbourhood**: the weight of the plus chart where the cut-off
is `1`, the constant `1` where the cut-off vanishes. -/
def handleWeight (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + handleCutoff g q * (plusWeight g q - 1)

/-- **The neighbourhood of the standard handlebody** on which the neck and bridge twists act:
the points where the defect is less than `ε` times the handle weight.  In coordinates it is
`z² < profile g x y + ε * handleWeight g (x, y)`: a thickening, with interval fibres, of a
planar domain. -/
def handleSet (g : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | defect g q < ε * handleWeight g q}

/-- The closed set off which the cut-off of the handle weight vanishes. -/
def handleSupport (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0 - neckCentre g| ≤ 7 / (24 * g)} ∪
    {q | |q 1| ≤ 1 / (8 * g) ∧ |q 0 - neckCentre g| ≤ 17 / (18 * g)}

/-- The cut-off of the handle weight is smooth. -/
theorem contDiff_handleCutoff (g : ℕ) : ContDiff ℝ ∞ (handleCutoff g) := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 - neckCentre g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  unfold handleCutoff
  exact contDiff_const.sub ((contDiff_const.sub ((contDiff_twistCutoff _ _).comp h0)).mul
    (contDiff_const.sub (((contDiff_twistCutoff _ _).comp h1).mul
      ((contDiff_twistCutoff _ _).comp h0))))

/-- The cut-off of the handle weight is non-negative. -/
theorem handleCutoff_nonneg (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ handleCutoff g q := by
  unfold handleCutoff
  have h1 := twistCutoff_nonneg (1 / (4 * g)) (7 / (24 * g)) (q 0 - neckCentre g)
  have h2 := twistCutoff_le_one (1 / (4 * g)) (7 / (24 * g)) (q 0 - neckCentre g)
  have h3 := twistCutoff_nonneg (1 / (9 * g)) (1 / (8 * g)) (q 1)
  have h4 := twistCutoff_le_one (1 / (9 * g)) (1 / (8 * g)) (q 1)
  have h5 := twistCutoff_nonneg (8 / (9 * g)) (17 / (18 * g)) (q 0 - neckCentre g)
  have h6 := twistCutoff_le_one (8 / (9 * g)) (17 / (18 * g)) (q 0 - neckCentre g)
  nlinarith [mul_nonneg h3 h5, mul_nonneg h1 (mul_nonneg h3 h5),
    mul_nonneg (sub_nonneg.2 h2) (mul_nonneg h3 h5)]

/-- The cut-off of the handle weight is at most `1`. -/
theorem handleCutoff_le_one (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : handleCutoff g q ≤ 1 := by
  unfold handleCutoff
  have h2 := twistCutoff_le_one (1 / (4 * g)) (7 / (24 * g)) (q 0 - neckCentre g)
  have h3 := twistCutoff_nonneg (1 / (9 * g)) (1 / (8 * g)) (q 1)
  have h4 := twistCutoff_le_one (1 / (9 * g)) (1 / (8 * g)) (q 1)
  have h5 := twistCutoff_nonneg (8 / (9 * g)) (17 / (18 * g)) (q 0 - neckCentre g)
  have h6 := twistCutoff_le_one (8 / (9 * g)) (17 / (18 * g)) (q 0 - neckCentre g)
  have h7 : twistCutoff (1 / (9 * g)) (1 / (8 * g)) (q 1) *
      twistCutoff (8 / (9 * g)) (17 / (18 * g)) (q 0 - neckCentre g) ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h7)]

/-- The cut-off is `1` on the slab `|x - x₀| ≤ 1/(4g)`. -/
theorem handleCutoff_of_neck (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (h : |q 0 - neckCentre g| ≤ 1 / (4 * g)) : handleCutoff g q = 1 := by
  obtain ⟨h0, -, -, -, -⟩ := twist_consts hg
  obtain ⟨e4, e724, -, -, -, -⟩ := cutoff_consts g
  unfold handleCutoff
  rw [twistCutoff_of_abs_le (by rw [e4]; positivity) (by rw [e4, e724]; linarith) h]
  ring

/-- The cut-off is `1` on the box `|y| ≤ 1/(9g)`, `|x - x₀| ≤ 8/(9g)`. -/
theorem handleCutoff_of_bridge (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (h1 : |q 1| ≤ 1 / (9 * g)) (h2 : |q 0 - neckCentre g| ≤ 8 / (9 * g)) :
    handleCutoff g q = 1 := by
  obtain ⟨h0, -, -, -, -⟩ := twist_consts hg
  obtain ⟨-, -, e9, e8, e89, e1718⟩ := cutoff_consts g
  unfold handleCutoff
  rw [twistCutoff_of_abs_le (by rw [e9]; positivity) (by rw [e9, e8]; linarith) h1,
    twistCutoff_of_abs_le (by rw [e89]; positivity) (by rw [e89, e1718]; linarith) h2]
  ring

/-- The set off which the cut-off of the handle weight vanishes is closed. -/
theorem isClosed_handleSupport (g : ℕ) : IsClosed (handleSupport g) :=
  (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub
    continuous_const).abs) continuous_const).union
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs)
      continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub
        continuous_const).abs) continuous_const))

/-- The closed set off which the cut-off vanishes lies in the two slabs of the plus chart. -/
theorem handleSupport_subset (hg : 2 ≤ g) : handleSupport g ⊆ neckSlab g ∪ bridgeSlab g := by
  obtain ⟨h0, -, e3, e6, -⟩ := twist_consts hg
  obtain ⟨-, e724, -, e8, -, e1718⟩ := cutoff_consts g
  rintro q (hq | hq)
  · left
    have hq' : |q 0 - neckCentre g| ≤ 7 / (24 * (g : ℝ)) := hq
    show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ))
    rw [e3]
    rw [e724] at hq'
    linarith
  · right
    have hq1 : |q 1| ≤ 1 / (8 * (g : ℝ)) := hq.1
    have hq2 : |q 0 - neckCentre g| ≤ 17 / (18 * (g : ℝ)) := hq.2
    refine ⟨?_, ?_⟩
    · show |q 1| < 1 / (6 * (g : ℝ))
      rw [e6]
      rw [e8] at hq1
      linarith
    · show |q 0 - neckCentre g| < 1 / (g : ℝ)
      rw [e1718] at hq2
      linarith

/-- The cut-off vanishes off the closed set `handleSupport g`. -/
theorem handleCutoff_of_notMem (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ handleSupport g) : handleCutoff g q = 0 := by
  obtain ⟨h0, -, -, -, -⟩ := twist_consts hg
  obtain ⟨e4, e724, e9, e8, e89, e1718⟩ := cutoff_consts g
  have h1 : 7 / (24 * (g : ℝ)) ≤ |q 0 - neckCentre g| := by
    by_contra hcon
    exact hq (Or.inl (not_le.1 hcon).le)
  have h2 : 1 / (8 * (g : ℝ)) ≤ |q 1| ∨ 17 / (18 * (g : ℝ)) ≤ |q 0 - neckCentre g| := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hq (Or.inr ⟨hcon.1.le, hcon.2.le⟩)
  unfold handleCutoff
  rw [twistCutoff_of_le_abs (by rw [e4]; positivity) (by rw [e4, e724]; linarith) h1]
  rcases h2 with h2 | h2
  · rw [twistCutoff_of_le_abs (by rw [e9]; positivity) (by rw [e9, e8]; linarith) h2]
    ring
  · rw [twistCutoff_of_le_abs (by rw [e89]; positivity) (by rw [e89, e1718]; linarith) h2]
    ring

/-- The weight of the plus chart is smooth at the points of the two slabs. -/
theorem contDiffAt_plusWeight (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) : ContDiffAt ℝ ∞ (plusWeight g) q := by
  rcases hq with hq | hq
  · have hm : (1 : ℝ) < |q 1| + 2 := by linarith [abs_nonneg (q 1)]
    have hd := mem_neckArm_dom hg hq hm (by linarith)
    have h1 : ContDiffAt ℝ ∞
        (fun q' : EuclideanSpace ℝ (Fin 3) =>
          (neckArm g hg (|q 1| + 2) hm).weight (coords q').1 (coords q').2) q :=
      ContDiffAt.comp q ((neckArm g hg (|q 1| + 2) hm).contDiffAt_weight
        (p := coords q) ⟨hd.1, hd.2⟩) coords.contDiff.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_neckSlab g).mem_nhds hq] with q' hq'
    rw [plusWeight_of_mem_neckSlab hg hq', ← neckArm_weight g hg (|q 1| + 2) hm]
    rfl
  · have hd : toBridge g q ∈ (bridgeArm g hg).dom := (toBridge_mem_dom_iff hg).2 hq
    have hlin : ContDiff ℝ ∞ fun q' : EuclideanSpace ℝ (Fin 3) =>
        (q' 1, q' 0 - neckCentre g) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const)
    have hmem : ((q 1, q 0 - neckCentre g) : ℝ × ℝ) ∈
        Ioo (bridgeArm g hg).lo (bridgeArm g hg).hi ×ˢ
          Ioo (-(bridgeArm g hg).vmax) (bridgeArm g hg).vmax := ⟨hd.1, hd.2⟩
    have h1 := ((bridgeArm g hg).contDiffAt_weight hmem).comp q hlin.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_bridgeSlab g).mem_nhds hq] with q' hq'
    exact plusWeight_of_mem_bridgeSlab hg hq'

/-- **The handle weight is smooth.** -/
theorem contDiff_handleWeight (hg : 2 ≤ g) : ContDiff ℝ ∞ (handleWeight g) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ handleSupport g
  · exact contDiffAt_const.add ((contDiff_handleCutoff g).contDiffAt.mul
      ((contDiffAt_plusWeight hg (handleSupport_subset hg hq)).sub contDiffAt_const))
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_handleSupport g).isOpen_compl.mem_nhds hq] with q' hq'
    rw [handleWeight, handleCutoff_of_notMem hg hq', zero_mul, add_zero]

/-- Where the cut-off is `1`, the handle weight is the weight of the plus chart. -/
theorem handleWeight_of_cutoff_eq_one {q : EuclideanSpace ℝ (Fin 3)}
    (h : handleCutoff g q = 1) : handleWeight g q = plusWeight g q := by
  rw [handleWeight, h]
  ring

/-- Off the two slabs of the plus chart (indeed off `handleSupport g`), the handle weight
is `1`. -/
theorem handleWeight_of_notMem (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ handleSupport g) : handleWeight g q = 1 := by
  rw [handleWeight, handleCutoff_of_notMem hg hq, zero_mul, add_zero]

/-- **The handle weight is positive.** -/
theorem handleWeight_pos (hg : 2 ≤ g) (q : EuclideanSpace ℝ (Fin 3)) : 0 < handleWeight g q := by
  by_cases hq : q ∈ handleSupport g
  · have hW := plusWeight_pos hg (handleSupport_subset hg hq)
    have h0 := handleCutoff_nonneg g q
    have h1 := handleCutoff_le_one g q
    have h2 : handleWeight g q =
        handleCutoff g q * plusWeight g q + (1 - handleCutoff g q) := by
      rw [handleWeight]
      ring
    rw [h2]
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
    · have := mul_pos h0 hW
      linarith
  · rw [handleWeight_of_notMem hg hq]
    exact one_pos

/-- The handle weight depends only on the first two coordinates. -/
theorem handleWeight_congr {q q' : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = q' 0)
    (h1 : q 1 = q' 1) : handleWeight g q = handleWeight g q' := by
  unfold handleWeight handleCutoff plusWeight
  rw [h0, h1]

/-- The neighbourhood of the standard handlebody is open. -/
theorem isOpen_handleSet (hg : 2 ≤ g) (ε : ℝ) : IsOpen (handleSet g ε) :=
  isOpen_lt (contDiff_defect g).continuous
    (continuous_const.mul (contDiff_handleWeight hg).continuous)

/-- The neighbourhood `handleSet g ε` of the standard handlebody, as an open subset of `ℝ³`. -/
def handleNbhd (hg : 2 ≤ g) (ε : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨handleSet g ε, isOpen_handleSet hg ε⟩

/-- The handlebody `defect g ≤ 0` bounded by the standard surface lies in the neighbourhood. -/
theorem defect_nonpos_subset_handleSet (hg : 2 ≤ g) (hε : 0 < ε) :
    {q | defect g q ≤ 0} ⊆ handleSet g ε := fun q hq =>
  lt_of_le_of_lt (show defect g q ≤ 0 from hq) (mul_pos hε (handleWeight_pos hg q))

/-- The standard surface lies in the neighbourhood. -/
theorem standard_subset_handleSet (hg : 2 ≤ g) (hε : 0 < ε) : standard g ⊆ handleSet g ε := by
  intro q hq
  refine defect_nonpos_subset_handleSet hg hε ?_
  have h := Set.ext_iff.1 (carrier_eq_zeroSet g) q
  exact (h.1 hq).le

/-- Off the two slabs of the plus chart (indeed off `handleSupport g`), the neighbourhood is the
set `defect g < ε`. -/
theorem mem_handleSet_iff_of_notMem (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ handleSupport g) : q ∈ handleSet g ε ↔ defect g q < ε := by
  show defect g q < ε * handleWeight g q ↔ _
  rw [handleWeight_of_notMem hg hq, mul_one]

/-- The squared norm of a point of `ℝ³` in coordinates. -/
theorem norm_sq_eq_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Where the cut-off is `1`, the neighbourhood is the preimage under the plus chart of the
ball of squared radius `4 + ε`. -/
theorem mem_handleSet_iff_norm (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) (h : handleCutoff g q = 1) :
    q ∈ handleSet g ε ↔ ‖plusChart g q‖ ^ 2 < 4 + ε := by
  show defect g q < ε * handleWeight g q ↔ _
  rw [handleWeight_of_cutoff_eq_one h, defect_lt_iff hg hq, norm_sq_eq_three]

/-- On the two slabs, the standard surface is where the chart has norm `2`. -/
theorem mem_standard_iff_norm_plusChart (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) : q ∈ standard g ↔ ‖plusChart g q‖ ^ 2 = 4 := by
  have h1 : q ∈ standard g ↔ defect g q = 0 := Set.ext_iff.1 (carrier_eq_zeroSet g) q
  rw [h1, defect_eq_zero_iff hg hq, norm_sq_eq_three]

/-! ### The supports and the solid cylinders -/

/-- The closed slab supporting the neck twist. -/
def neckBand (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0 - neckCentre g| ≤ 1 / (6 * g)}

/-- The closed box supporting the bridge twist. -/
def bridgeBand (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 1| ≤ 1 / (12 * g) ∧ |q 0 - neckCentre g| ≤ 8 / (9 * g)}

/-- The solid cylinder about the neck disc: the part of the slab `|x - x₀| < 1/(4g)` where the
plus chart lies in the ball of squared radius `4 + ε`. -/
def neckCore (g : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0 - neckCentre g| < 1 / (4 * g) ∧ ‖plusChart g q‖ ^ 2 < 4 + ε}

/-- The solid cylinder about the bridge disc: the part of the bridge slab with `|y| < 1/(9g)`
where the plus chart lies in the ball of squared radius `4 + ε`. -/
def bridgeCore (g : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | (|q 1| < 1 / (9 * g) ∧ |q 0 - neckCentre g| < 1 / g) ∧ ‖plusChart g q‖ ^ 2 < 4 + ε}

/-- The slab supporting the neck twist is closed. -/
theorem isClosed_neckBand (g : ℕ) : IsClosed (neckBand g) :=
  isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const).abs)
    continuous_const

/-- The box supporting the bridge twist is closed. -/
theorem isClosed_bridgeBand (g : ℕ) : IsClosed (bridgeBand g) :=
  (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs)
    continuous_const).inter
    (isClosed_le
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const).abs)
      continuous_const)

/-- The solid cylinder about the neck disc lies in the slab of the neck. -/
theorem neckCore_subset_neckSlab (hg : 2 ≤ g) (ε : ℝ) : neckCore g ε ⊆ neckSlab g := by
  obtain ⟨h0, -, e3, -, -⟩ := twist_consts hg
  obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
  intro q hq
  have h1 : |q 0 - neckCentre g| < 1 / (4 * (g : ℝ)) := hq.1
  show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ))
  rw [e3]
  rw [e4] at h1
  linarith

/-- The solid cylinder about the bridge disc lies in the slab of the bridge. -/
theorem bridgeCore_subset_bridgeSlab (hg : 2 ≤ g) (ε : ℝ) : bridgeCore g ε ⊆ bridgeSlab g := by
  obtain ⟨h0, -, -, e6, -⟩ := twist_consts hg
  obtain ⟨-, -, e9, -, -, -⟩ := cutoff_consts g
  intro q hq
  have h1 : |q 1| < 1 / (9 * (g : ℝ)) := hq.1.1
  refine ⟨?_, hq.1.2⟩
  show |q 1| < 1 / (6 * (g : ℝ))
  rw [e6]
  rw [e9] at h1
  linarith

/-- The solid cylinder about the neck disc is open. -/
theorem isOpen_neckCore (hg : 2 ≤ g) (ε : ℝ) : IsOpen (neckCore g ε) := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | |q 0 - neckCentre g| < 1 / (4 * (g : ℝ))} :=
    isOpen_lt
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const).abs)
      continuous_const
  have hsub : {q : EuclideanSpace ℝ (Fin 3) | |q 0 - neckCentre g| < 1 / (4 * (g : ℝ))} ⊆
      neckSlab g ∪ bridgeSlab g := by
    obtain ⟨h0, -, e3, -, -⟩ := twist_consts hg
    obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
    intro q hq
    left
    have h1 : |q 0 - neckCentre g| < 1 / (4 * (g : ℝ)) := hq
    show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ))
    rw [e3]
    rw [e4] at h1
    linarith
  have hc : ContinuousOn (fun q => ‖plusChart g q‖ ^ 2)
      {q : EuclideanSpace ℝ (Fin 3) | |q 0 - neckCentre g| < 1 / (4 * (g : ℝ))} :=
    (((contDiffOn_plusChart hg).continuousOn.mono hsub).norm).pow 2
  exact hc.isOpen_inter_preimage hopen isOpen_Iio

/-- The solid cylinder about the bridge disc is open. -/
theorem isOpen_bridgeCore (hg : 2 ≤ g) (ε : ℝ) : IsOpen (bridgeCore g ε) := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) |
      |q 1| < 1 / (9 * (g : ℝ)) ∧ |q 0 - neckCentre g| < 1 / (g : ℝ)} :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs)
      continuous_const).inter
      (isOpen_lt
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const).abs)
        continuous_const)
  have hsub : {q : EuclideanSpace ℝ (Fin 3) |
      |q 1| < 1 / (9 * (g : ℝ)) ∧ |q 0 - neckCentre g| < 1 / (g : ℝ)} ⊆
      neckSlab g ∪ bridgeSlab g := by
    obtain ⟨h0, -, -, e6, -⟩ := twist_consts hg
    obtain ⟨-, -, e9, -, -, -⟩ := cutoff_consts g
    intro q hq
    right
    have h1 : |q 1| < 1 / (9 * (g : ℝ)) := hq.1
    refine ⟨?_, hq.2⟩
    show |q 1| < 1 / (6 * (g : ℝ))
    rw [e6]
    rw [e9] at h1
    linarith
  have hc : ContinuousOn (fun q => ‖plusChart g q‖ ^ 2)
      {q : EuclideanSpace ℝ (Fin 3) |
        |q 1| < 1 / (9 * (g : ℝ)) ∧ |q 0 - neckCentre g| < 1 / (g : ℝ)} :=
    (((contDiffOn_plusChart hg).continuousOn.mono hsub).norm).pow 2
  exact hc.isOpen_inter_preimage hopen isOpen_Iio

/-- The slab supporting the neck twist lies in the slab of the neck. -/
theorem neckBand_subset_neckSlab (hg : 2 ≤ g) : neckBand g ⊆ neckSlab g := by
  obtain ⟨h0, -, h3, h6, -⟩ := twist_consts hg
  intro q hq
  have hq' : |q 0 - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := hq
  show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ))
  rw [h3]
  rw [h6] at hq'
  linarith

/-- The box supporting the bridge twist lies in the slab of the bridge. -/
theorem bridgeBand_subset_bridgeSlab (hg : 2 ≤ g) : bridgeBand g ⊆ bridgeSlab g := by
  obtain ⟨h0, -, -, e6, e12⟩ := twist_consts hg
  obtain ⟨-, -, -, -, e89, -⟩ := cutoff_consts g
  intro q hq
  have h1 : |q 1| ≤ 1 / (12 * (g : ℝ)) := hq.1
  have h2 : |q 0 - neckCentre g| ≤ 8 / (9 * (g : ℝ)) := hq.2
  refine ⟨?_, ?_⟩
  · show |q 1| < 1 / (6 * (g : ℝ))
    rw [e6]
    rw [e12] at h1
    linarith
  · show |q 0 - neckCentre g| < 1 / (g : ℝ)
    rw [e89] at h2
    linarith

/-- The cut-off is `1` on the support of the neck twist and on the neck cylinder. -/
theorem handleCutoff_of_mem_neckCore (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckCore g ε) : handleCutoff g q = 1 :=
  handleCutoff_of_neck hg (show |q 0 - neckCentre g| ≤ 1 / (4 * (g : ℝ)) from hq.1.le)

/-- The cut-off of the handle weight is `1` on the slab supporting the neck twist. -/
theorem handleCutoff_of_mem_neckBand (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckBand g) : handleCutoff g q = 1 := by
  obtain ⟨h0, -, -, e6, -⟩ := twist_consts hg
  obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
  have hq' : |q 0 - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := hq
  refine handleCutoff_of_neck hg ?_
  rw [e4]
  rw [e6] at hq'
  linarith

/-- The cut-off of the handle weight is `1` on the box supporting the bridge twist. -/
theorem handleCutoff_of_mem_bridgeBand (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ bridgeBand g) : handleCutoff g q = 1 := by
  obtain ⟨h0, -, -, -, e12⟩ := twist_consts hg
  obtain ⟨-, -, e9, -, -, -⟩ := cutoff_consts g
  have h1 : |q 1| ≤ 1 / (12 * (g : ℝ)) := hq.1
  refine handleCutoff_of_bridge hg ?_ hq.2
  rw [e9]
  rw [e12] at h1
  linarith

/-- A point of the bridge slab whose chart image lies in the ball of squared radius at most
`4 + 1/(3g)` has `|x - x₀| < 8/(9g)`: the solid cylinder about the bridge disc ends well before
the centres of the two holes. -/
theorem abs_sub_lt_of_norm_plusChart_lt (hg : 2 ≤ g) (hε' : ε ≤ 1 / (3 * g))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bridgeSlab g) (h : ‖plusChart g q‖ ^ 2 < 4 + ε) :
    |q 0 - neckCentre g| < 8 / (9 * g) := by
  obtain ⟨h0, hhalf, e3, e6, -⟩ := twist_consts hg
  obtain ⟨-, -, -, -, e89, -⟩ := cutoff_consts g
  have e2 : 1 / (2 * (g : ℝ)) = 1 / (g : ℝ) / 2 := by ring
  have hy : q 1 ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ))) := abs_lt.1 hq.1
  obtain ⟨-, hs, -⟩ := bridgeRoot_bounds hg hy
  rw [e6] at hy
  rw [e3] at hε'
  have hy2 : q 1 ^ 2 ≤ 1 / 100 := by
    have := hy.1
    have := hy.2
    nlinarith
  have hrb : 19 / 10 ≤ √(4 - q 1 ^ 2) := by
    rw [Real.le_sqrt' (by norm_num)]
    nlinarith
  have hrb2 : √(4 - q 1 ^ 2) ^ 2 = 4 - q 1 ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [norm_sq_eq_three, plusChart_apply_one_of_mem_bridgeSlab hg hq] at h
  by_contra hcon
  rw [not_lt, e89] at hcon
  have key : ∀ X : ℝ, √(4 - q 1 ^ 2) + 5 * (1 / (g : ℝ)) / 36 ≤ |X| →
      4 + 1 / (g : ℝ) / 3 ≤ X ^ 2 + q 1 ^ 2 := by
    intro X hX
    have h1 : (√(4 - q 1 ^ 2) + 5 * (1 / (g : ℝ)) / 36) ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs X]
      exact pow_le_pow_left₀ (by positivity) hX 2
    nlinarith
  have hX : √(4 - q 1 ^ 2) + 5 * (1 / (g : ℝ)) / 36 ≤ |plusChart g q 0| := by
    rcases le_abs.1 hcon with hc | hc
    · rw [plusChart_apply_zero_of_le hg hq (by rw [e2]; linarith), bridgeGap]
      refine le_trans ?_ (le_abs_self _)
      linarith
    · rw [plusChart_apply_zero_of_ge hg hq (by rw [e2]; linarith), bridgeGap]
      refine le_trans ?_ (neg_le_abs _)
      linarith
  have := key _ hX
  nlinarith [sq_nonneg (plusChart g q 2)]

/-- The solid cylinder about the neck disc lies in the neighbourhood of the standard handlebody. -/
theorem neckCore_subset_handleSet (hg : 2 ≤ g) (ε : ℝ) : neckCore g ε ⊆ handleSet g ε :=
  fun _ hq => (mem_handleSet_iff_norm hg (Or.inl (neckCore_subset_neckSlab hg ε hq))
    (handleCutoff_of_mem_neckCore hg hq)).2 hq.2

/-- The solid cylinder about the bridge disc lies in the neighbourhood of the standard handlebody,
for `ε ≤ 1 / (3 g)`. -/
theorem bridgeCore_subset_handleSet (hg : 2 ≤ g) (hε' : ε ≤ 1 / (3 * g)) :
    bridgeCore g ε ⊆ handleSet g ε := by
  intro q hq
  have hslab := bridgeCore_subset_bridgeSlab hg ε hq
  refine (mem_handleSet_iff_norm hg (Or.inr hslab) ?_).2 hq.2
  exact handleCutoff_of_bridge hg (show |q 1| ≤ 1 / (9 * (g : ℝ)) from hq.1.1.le)
    (abs_sub_lt_of_norm_plusChart_lt hg hε' hslab hq.2).le

/-- The neighbourhood meets the support of the neck twist inside the neck cylinder. -/
theorem handleSet_inter_neckBand_subset (hg : 2 ≤ g) (ε : ℝ) :
    handleSet g ε ∩ neckBand g ⊆ neckCore g ε := by
  obtain ⟨h0, -, -, e6, -⟩ := twist_consts hg
  obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
  rintro q ⟨hq, hqB⟩
  have hqB' : |q 0 - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := hqB
  refine ⟨?_, (mem_handleSet_iff_norm hg (Or.inl (neckBand_subset_neckSlab hg hqB))
    (handleCutoff_of_mem_neckBand hg hqB)).1 hq⟩
  show |q 0 - neckCentre g| < 1 / (4 * (g : ℝ))
  rw [e4]
  rw [e6] at hqB'
  linarith

/-- The neighbourhood meets the support of the bridge twist inside the bridge cylinder. -/
theorem handleSet_inter_bridgeBand_subset (hg : 2 ≤ g) (ε : ℝ) :
    handleSet g ε ∩ bridgeBand g ⊆ bridgeCore g ε := by
  obtain ⟨h0, -, -, -, e12⟩ := twist_consts hg
  obtain ⟨-, -, e9, -, -, -⟩ := cutoff_consts g
  rintro q ⟨hq, hqB⟩
  have hslab := bridgeBand_subset_bridgeSlab hg hqB
  have h1 : |q 1| ≤ 1 / (12 * (g : ℝ)) := hqB.1
  refine ⟨⟨?_, hslab.2⟩, (mem_handleSet_iff_norm hg (Or.inr hslab)
    (handleCutoff_of_mem_bridgeBand hg hqB)).1 hq⟩
  show |q 1| < 1 / (9 * (g : ℝ))
  rw [e9]
  rw [e12] at h1
  linarith

/-- A point over the support of a twist whose chart image has squared norm at least `4 + ε` is
outside the neighbourhood: this is where the link dual to a twist curve is placed. -/
theorem notMem_handleSet_of_le_norm (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckBand g ∪ bridgeBand g) (h : 4 + ε ≤ ‖plusChart g q‖ ^ 2) :
    q ∉ handleSet g ε := by
  intro hU
  rcases hq with hq | hq
  · exact absurd ((mem_handleSet_iff_norm hg (Or.inl (neckBand_subset_neckSlab hg hq))
      (handleCutoff_of_mem_neckBand hg hq)).1 hU) (not_lt.2 h)
  · exact absurd ((mem_handleSet_iff_norm hg (Or.inr (bridgeBand_subset_bridgeSlab hg hq))
      (handleCutoff_of_mem_bridgeBand hg hq)).1 hU) (not_lt.2 h)

/-! ### The two arms -/

/-- The neck arm: the solid cylinder about the neck disc, with the plus chart, is a twist arm
of the neighbourhood. -/
theorem isTwistArm_neck (hg : 2 ≤ g) (hε : 0 < ε) :
    IsTwistArm (handleSet g ε) (neckCore g ε) (neckBand g) (plusChart g) (plusChartSymm g)
      (1 / (4 * g)) (1 / (6 * g)) (4 + ε) := by
  obtain ⟨h0, h2, h3, h6, h12⟩ := twist_consts hg
  obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
  have hball : twistBall (1 / (4 * g)) (4 + ε) ⊆ neckImage g := by
    intro p hp
    have h1 : |p 0| < 1 / (4 * (g : ℝ)) := hp.1
    show |p 0| < 1 / (3 * (g : ℝ))
    rw [h3]
    rw [e4] at h1
    linarith
  have hsymm : MapsTo (plusChartSymm g) (twistBall (1 / (4 * g)) (4 + ε)) (neckCore g ε) := by
    intro p hp
    have hpI : p ∈ neckImage g := hball hp
    have hslab := plusChartSymm_mem_neckSlab hg hpI
    refine ⟨?_, ?_⟩
    · show |plusChartSymm g p 0 - neckCentre g| < 1 / (4 * (g : ℝ))
      rw [← plusChart_apply_zero_of_mem_neckSlab hg hslab,
        plusChart_plusChartSymm hg (Or.inl hpI)]
      exact hp.1
    · show ‖plusChart g (plusChartSymm g p)‖ ^ 2 < 4 + ε
      rw [plusChart_plusChartSymm hg (Or.inl hpI)]
      exact hp.2
  refine
    { isOpen := isOpen_neckCore hg ε
      isClosed := isClosed_neckBand g
      subset := neckCore_subset_handleSet hg ε
      inter_subset := handleSet_inter_neckBand_subset hg ε
      mapsTo := fun q hq => ⟨?_, hq.2⟩
      mapsTo_symm := hsymm
      leftInvOn := fun q hq =>
        plusChartSymm_plusChart hg (Or.inl (neckCore_subset_neckSlab hg ε hq))
      rightInvOn := fun p hp => plusChart_plusChartSymm hg (Or.inl (hball hp))
      contDiffOn := (contDiffOn_plusChart hg).mono fun q hq =>
        Or.inl (neckCore_subset_neckSlab hg ε hq)
      contDiffOn_symm := (contDiffOn_plusChartSymm hg).mono fun p hp => Or.inl (hball hp)
      pos := by positivity
      le_abs := fun q hq hqC => ?_
      exists_notMem := ?_ }
  · show |plusChart g q 0| < 1 / (4 * (g : ℝ))
    rw [plusChart_apply_zero_of_mem_neckSlab hg (neckCore_subset_neckSlab hg ε hq)]
    exact hq.1
  · rw [plusChart_apply_zero_of_mem_neckSlab hg (neckCore_subset_neckSlab hg ε hq)]
    exact (not_le.1 hqC).le
  · have e5 : 1 / (5 * (g : ℝ)) = 1 / (g : ℝ) / 5 := by ring
    have hp : EuclideanSpace.single (0 : Fin 3) (1 / (5 * (g : ℝ))) ∈
        twistBall (1 / (4 * g)) (4 + ε) := by
      refine ⟨?_, ?_⟩
      · show |EuclideanSpace.single (0 : Fin 3) (1 / (5 * (g : ℝ))) 0| < 1 / (4 * (g : ℝ))
        rw [PiLp.single_apply, if_pos rfl, e5, e4, abs_of_pos (by positivity)]
        linarith
      · rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, e5]
        nlinarith
    refine ⟨_, hsymm hp, fun hB => ?_⟩
    have hB' : |plusChartSymm g (EuclideanSpace.single (0 : Fin 3) (1 / (5 * (g : ℝ)))) 0 -
        neckCentre g| ≤ 1 / (6 * (g : ℝ)) := hB
    rw [← plusChart_apply_zero_of_mem_neckSlab hg
        (neckCore_subset_neckSlab hg ε (hsymm hp)),
      plusChart_plusChartSymm hg (Or.inl (hball hp)), PiLp.single_apply, if_pos rfl,
      abs_of_pos (by positivity), h6, e5] at hB'
    linarith

/-- The chart of the bridge arm: the plus chart followed by the cyclic permutation of the
coordinates, which brings the axis of the bridge twist to the first place. -/
def bridgeChart (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  coordCycle (plusChart g q)

/-- The inverse of the chart of the bridge arm. -/
def bridgeChartSymm (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  plusChartSymm g (coordCycle.symm p)

/-- A point of chart space in the band `|Y| < 1/(6g)` of a ball of squared radius at most
`4 + 1/(3g)` lies in the image of the bridge slab. -/
theorem mem_bridgeImage_of_norm_sq_lt (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (h1 : |p 1| < 1 / (6 * g)) (h2 : ‖p‖ ^ 2 < 4 + ε) :
    p ∈ bridgeImage g := by
  obtain ⟨h0, hhalf, h3, h6, h12⟩ := twist_consts hg
  refine ⟨h1, ?_⟩
  rw [norm_sq_eq_three] at h2
  rw [h6] at h1
  rw [h3] at hε' ⊢
  have hy := abs_lt.1 h1
  have hy2 : p 1 ^ 2 < (1 / (g : ℝ) / 6) ^ 2 := by nlinarith
  have hrb : 1 ≤ √(4 - p 1 ^ 2) := by
    rw [Real.le_sqrt' one_pos]
    nlinarith
  have hs : ε / 2 ≤ √((1 / (g : ℝ) / 3) ^ 2 - p 1 ^ 2) := by
    rw [Real.le_sqrt' (by linarith)]
    nlinarith
  have hrb2 : √(4 - p 1 ^ 2) ^ 2 = 4 - p 1 ^ 2 := Real.sq_sqrt (by nlinarith)
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  nlinarith [sq_nonneg (p 2), sq_nonneg (√((1 / (g : ℝ) / 3) ^ 2 - p 1 ^ 2)),
    mul_le_mul hrb hs (by linarith) (by linarith : (0 : ℝ) ≤ √(4 - p 1 ^ 2))]

/-- The bridge arm: the solid cylinder about the bridge disc, with the plus chart followed by
the cyclic permutation of the coordinates, is a twist arm of the neighbourhood. -/
theorem isTwistArm_bridge (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    IsTwistArm (handleSet g ε) (bridgeCore g ε) (bridgeBand g) (bridgeChart g)
      (bridgeChartSymm g) (1 / (9 * g)) (1 / (12 * g)) (4 + ε) := by
  obtain ⟨h0, h2, h3, h6, h12⟩ := twist_consts hg
  obtain ⟨-, -, e9, -, e89, -⟩ := cutoff_consts g
  have himg : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), coordCycle.symm p ∈ bridgeImage g := by
    intro p hp
    have hp1 : |p 0| < 1 / (9 * (g : ℝ)) := hp.1
    refine mem_bridgeImage_of_norm_sq_lt hg hε hε' ?_ ?_
    · rw [coordCycle_symm_apply_one, h6]
      rw [e9] at hp1
      linarith
    · rw [LinearIsometryEquiv.norm_map]
      exact hp.2
  have hsymm : MapsTo (bridgeChartSymm g) (twistBall (1 / (9 * g)) (4 + ε))
      (bridgeCore g ε) := by
    intro p hp
    have hslab := plusChartSymm_mem_bridgeSlab hg (himg p hp)
    refine ⟨⟨?_, hslab.2⟩, ?_⟩
    · show |plusChartSymm g (coordCycle.symm p) 1| < 1 / (9 * (g : ℝ))
      rw [← plusChart_apply_one_of_mem_bridgeSlab hg hslab,
        plusChart_plusChartSymm hg (Or.inr (himg p hp)), coordCycle_symm_apply_one]
      exact hp.1
    · show ‖plusChart g (plusChartSymm g (coordCycle.symm p))‖ ^ 2 < 4 + ε
      rw [plusChart_plusChartSymm hg (Or.inr (himg p hp)), LinearIsometryEquiv.norm_map]
      exact hp.2
  have hright : RightInvOn (bridgeChartSymm g) (bridgeChart g)
      (twistBall (1 / (9 * g)) (4 + ε)) := by
    intro p hp
    show coordCycle (plusChart g (plusChartSymm g (coordCycle.symm p))) = p
    rw [plusChart_plusChartSymm hg (Or.inr (himg p hp)), LinearIsometryEquiv.apply_symm_apply]
  refine
    { isOpen := isOpen_bridgeCore hg ε
      isClosed := isClosed_bridgeBand g
      subset := bridgeCore_subset_handleSet hg hε'
      inter_subset := handleSet_inter_bridgeBand_subset hg ε
      mapsTo := fun q hq => ⟨?_, ?_⟩
      mapsTo_symm := hsymm
      leftInvOn := fun q hq => ?_
      rightInvOn := hright
      contDiffOn := coordCycle.contDiff.comp_contDiffOn
        ((contDiffOn_plusChart hg).mono fun q hq =>
          Or.inr (bridgeCore_subset_bridgeSlab hg ε hq))
      contDiffOn_symm := (contDiffOn_plusChartSymm hg).comp coordCycle.symm.contDiff.contDiffOn
        fun p hp => Or.inr (himg p hp)
      pos := by positivity
      le_abs := fun q hq hqC => ?_
      exists_notMem := ?_ }
  · show |coordCycle (plusChart g q) 0| < 1 / (9 * (g : ℝ))
    rw [coordCycle_apply_zero,
      plusChart_apply_one_of_mem_bridgeSlab hg (bridgeCore_subset_bridgeSlab hg ε hq)]
    exact hq.1.1
  · show ‖coordCycle (plusChart g q)‖ ^ 2 < 4 + ε
    rw [LinearIsometryEquiv.norm_map]
    exact hq.2
  · show plusChartSymm g (coordCycle.symm (coordCycle (plusChart g q))) = q
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact plusChartSymm_plusChart hg (Or.inr (bridgeCore_subset_bridgeSlab hg ε hq))
  · show 1 / (12 * (g : ℝ)) ≤ |coordCycle (plusChart g q) 0|
    have hslab := bridgeCore_subset_bridgeSlab hg ε hq
    rw [coordCycle_apply_zero, plusChart_apply_one_of_mem_bridgeSlab hg hslab]
    by_contra hcon
    push Not at hcon
    exact hqC ⟨hcon.le, (abs_sub_lt_of_norm_plusChart_lt hg hε' hslab hq.2).le⟩
  · have e10 : 1 / (10 * (g : ℝ)) = 1 / (g : ℝ) / 10 := by ring
    have hp : EuclideanSpace.single (0 : Fin 3) (1 / (10 * (g : ℝ))) ∈
        twistBall (1 / (9 * g)) (4 + ε) := by
      refine ⟨?_, ?_⟩
      · show |EuclideanSpace.single (0 : Fin 3) (1 / (10 * (g : ℝ))) 0| < 1 / (9 * (g : ℝ))
        rw [PiLp.single_apply, if_pos rfl, e10, e9, abs_of_pos (by positivity)]
        linarith
      · rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, e10]
        nlinarith
    refine ⟨_, hsymm hp, fun hB => ?_⟩
    have hB' : |bridgeChartSymm g (EuclideanSpace.single (0 : Fin 3) (1 / (10 * (g : ℝ)))) 1| ≤
        1 / (12 * (g : ℝ)) := hB.1
    have hval : bridgeChartSymm g (EuclideanSpace.single (0 : Fin 3) (1 / (10 * (g : ℝ)))) 1 =
        1 / (10 * (g : ℝ)) := by
      rw [← plusChart_apply_one_of_mem_bridgeSlab hg
        (bridgeCore_subset_bridgeSlab hg ε (hsymm hp))]
      show plusChart g (plusChartSymm g (coordCycle.symm _)) 1 = _
      rw [plusChart_plusChartSymm hg (Or.inr (himg _ hp)), coordCycle_symm_apply_one,
        PiLp.single_apply, if_pos rfl]
    rw [hval, abs_of_pos (by positivity), h12, e10] at hB'
    linarith

/-- The point `(1, 0, 0)` of the standard surface. -/
theorem single_mem_standard (g : ℕ) : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ standard g := by
  show _ = _
  simp

/-- The point `(1, 0, 0)` lies off the support of the neck twist. -/
theorem single_notMem_neckBand (hg : 2 ≤ g) :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∉ neckBand g := by
  obtain ⟨h0, h2, h3, h6, h12⟩ := twist_consts hg
  intro h
  have h' : |EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0 - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := h
  rw [PiLp.single_apply, if_pos rfl, h6] at h'
  have hc : neckCentre g = -1 + 2 * (1 / (g : ℝ)) := by
    unfold neckCentre
    ring
  rw [hc] at h'
  have := (abs_le.1 h').2
  linarith

/-- The point `(1, 0, 0)` lies off the support of the bridge twist. -/
theorem single_notMem_bridgeBand (hg : 2 ≤ g) :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∉ bridgeBand g := by
  obtain ⟨h0, h2, h3, h6, h12⟩ := twist_consts hg
  obtain ⟨-, -, -, -, e89, -⟩ := cutoff_consts g
  intro h
  have h' : |EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0 - neckCentre g| ≤
      8 / (9 * (g : ℝ)) := h.2
  rw [PiLp.single_apply, if_pos rfl, e89] at h'
  have hc : neckCentre g = -1 + 2 * (1 / (g : ℝ)) := by
    unfold neckCentre
    ring
  rw [hc] at h'
  have := (abs_le.1 h').2
  linarith

/-! ### The twists -/

/-- **The neck twist**: the disc twist of the neighbourhood of the standard handlebody along the
disc in the plane `x = x₀` between the holes `0` and `1`.  In the plus chart it is the rigid
twist `axisTwist (twistAngle (1 / (6 g)))` about the first axis. -/
def neckTwist (hg : 2 ≤ g) (hε : 0 < ε) :
    handleNbhd hg ε ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ handleNbhd hg ε :=
  (isTwistArm_neck hg hε).diffeomorph (isOpen_handleSet hg ε)

/-- **The bridge twist**: the disc twist of the neighbourhood of the standard handlebody along
the disc in the plane `y = 0` between the holes `0` and `1`.  In the plus chart it is the rigid
twist about the second axis, of the same handedness as the neck twist. -/
def bridgeTwist (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    handleNbhd hg ε ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ handleNbhd hg ε :=
  (isTwistArm_bridge hg hε hε').diffeomorph (isOpen_handleSet hg ε)

/-- The neck twist, read in `ℝ³`, is the arm twist of the plus chart over the solid cylinder about
the neck disc. -/
theorem neckTwist_coe (hg : 2 ≤ g) (hε : 0 < ε) (q : handleNbhd hg ε) :
    (neckTwist hg hε q : EuclideanSpace ℝ (Fin 3)) =
      armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) q := rfl

/-- The bridge twist, read in `ℝ³`, is the arm twist of the bridge chart over the solid cylinder
about the bridge disc. -/
theorem bridgeTwist_coe (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (q : handleNbhd hg ε) :
    (bridgeTwist hg hε hε' q : EuclideanSpace ℝ (Fin 3)) =
      armTwist (bridgeCore g ε) (bridgeChart g) (bridgeChartSymm g) (1 / (12 * g)) q := rfl

/-- The neck twist preserves the orientation of `ℝ³`. -/
theorem preserves_neckTwist (hg : 2 ≤ g) (hε : 0 < ε) :
    ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)).Preserves
      ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) (neckTwist hg hε) :=
  (isTwistArm_neck hg hε).preserves_diffeomorph _ _

/-- The bridge twist preserves the orientation of `ℝ³`. -/
theorem preserves_bridgeTwist (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)).Preserves
      ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
      (bridgeTwist hg hε hε') :=
  (isTwistArm_bridge hg hε hε').preserves_diffeomorph _ _

/-- **The Dehn twist along the neck curve** of the standard surface: the restriction of the
neck twist, an orientation-preserving diffeomorphism of the surface. -/
def neckDehnTwist (hg : 2 ≤ g) (hε : 0 < ε) :
    diffeoGroup (standardOrientation g) (∅ : Set (standard g)) :=
  ⟨(isTwistArm_neck hg hε).surface
      (fun _ hq => mem_standard_iff_norm_plusChart hg
        (Or.inl (neckCore_subset_neckSlab hg ε hq)))
      (standard_subset_handleSet hg hε),
    (isTwistArm_neck hg hε).surface_mem_diffeoGroup _ _ (single_mem_standard g)
      (single_notMem_neckBand hg)⟩

/-- **The Dehn twist along the bridge curve** of the standard surface: the restriction of the
bridge twist, an orientation-preserving diffeomorphism of the surface. -/
def bridgeDehnTwist (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    diffeoGroup (standardOrientation g) (∅ : Set (standard g)) :=
  ⟨(isTwistArm_bridge hg hε hε').surface
      (fun q hq => by
        rw [mem_standard_iff_norm_plusChart hg
          (Or.inr (bridgeCore_subset_bridgeSlab hg ε hq))]
        show _ ↔ ‖coordCycle (plusChart g q)‖ ^ 2 = 4
        rw [LinearIsometryEquiv.norm_map])
      (standard_subset_handleSet hg hε),
    (isTwistArm_bridge hg hε hε').surface_mem_diffeoGroup _ _ (single_mem_standard g)
      (single_notMem_bridgeBand hg)⟩

/-- The neck twist of the neighbourhood restricts to the Dehn twist along the neck curve. -/
theorem neckTwist_eq_neckDehnTwist (hg : 2 ≤ g) (hε : 0 < ε) (p : standard g)
    (q : handleNbhd hg ε) (h : (q : EuclideanSpace ℝ (Fin 3)) = p) :
    (neckTwist hg hε q : EuclideanSpace ℝ (Fin 3)) =
      ((neckDehnTwist hg hε : standard g ≃ₜ standard g) p : EuclideanSpace ℝ (Fin 3)) := by
  rw [neckTwist_coe, h]
  rfl

/-- The bridge twist of the neighbourhood restricts to the Dehn twist along the bridge curve. -/
theorem bridgeTwist_eq_bridgeDehnTwist (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (p : standard g) (q : handleNbhd hg ε) (h : (q : EuclideanSpace ℝ (Fin 3)) = p) :
    (bridgeTwist hg hε hε' q : EuclideanSpace ℝ (Fin 3)) =
      ((bridgeDehnTwist hg hε hε' : standard g ≃ₜ standard g) p :
        EuclideanSpace ℝ (Fin 3)) := by
  rw [bridgeTwist_coe, h]
  rfl

/-- The neck twist fixes the points off its support. -/
theorem neckTwist_of_notMem (hg : 2 ≤ g) (hε : 0 < ε) {q : handleNbhd hg ε}
    (hq : (q : EuclideanSpace ℝ (Fin 3)) ∉ neckBand g) : neckTwist hg hε q = q :=
  Subtype.ext ((isTwistArm_neck hg hε).armTwist_of_notMem hq)

/-- The bridge twist fixes the points off its support. -/
theorem bridgeTwist_of_notMem (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {q : handleNbhd hg ε} (hq : (q : EuclideanSpace ℝ (Fin 3)) ∉ bridgeBand g) :
    bridgeTwist hg hε hε' q = q :=
  Subtype.ext ((isTwistArm_bridge hg hε hε').armTwist_of_notMem hq)

/-- The bridge twist preserves the solid cylinder about the bridge disc. -/
theorem bridgeTwist_mem_bridgeCore_iff (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {q : handleNbhd hg ε} :
    (bridgeTwist hg hε hε' q : EuclideanSpace ℝ (Fin 3)) ∈ bridgeCore g ε ↔
      (q : EuclideanSpace ℝ (Fin 3)) ∈ bridgeCore g ε :=
  (isTwistArm_bridge hg hε hε').armTwist_mem_iff

/-- In the chart of the bridge arm, the bridge twist is the rigid twist about the first axis:
in the plus chart it is the rigid twist about the second axis. -/
theorem bridgeChart_bridgeTwist (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {q : handleNbhd hg ε} (hq : (q : EuclideanSpace ℝ (Fin 3)) ∈ bridgeCore g ε) :
    bridgeChart g (bridgeTwist hg hε hε' q) =
      axisTwist (twistAngle (1 / (12 * g))) (bridgeChart g q) :=
  (isTwistArm_bridge hg hε hε').apply_armTwist hq

end Surface.StandardModel

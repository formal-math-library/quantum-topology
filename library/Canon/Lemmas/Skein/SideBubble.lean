/-
A coordinate ball of `ℝ³` that touches a bent handle in a small bubble on its side.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.FlatChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A bubble on the side of a handle

The handle is the solid cylinder `D² × [-1, 1]` of `ℝ³`, bent by a shear in the second coordinate
so that a strip of its wall lies in the plane `y = 0`.  The map `Skein.SideBubble.bubble` is an
oriented coordinate ball which carries the standard cylinder to the side `y ≥ 0` of this plane,
inside the handle, and its outside to the side `y < 0`.  The middle circle of the cylinder thus
lands in the flat strip and bounds a disc there, so it does not go round the handle.  The region
`Skein.SideBubble.region` consists of the wall and of the image of the outside of the cylinder.

## Main results

* `Skein.SideBubble.isOrientedBall_bubble`: the bubble is an oriented coordinate ball.
* `Skein.SideBubble.handle_inter_region`: the handle meets the region in its wall.
* `Skein.SideBubble.apply_one_le_of_mem_interior_region`: the interior of the region lies on the
  side `y ≤ 0`.
* `Skein.SideBubble.sideBand_mem_frontier_iff`: a band across the bubble meets the frontier of
  the region in its two ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SideBubble

/-- The abscissa cut off smoothly outside `|x| ≤ 1/2`. -/
def cut (x : ℝ) : ℝ :=
  x * Real.smoothTransition (2 - 4 * (x * x))

/-- The shift of the shear: `√(1 - x²)` for `|x| ≤ 1/2`, continued smoothly and positively. -/
def bend (x : ℝ) : ℝ :=
  Real.sqrt (1 - cut x * cut x)

/-- The shear `(x, y, z) ↦ (x, y + bend x, z)`. -/
def bendMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 + bend (p 0), p 2]

/-- The inverse of the shear. -/
def bendInv (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 - bend (p 0), p 2]

/-- The bent handle. -/
def handle : Set (EuclideanSpace ℝ (Fin 3)) :=
  bendMap '' {p | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1}

/-- The wall of the bent handle. -/
def wall : Set (EuclideanSpace ℝ (Fin 3)) :=
  bendMap '' {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1}

/-- The middle circle of the wall of the bent handle. -/
def rim : Set (EuclideanSpace ℝ (Fin 3)) :=
  bendMap '' {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0}

/-- The bubble: `(x, y, z)` goes to `e ^ z / 1000` times `(y, 1/4 - x² - y², x)`. -/
def bubble (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 1 * (Real.exp (p 2) / 1000), (1 / 4 - (p 0 * p 0 + p 1 * p 1)) * (Real.exp (p 2) / 1000),
    p 0 * (Real.exp (p 2) / 1000)]

/-- The region: the wall of the bent handle and the image under the bubble of the part of the
standard ball outside the cylinder of radius `1/2`. -/
def region : Set (EuclideanSpace ℝ (Fin 3)) :=
  bubble '' (standardBall \ {p | p 0 * p 0 + p 1 * p 1 ≤ 1 / 4}) ∪ wall

/-- The coordinates of a sheared point. -/
theorem bendMap_apply (p : EuclideanSpace ℝ (Fin 3)) :
    bendMap p 0 = p 0 ∧ bendMap p 1 = p 1 + bend (p 0) ∧ bendMap p 2 = p 2 := by
  simp [bendMap]

/-- The coordinates of a point of the bubble. -/
theorem bubble_apply (p : EuclideanSpace ℝ (Fin 3)) :
    bubble p 0 = p 1 * (Real.exp (p 2) / 1000) ∧
      bubble p 1 = (1 / 4 - (p 0 * p 0 + p 1 * p 1)) * (Real.exp (p 2) / 1000) ∧
      bubble p 2 = p 0 * (Real.exp (p 2) / 1000) := by
  simp [bubble]

/-- The inverse shear undoes the shear. -/
theorem bendInv_bendMap (p : EuclideanSpace ℝ (Fin 3)) : bendInv (bendMap p) = p := by
  ext i
  fin_cases i <;> simp [bendInv, bendMap]

/-- The cut-off abscissa has absolute value less than `1`. -/
theorem cut_mul_cut_lt_one (x : ℝ) : cut x * cut x < 1 := by
  rcases le_total (2 : ℝ) (4 * (x * x)) with h | h
  · simp [cut, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * (x * x) ≤ 0)]
  · have h0 := Real.smoothTransition.nonneg (2 - 4 * (x * x))
    have h1 := Real.smoothTransition.le_one (2 - 4 * (x * x))
    unfold cut
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_le_mul h1 h1 h0 zero_le_one,
      mul_self_nonneg x]

/-- The shift is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  have hc : ContDiff ℝ ∞ cut :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact (contDiff_const.sub (hc.mul hc)).sqrt fun x => (sub_pos.2 (cut_mul_cut_lt_one x)).ne'

/-- For `|x| ≤ 1/2` the shift is `√(1 - x²)`: its square is `1 - x²` and it is at least `4/5`. -/
theorem bend_spec {x : ℝ} (hx : |x| ≤ 1 / 2) :
    bend x * bend x = 1 - x * x ∧ 4 / 5 ≤ bend x := by
  have hx2 : x * x ≤ 1 / 4 := by nlinarith [abs_nonneg x, abs_mul_abs_self x]
  have hcut : cut x = x := by
    simp [cut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * (x * x))]
  have h : bend x * bend x = 1 - x * x := by
    rw [bend, Real.mul_self_sqrt (sub_pos.2 (cut_mul_cut_lt_one x)).le, hcut]
  refine ⟨h, ?_⟩
  nlinarith [Real.sqrt_nonneg (1 - cut x * cut x), show bend x = Real.sqrt _ from rfl]

/-- The shear is smooth. -/
theorem contDiff_bendMap : ContDiff ℝ ∞ bendMap := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i
      := fun i => contDiff_euclidean.1 contDiff_id i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [bendMap] using hk 0
  · simpa [bendMap] using (hk 1).add (contDiff_bend.comp (hk 0))
  · simpa [bendMap] using hk 2

/-- The inverse shear is smooth. -/
theorem contDiff_bendInv : ContDiff ℝ ∞ bendInv := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i
      := fun i => contDiff_euclidean.1 contDiff_id i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [bendInv] using hk 0
  · simpa [bendInv] using (hk 1).sub (contDiff_bend.comp (hk 0))
  · simpa [bendInv] using hk 2

/-- The shear has injective differential within the solid cylinder. -/
theorem injective_mfderivWithin_bendMap {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1}) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) bendMap
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} p) :=
  injective_mfderivWithin_of_leftInverse
    ((contDiff_bendMap.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (contDiff_bendInv.contMDiff.mdifferentiableAt (by simp)) bendInv_bendMap
    (SlabBand.uniqueMDiffOn_solidCylinder p hp)

/-- A point of the bent handle near the plane `x = 0` has nonnegative second coordinate. -/
theorem apply_one_nonneg_of_mem_handle {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ handle)
    (h0 : |q 0| ≤ 1 / 2) :
    0 ≤ q 1 := by
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hq
  obtain ⟨e0, e1, -⟩ := bendMap_apply p
  rw [e0] at h0
  rw [e1]
  obtain ⟨hb, hb'⟩ := bend_spec h0
  nlinarith

/-- A point of `ℝ³` with `|x| ≤ 1/2`, `0 ≤ y ≤ 1` and `|z| ≤ 1` lies in the bent handle. -/
theorem mem_handle {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 1 / 2) (h1 : q 1 ∈ Icc (0 : ℝ) 1)
    (h2 : |q 2| ≤ 1) :
    q ∈ handle := by
  obtain ⟨hb, hb'⟩ := bend_spec h0
  refine ⟨bendInv q, ⟨?_, by simpa [bendInv] using h2⟩, ?_⟩
  · simp only [bendInv, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_nonneg h1.1 (by linarith [h1.2] : (0 : ℝ) ≤ 2 * bend (q 0) - q 1)]
  · ext i
    fin_cases i <;> simp [bendInv, bendMap]

/-- The exponential of a height in `[-3, 3]` is at most `27`. -/
theorem exp_le {z : ℝ} (hz : |z| ≤ 3) : Real.exp z ≤ 27 := by
  refine (Real.exp_le_exp.2 ((abs_le.1 hz).2)).trans ?_
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3).trans ?_
  norm_num

/-- The bubble is injective. -/
theorem bubble_injective : Function.Injective bubble := by
  intro p q h
  obtain ⟨a0, a1, a2⟩ := bubble_apply p
  obtain ⟨b0, b1, b2⟩ := bubble_apply q
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [a0, a1, a2, b0, b1, b2] at h0 h1 h2
  set e := Real.exp (p 2) / 1000 with he
  set e' := Real.exp (q 2) / 1000 with he'
  have hep : 0 < e := by positivity
  have hep' : 0 < e' := by positivity
  -- the square of the distance from the axis, scaled, determines the height
  have hR : (p 0 * p 0 + p 1 * p 1) * (e * e) = (q 0 * q 0 + q 1 * q 1) * (e' * e') := by
    linear_combination (p 0 * e + q 0 * e') * h2 + (p 1 * e + q 1 * e') * h0
  have hee : e = e' := by
    have key : (e - e') * (e * e' / 4 + (p 0 * p 0 + p 1 * p 1) * (e * e)) = 0 := by
      linear_combination (e * e') * h1 + e * hR
    rcases mul_eq_zero.1 key with h3 | h3
    · linarith
    · nlinarith [mul_pos hep hep', mul_self_nonneg (p 0 * e), mul_self_nonneg (p 1 * e)]
  have hexp : Real.exp (p 2) = Real.exp (q 2) := by linarith [he, he']
  ext i
  fin_cases i
  · show p 0 = q 0
    exact mul_right_cancel₀ hep.ne' (by rw [h2, hee])
  · show p 1 = q 1
    exact mul_right_cancel₀ hep.ne' (by rw [h0, hee])
  · show p 2 = q 2
    exact Real.exp_injective hexp

/-- The bubble is smooth. -/
theorem contDiff_bubble : ContDiff ℝ ∞ bubble := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i
      := fun i => contDiff_euclidean.1 contDiff_id i
  have he : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.exp (p 2) / 1000 :=
    ((hk 2).exp).div_const _
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [bubble] using (hk 1).mul he
  · simpa [bubble] using
      (contDiff_const.sub (((hk 0).mul (hk 0)).add ((hk 1).mul (hk 1)))).mul he
  · simpa [bubble] using (hk 0).mul he

/-- The three components of the differential of the bubble. -/
theorem fderiv_bubble_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bubble p v 0 = Real.exp (p 2) / 1000 * (v 1 + p 1 * v 2) ∧
      fderiv ℝ bubble p v 1 = Real.exp (p 2) / 1000 *
        (-2 * p 0 * v 0 - 2 * p 1 * v 1 + (1 / 4 - (p 0 * p 0 + p 1 * p 1)) * v 2) ∧
      fderiv ℝ bubble p v 2 = Real.exp (p 2) / 1000 * (v 0 + p 0 * v 2) := by
  have hd : DifferentiableAt ℝ bubble p := contDiff_bubble.differentiable (by simp) p
  have hc := fun k => ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : ∀ k : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have he := ((hp 2).exp).mul_const (1000 : ℝ)⁻¹
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => bubble y 0) _ p :=
    ((hp 1).mul he).congr_of_eventuallyEq (.of_forall fun y => by simp [bubble, div_eq_mul_inv])
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => bubble y 1) _ p :=
    (((((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).const_sub (1 / 4)).mul he).congr_of_eventuallyEq
      (.of_forall fun y => by simp [bubble, div_eq_mul_inv])
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => bubble y 2) _ p :=
    ((hp 0).mul he).congr_of_eventuallyEq (.of_forall fun y => by simp [bubble, div_eq_mul_inv])
  have k0 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hc 0).unique h0)
  have k1 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hc 1).unique h1)
  have k2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hc 2).unique h2)
  simp at k0 k1 k2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination k0
  · linear_combination k1
  · linear_combination k2

/-- The bubble preserves the standard orientation of `ℝ³`. -/
theorem preserves_bubble :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) bubble := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, (fderiv_bubble_apply x _).1, (fderiv_bubble_apply x _).2.1,
    (fderiv_bubble_apply x _).2.2]
  simp
  set e := Real.exp (x 2) / 1000 with he
  have hep : 0 < e := by positivity
  have hq : 0 < e ^ 3 * (1 / 4 + (x 0 * x 0 + x 1 * x 1)) :=
    mul_pos (pow_pos hep 3) (by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)])
  refine hq.trans_eq ?_
  ring

/-- The bubble is an oriented coordinate ball. -/
theorem isOrientedBall_bubble : IsOrientedBall (Manifold.Orientation.euclidean 3) bubble :=
  ⟨contDiff_bubble.contMDiff, preserves_bubble, bubble_injective.injOn⟩

/-- The bubble is an open map. -/
theorem isOpenMap_bubble : IsOpenMap bubble :=
  (isLocalDiffeomorph_of_preserves isOrientedBall_bubble.1 isOrientedBall_bubble.2.1).isOpenMap

/-- The cylinder in the standard ball goes into the handle. -/
theorem bubble_mem_handle {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (hc : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4) :
    bubble p ∈ handle := by
  obtain ⟨e0, e1, e2⟩ := bubble_apply p
  have he := exp_le (hp 2)
  have hpos := Real.exp_pos (p 2)
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  refine mem_handle ?_ ⟨?_, ?_⟩ ?_
  · rw [e0, abs_le]
    constructor <;> nlinarith
  · rw [e1]
    exact mul_nonneg (sub_nonneg.2 hc) (by positivity)
  · rw [e1]
    nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  · rw [e2, abs_le]
    constructor <;> nlinarith

/-- A point outside the cylinder with bounded coordinates goes to the side `y < 0`, off the
handle. -/
theorem bubble_notMem_handle {p : EuclideanSpace ℝ (Fin 3)} (h1 : |p 1| ≤ 3) (h2 : |p 2| ≤ 3)
    (hc : 1 / 4 < p 0 * p 0 + p 1 * p 1) : bubble p 1 < 0 ∧ bubble p ∉ handle := by
  obtain ⟨e0, e1, -⟩ := bubble_apply p
  have hneg : bubble p 1 < 0 := by
    rw [e1]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨hneg, fun h => ?_⟩
  have he := exp_le h2
  have hpos := Real.exp_pos (p 2)
  have h1' := abs_le.1 h1
  have := apply_one_nonneg_of_mem_handle h (by rw [e0, abs_le]; constructor <;> nlinarith)
  linarith

/-- The wall is part of the handle. -/
theorem wall_subset_handle : wall ⊆ handle :=
  image_mono fun _ hp => ⟨hp.1.le, hp.2⟩

/-- The handle meets the region exactly in its wall. -/
theorem handle_inter_region : handle ∩ region = wall := by
  refine subset_antisymm ?_ fun q hq => ⟨wall_subset_handle hq, Or.inr hq⟩
  rintro q ⟨hq, ⟨p, hp, rfl⟩ | hw⟩
  · exact absurd hq (bubble_notMem_handle (hp.1 1) (hp.1 2) (not_le.1 hp.2)).2
  · exact hw

/-- The wall has empty interior. -/
theorem interior_wall : interior wall = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := interior_subset hq
  have hc : Continuous fun l : ℝ =>
      bendMap (!₂[l * p 0, l * p 1, p 2] : EuclideanSpace ℝ (Fin 3)) :=
      
    contDiff_bendMap.continuous.comp (by fun_prop)
  have h1 : (!₂[1 * p 0, 1 * p 1, p 2] : EuclideanSpace ℝ (Fin 3)) = p := by
    ext i
    fin_cases i <;> simp
  have hev : ∀ᶠ l in 𝓝 (1 : ℝ), bendMap (!₂[l * p 0, l * p 1, p 2] : EuclideanSpace ℝ (Fin 3))
      ∈ interior wall :=
    hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rw [h1]; exact hq))
  obtain ⟨l, hl, hl1⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ l in 𝓝[>] (1 : ℝ), _).exists
  obtain ⟨p', ⟨hp', -⟩, he⟩ := interior_subset hl
  have hp'' := bendInv_bendMap p'
  rw [he, bendInv_bendMap] at hp''
  rw [← hp''] at hp'
  have e : l * l * (p 0 * p 0 + p 1 * p 1) = 1 := by
    refine Eq.trans ?_ hp'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hp, mul_one] at e
  have hl2 : 1 < l := hl1
  nlinarith

/-- The interior of the region lies in the half-space `y ≤ 0`. -/
theorem apply_one_le_of_mem_interior_region {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ interior region) : q 1 ≤ 0 := by
  by_contra h
  have hsub : interior region ∩ {x | 0 < x 1} ⊆ wall := by
    rintro x ⟨hx, hx1⟩
    rcases interior_subset hx with ⟨p, hp, rfl⟩ | hw
    · exact absurd hx1 (not_lt.2 (bubble_notMem_handle (hp.1 1) (hp.1 2) (not_le.1 hp.2)).1.le)
    · exact hw
  have := interior_maximal hsub
    (isOpen_interior.inter (isOpen_lt continuous_const (SlabBand.continuous_apply 1)))
    ⟨hq, not_le.1 h⟩
  rwa [interior_wall] at this

/-- The band around the graph of `f` over `[-3, 3]`, seen through the bubble. -/
def sideBand (f : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bubble !₂[6 * p.1 - 3, p.2 / 4 + f (6 * p.1 - 3), 0]

/-- A left inverse of a band across the bubble. -/
def sideBandInv (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((1000 * q 2 + 3) / 6, 4 * (1000 * q 0 - f (1000 * q 2)))

/-- The left inverse recovers the parameters of a band. -/
theorem sideBandInv_sideBand (f : ℝ → ℝ) (p : ℝ × ℝ) : sideBandInv f (sideBand f p) = p := by
  obtain ⟨s, t⟩ := p
  have e : (1000 : ℝ) * ((6 * s - 3) * (1 / 1000)) = 6 * s - 3 := by ring
  simp [sideBandInv, sideBand, bubble]
  constructor <;> ring_nf

/-- A band is smooth. -/
theorem contDiff_sideBand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sideBand f) := by
  refine contDiff_bubble.comp ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- A band has injective differential within the rectangle. -/
theorem injective_mfderivWithin_sideBand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sideBand f)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2
      := contDiff_euclidean.1 contDiff_id 2
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0
      := contDiff_euclidean.1 contDiff_id 0
  have hinv : ContDiff ℝ ∞ (sideBandInv f) :=
    ((((contDiff_const.mul h2).add contDiff_const)).div_const 6).prodMk
      (contDiff_const.mul ((contDiff_const.mul h0).sub (hf.comp (contDiff_const.mul h2))))
  exact injective_mfderivWithin_of_leftInverse
    (((contDiff_sideBand hf).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (hinv.contMDiff.mdifferentiableAt (by simp)) (sideBandInv_sideBand f)
    (SlabBand.uniqueMDiffOn_rect p hp)

/-- A band around the graph of a function that is small and stays off the cylinder lies in the
part of the ball outside the cylinder. -/
theorem mem_ball_diff {f : ℝ → ℝ} (hf1 : ∀ x, |f x| ≤ 1)
    (hoff : ∀ x y, |y - f x| ≤ 1 / 4 → 1 / 4 < x * x + y * y) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (!₂[6 * p.1 - 3, p.2 / 4 + f (6 * p.1 - 3), 0] : EuclideanSpace ℝ (Fin 3)) ∈
      standardBall \ {q | q 0 * q 0 + q 1 * q 1 ≤ 1 / 4} := by
  obtain ⟨hs, ht⟩ := hp
  have h := abs_le.1 (hf1 (6 * p.1 - 3))
  refine ⟨fun k => ?_, fun hc => ?_⟩
  · fin_cases k <;> simp [abs_le] <;>
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, h.1, h.2]
  · have := hoff (6 * p.1 - 3) (p.2 / 4 + f (6 * p.1 - 3))
      (by rw [add_sub_cancel_right, abs_le]; constructor <;> linarith [ht.1, ht.2])
    simp at hc
    linarith

/-- A band meets the frontier of the region exactly in its two ends, at which the function
vanishes. -/
theorem sideBand_mem_frontier_iff {f : ℝ → ℝ} (hf1 : ∀ x, |f x| ≤ 1)
    (hoff : ∀ x y, |y - f x| ≤ 1 / 4 → 1 / 4 < x * x + y * y) (hl : f (-3) = 0) (hr : f 3 = 0)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    sideBand f p ∈ region ∧ (sideBand f p ∈ frontier region ↔ p.1 = 0 ∨ p.1 = 1) := by
  obtain ⟨hs, ht⟩ := hp
  have hmem : sideBand f p ∈ region :=
    Or.inl (mem_image_of_mem _ (mem_ball_diff hf1 hoff ⟨hs, ht⟩))
  refine ⟨hmem, fun h => ?_, fun h => ⟨subset_closure hmem, fun hi => ?_⟩⟩
  · by_contra hne
    rw [not_or] at hne
    have hq := mem_ball_diff hf1 hoff ⟨hs, ht⟩
    have hfb := abs_le.1 (hf1 (6 * p.1 - 3))
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | (|q 0| < 3 ∧ |q 1| < 3 ∧ |q 2| < 3) ∧
        1 / 4 < q 0 * q 0 + q 1 * q 1} := by
      have hk := fun i => SlabBand.continuous_apply i
      exact ((isOpen_lt ((hk 0).abs) continuous_const).inter
        ((isOpen_lt ((hk 1).abs) continuous_const).inter
          (isOpen_lt ((hk 2).abs) continuous_const))).inter
        (isOpen_lt continuous_const (((hk 0).mul (hk 0)).add ((hk 1).mul (hk 1))))
    refine SlabBand.notMem_frontier_of_isOpen (isOpenMap_bubble _ hopen) ?_
      (mem_image_of_mem bubble ⟨⟨?_, ?_, ?_⟩, not_le.1 hq.2⟩) h
    · rintro _ ⟨q, ⟨⟨a, b, c⟩, d⟩, rfl⟩
      exact Or.inl ⟨q, ⟨fun k => by fin_cases k <;> first | exact a.le | exact b.le | exact c.le,
        not_le.2 d⟩, rfl⟩
    · simp [abs_lt]
      exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), by
        linarith [lt_of_le_of_ne hs.2 hne.2]⟩
    · simp [abs_lt]
      constructor <;> linarith [ht.1, ht.2, hfb.1, hfb.2]
    · simp
  · have hf0 : f (6 * p.1 - 3) = 0 := by
      rcases h with h | h <;> rw [h] <;> norm_num [hl, hr]
    set a := 6 * p.1 - 3 with ha
    have ha3 : |a| = 3 := by
      rcases h with h | h <;> norm_num [ha, h]
    have hc : Continuous fun d : ℝ =>
        bubble (!₂[a * (1 + d), p.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_bubble.continuous.comp (by fun_prop)
    have hev : ∀ᶠ d in 𝓝 (0 : ℝ), bubble (!₂[a * (1 + d), p.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))
        ∈ region := by
      refine Filter.mem_of_superset
        (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_))
        (preimage_mono interior_subset)
      simpa [sideBand, hf0, ← ha] using hi
    obtain ⟨d, hd, hd0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ d in 𝓝[>] (0 : ℝ), _).exists
    have hd0' : 0 < d := hd0
    rcases hd with ⟨q, hq, he⟩ | hw
    · have := bubble_injective he
      have h0 := hq.1 0
      rw [this] at h0
      simp [abs_mul, ha3, abs_of_pos (by linarith : (0 : ℝ) < 1 + d)] at h0
      linarith
    · refine (bubble_notMem_handle ?_ ?_ ?_).2 (wall_subset_handle hw)
      · simp [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · simp
      · simp
        nlinarith [abs_mul_abs_self a, mul_self_nonneg (p.2), sq_nonneg d]

end Skein.SideBubble

import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The reading map of a slice box

Off a core region the unit circle of the slice is pulled onto the axis: the radius is lowered by
one near the slice, and the height is then spread so that a small half circle about a point of the
axis becomes the segment of heights less than one half. The map is the identity off a compact set.

## Main definitions

* `Canon.SliceBox.move`, `Canon.SliceBox.boxCore`, `Canon.SliceBox.boxSupp`

## Main results

* `Canon.SliceBox.move_local`, `Canon.SliceBox.injOn_move`, `Canon.SliceBox.exists_move_eq`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SliceBox

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- One near the slice, zero two units away. -/
def window (u : ℝ) : ℝ := Real.smoothTransition ((4 - u ^ 2) / 3)

/-- The amount by which the radius is lowered: one up to radius two, zero from radius three. -/
def drop (r : ℝ) : ℝ := 1 - Real.smoothTransition (r - 2)

/-- The lowered radius. -/
def height (u r : ℝ) : ℝ := r - window u * drop r

/-- The ratio of the lowered radius to the radius. -/
def factor (u r : ℝ) : ℝ := 1 - window u * drop r / r

/-- The distance to the axis. -/
def radius (x : E3) : ℝ := √(x 1 ^ 2 + x 2 ^ 2)

/-- Lowering the radius. -/
def shrink (x : E3) : E3 :=
  WithLp.toLp 2 ![x 0, factor (x 0) (radius x) * x 1, factor (x 0) (radius x) * x 2]

/-- One half near zero, the identity from five on. -/
def pinch (s : ℝ) : ℝ := 1 / 2 + (s - 1 / 2) * Real.smoothTransition (s - 4)

/-- The spread height at squared radius `q`. -/
def spreadCoord (q u : ℝ) : ℝ := u * (pinch √(u ^ 2 + q) / √(u ^ 2 + q))

/-- Spreading the height. -/
def spread (y : E3) : E3 :=
  WithLp.toLp 2 ![spreadCoord (y 1 ^ 2 + y 2 ^ 2) (y 0), y 1, y 2]

/-- The reading map. -/
def move (x : E3) : E3 := spread (shrink x)

/-- The region that is not read. -/
def boxCore : Set E3 := {x | x 0 ^ 2 ≤ 25 ∧ height (x 0) (radius x) ≤ (1 - window (x 0)) / 3}

/-- Outside this set the reading map is the identity. -/
def boxSupp : Set E3 := {x | x 0 ^ 2 ≤ 36 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 36}

theorem window_nonneg (u : ℝ) : 0 ≤ window u := Real.smoothTransition.nonneg _
theorem window_le_one (u : ℝ) : window u ≤ 1 := Real.smoothTransition.le_one _
theorem drop_nonneg (r : ℝ) : 0 ≤ drop r := sub_nonneg.2 (Real.smoothTransition.le_one _)
theorem drop_le_one (r : ℝ) : drop r ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)

theorem window_eq_zero {u : ℝ} (h : 4 ≤ u ^ 2) : window u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem window_eq_one {u : ℝ} (h : u ^ 2 ≤ 1) : window u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem drop_eq_one {r : ℝ} (h : r ≤ 2) : drop r = 1 := by
  rw [drop, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem drop_eq_zero {r : ℝ} (h : 3 ≤ r) : drop r = 0 := by
  rw [drop, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem height_le (u r : ℝ) : height u r ≤ r :=
  sub_le_self _ (mul_nonneg (window_nonneg u) (drop_nonneg r))

theorem sub_one_le_height (u r : ℝ) : r - 1 ≤ height u r :=
  sub_le_sub_left (mul_le_one₀ (window_le_one u) (drop_nonneg r) (drop_le_one r)) r

theorem half_le_pinch (s : ℝ) : 1 / 2 ≤ pinch s := by
  rcases le_total s 4 with h | h
  · simp [pinch, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem pinch_le {s : ℝ} (h : 1 / 2 ≤ s) : pinch s ≤ s := by
  have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (s - 4))
    (sub_nonneg.2 h)
  rw [pinch]
  linarith

theorem pinch_eq_self {s : ℝ} (h : 5 ≤ s) : pinch s = s := by
  rw [pinch, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem pinch_eq_half {s : ℝ} (h : s ≤ 4) : pinch s = 1 / 2 := by
  simp [pinch, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

theorem differentiable_smoothTransition : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)

theorem exists_hasDerivAt_pinch (s : ℝ) : ∃ d, 0 ≤ d ∧ HasDerivAt pinch d s := by
  refine ⟨Real.smoothTransition (s - 4) + (s - 1 / 2) * deriv Real.smoothTransition (s - 4), ?_, ?_⟩
  · rcases le_total (1 / 2) s with h | h
    · exact add_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (by linarith) Real.smoothTransition.monotone.deriv_nonneg)
    · have he : Real.smoothTransition =ᶠ[𝓝 (s - 4)] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show s - 4 < 0 by linarith)] with t ht
          using Real.smoothTransition.zero_of_nonpos ht.le
      simp [he.deriv_eq, Real.smoothTransition.zero_of_nonpos (show s - 4 ≤ 0 by linarith)]
  · have h : HasDerivAt (fun t => Real.smoothTransition (t - 4))
        (deriv Real.smoothTransition (s - 4)) s :=
      (differentiable_smoothTransition _).hasDerivAt.comp_sub_const s 4
    have h' := (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).mul h).const_add (1 / 2 : ℝ)
    exact h'.congr_deriv (by simp)

theorem exists_hasDerivAt_spreadCoord {q : ℝ} (hq : 0 < q) (u : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (spreadCoord q) d u := by
  obtain ⟨g, hg, hgd⟩ := exists_hasDerivAt_pinch √(u ^ 2 + q)
  have hpos : 0 < u ^ 2 + q := by positivity
  have hs : 0 < √(u ^ 2 + q) := Real.sqrt_pos.2 hpos
  have hsq : HasDerivAt (fun t : ℝ => √(t ^ 2 + q)) (u / √(u ^ 2 + q)) u := by
    have := (((hasDerivAt_id u).fun_pow 2).add_const q).sqrt hpos.ne'
    refine this.congr_deriv ?_
    simp
    field_simp
  have hder : HasDerivAt (spreadCoord q) (1 * (pinch √(u ^ 2 + q) / √(u ^ 2 + q)) +
      u * ((g * (u / √(u ^ 2 + q)) * √(u ^ 2 + q) - pinch √(u ^ 2 + q) * (u / √(u ^ 2 + q))) /
        √(u ^ 2 + q) ^ 2)) u :=
    (hasDerivAt_id u).mul ((HasDerivAt.comp (h := fun t : ℝ => √(t ^ 2 + q)) u hgd hsq).fun_div
      hsq hs.ne')
  refine ⟨_, ?_, hder⟩
  set s := √(u ^ 2 + q)
  have hs2 : s ^ 2 = u ^ 2 + q := Real.sq_sqrt hpos.le
  have hp := half_le_pinch s
  rw [show 1 * (pinch s / s) + u * ((g * (u / s) * s - pinch s * (u / s)) / s ^ 2) =
    (pinch s * (s ^ 2 - u ^ 2) + g * u ^ 2 * s) / s ^ 3 by field_simp; ring, hs2,
      add_sub_cancel_left]
  have : 0 ≤ g * u ^ 2 * s := by positivity
  have : 0 < pinch s * q := mul_pos (by linarith) hq
  positivity

theorem strictMono_spreadCoord {q : ℝ} (hq : 0 < q) : StrictMono (spreadCoord q) :=
  strictMono_of_deriv_pos fun u => by
    obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_spreadCoord hq u
    rw [hdd.deriv]
    exact hd

theorem hasDerivAt_drop (r : ℝ) :
    HasDerivAt drop (-deriv Real.smoothTransition (r - 2)) r :=
  ((differentiable_smoothTransition _).hasDerivAt.comp_sub_const r 2).const_sub 1

theorem strictMono_height (u : ℝ) : StrictMono (height u) :=
  strictMono_of_deriv_pos fun r => by
    have h : HasDerivAt (height u) (1 - window u * -deriv Real.smoothTransition (r - 2)) r :=
      (hasDerivAt_id r).sub ((hasDerivAt_drop r).const_mul (window u))
    rw [h.deriv]
    nlinarith [mul_nonneg (window_nonneg u)
      (Real.smoothTransition.monotone.deriv_nonneg (x := r - 2))]

theorem height_eq_factor_mul {u r : ℝ} (hr : r ≠ 0) : factor u r * r = height u r := by
  rw [factor, height, sub_mul, one_mul, div_mul_cancel₀ _ hr]

theorem radius_sq (x : E3) : radius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)

theorem radius_nonneg (x : E3) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

theorem continuous_height : Continuous fun p : ℝ × ℝ => height p.1 p.2 := by
  have := Real.smoothTransition.continuous
  unfold height window drop
  fun_prop

/-- Two kinds of points off the core: far out along the axis, or with positive lowered radius. -/
theorem notMem_boxCore {x : E3} (hx : x ∉ boxCore) :
    25 < x 0 ^ 2 ∨ 0 < radius x ∧ 0 < height (x 0) (radius x) ∧
      (1 - window (x 0)) / 3 < height (x 0) (radius x) := by
  rcases lt_or_ge 25 (x 0 ^ 2) with h | h
  · exact .inl h
  · have h' : (1 - window (x 0)) / 3 < height (x 0) (radius x) := not_le.1 fun h' => hx ⟨h, h'⟩
    have h0 : 0 ≤ (1 - window (x 0)) / 3 := by linarith [window_le_one (x 0)]
    exact .inr ⟨(h0.trans_lt h').trans_le (height_le _ _), h0.trans_lt h', h'⟩

theorem shrink_eq_self {x : E3} (h : window (x 0) * drop (radius x) = 0) : shrink x = x := by
  ext i
  fin_cases i <;> simp [shrink, factor, h]

theorem spread_eq_self {y : E3} (h : 25 ≤ y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) : spread y = y := by
  have hs : 5 ≤ √(y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) := Real.le_sqrt_of_sq_le (by linarith)
  ext i
  fin_cases i <;> simp [spread, spreadCoord, pinch_eq_self hs, div_self (show
    √(y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) ≠ 0 by linarith)]

theorem move_eq_self_of_far {x : E3} (h : 25 < x 0 ^ 2) : move x = x := by
  rw [move, shrink_eq_self (by rw [window_eq_zero (by linarith)]; ring)]
  exact spread_eq_self (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])

/-- Outside the support the reading map is the identity. -/
theorem move_eq_self {x : E3} (h : x ∉ boxSupp) : move x = x := by
  simp only [boxSupp, mem_ofPred_eq, not_and_or, not_le] at h
  rcases h with h | h
  · exact move_eq_self_of_far (by linarith)
  · have hr : 6 ≤ radius x := Real.le_sqrt_of_sq_le (by linarith)
    rw [move, shrink_eq_self (by rw [drop_eq_zero (by linarith)]; ring)]
    exact spread_eq_self (by nlinarith [sq_nonneg (x 0)])

theorem radial_shrink (x : E3) :
    shrink x 1 ^ 2 + shrink x 2 ^ 2 = (factor (x 0) (radius x) * radius x) ^ 2 := by
  simp only [shrink, Matrix.cons_val]
  rw [mul_pow _ (radius x), radius_sq]
  ring

theorem radial_move (x : E3) :
    move x 1 ^ 2 + move x 2 ^ 2 = (factor (x 0) (radius x) * radius x) ^ 2 := by
  rw [← radial_shrink x]
  simp [move, spread]

theorem contDiffAt_shrink {x : E3} (h : 25 < x 0 ^ 2 ∨ 0 < radius x) :
    ContDiffAt ℝ ∞ shrink x := by
  rcases h with h | h
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun z : E3 => z 0 ^ 2)
      ).mem_nhds h] with z hz
    exact shrink_eq_self (by
      rw [window_eq_zero (by linarith [show (25 : ℝ) < z 0 ^ 2 from hz])]; ring)
  · have hc : ∀ i, ContDiffAt ℝ ∞ (fun z : E3 => z i) x :=
      fun i => (by fun_prop : ContDiff ℝ ∞ fun z : E3 => z i).contDiffAt
    have hrad : ContDiffAt ℝ ∞ radius x :=
      ContDiffAt.sqrt (((hc 1).pow 2).add ((hc 2).pow 2))
        (by rw [← radius_sq]; exact pow_ne_zero 2 h.ne')
    have hw : ContDiffAt ℝ ∞ (fun z : E3 => window (z 0)) x :=
      Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_const.sub ((hc 0).pow 2)).div_const _)
    have hd : ContDiffAt ℝ ∞ (fun z : E3 => drop (radius z)) x :=
      contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp x (hrad.sub contDiffAt_const))
    have hf : ContDiffAt ℝ ∞ (fun z : E3 => factor (z 0) (radius z)) x :=
      contDiffAt_const.sub ((hw.mul hd).div hrad h.ne')
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [shrink] using hc 0
    · simpa [shrink] using hf.mul (hc 1)
    · simpa [shrink] using hf.mul (hc 2)

theorem contDiffAt_spread {y : E3} (h : 0 < y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) :
    ContDiffAt ℝ ∞ spread y := by
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun z : E3 => z i) y :=
    fun i => (by fun_prop : ContDiff ℝ ∞ fun z : E3 => z i).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun z : E3 => √(z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2))) y :=
    ContDiffAt.sqrt (((hc 0).pow 2).add (((hc 1).pow 2).add ((hc 2).pow 2))) h.ne'
  have hp : ContDiffAt ℝ ∞ (fun z : E3 => pinch √(z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2))) y :=
    contDiffAt_const.add ((hs.sub contDiffAt_const).mul
      (Real.smoothTransition.contDiffAt.comp y (hs.sub contDiffAt_const)))
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [spread, spreadCoord] using (hc 0).mul (hp.div hs (Real.sqrt_pos.2 h).ne')
  · simpa [spread] using hc 1
  · simpa [spread] using hc 2

theorem fderiv_coord {f : E3 → E3} {y : E3} (hf : DifferentiableAt ℝ f y) (v : E3) (i : Fin 3) :
    fderiv ℝ f y v i = fderiv ℝ (fun z => f z i) y v :=
  (DFunLike.congr_fun (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp y
    hf.hasFDerivAt).fderiv) v).symm

/-- The determinant of a linear map of space from its values on the basis. -/
theorem det_eq_entries (f : E3 →ₗ[ℝ] E3) (c : Fin 3 → Fin 3 → ℝ)
    (hc : ∀ i j, f (EuclideanSpace.single j 1) i = c i j) :
    LinearMap.det f = Matrix.det (Matrix.of c) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, hc]

theorem det_spread_pos {y : E3} (h : 0 < y 1 ^ 2 + y 2 ^ 2) :
    0 < LinearMap.det (fderiv ℝ spread y).toLinearMap := by
  have hd : DifferentiableAt ℝ spread y :=
    (contDiffAt_spread (add_pos_of_nonneg_of_pos (sq_nonneg _) h)).differentiableAt (by simp)
  obtain ⟨d, hdp, hder⟩ := exists_hasDerivAt_spreadCoord h (y 0)
  have h0 : fderiv ℝ spread y (EuclideanSpace.single 0 1) 0 = d := by
    rw [fderiv_coord hd]
    have hl : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add y
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ =>
      y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (0 : ℝ)
      (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).differentiableAt.comp y hd).hasFDerivAt)
      hl (by simp)
    have h2 : HasDerivAt (fun t : ℝ => spreadCoord (y 1 ^ 2 + y 2 ^ 2) (y 0 + t)) d 0 :=
      HasDerivAt.comp_const_add (y 0) 0 (by simpa using hder)
    refine h1.unique ?_
    simpa [spread, Function.comp_def] using h2
  have hi : ∀ i : Fin 3, i ≠ 0 → ∀ j,
      fderiv ℝ spread y (EuclideanSpace.single j 1) i = if i = j then 1 else 0 := fun i hi j => by
    rw [fderiv_coord hd, show (fun z => spread z i) = (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) from
      funext fun z => by fin_cases i <;> simp_all [spread]]
    rw [ContinuousLinearMap.fderiv]
    simp
  rw [det_eq_entries _ (fun i j => fderiv ℝ spread y (EuclideanSpace.single j 1) i)
    fun i j => rfl, Matrix.det_fin_three]
  simp [h0, hi 1 (by decide), hi 2 (by decide), hdp]

theorem det_shrink_pos {x : E3} (hr : 0 < radius x) (hh : 0 < height (x 0) (radius x)) :
    0 < LinearMap.det (fderiv ℝ shrink x).toLinearMap := by
  have hd : DifferentiableAt ℝ shrink x := (contDiffAt_shrink (.inr hr)).differentiableAt (by simp)
  set l := factor (x 0) (radius x)
  have hl : 0 < l := pos_of_mul_pos_left (height_eq_factor_mul hr.ne' ▸ hh) hr.le
  have hc : ∀ i, DifferentiableAt ℝ (fun z : E3 => z i) x :=
    fun i => (by fun_prop : Differentiable ℝ fun z : E3 => z i).differentiableAt
  have hw : DifferentiableAt ℝ (fun z : E3 => window (z 0)) x :=
    (differentiable_smoothTransition _).comp x (by fun_prop)
  have hrad : DifferentiableAt ℝ radius x :=
    DifferentiableAt.sqrt (((hc 1).pow 2).add ((hc 2).pow 2))
      (by rw [← radius_sq]; exact pow_ne_zero 2 hr.ne')
  have hdrop : DifferentiableAt ℝ (fun z : E3 => drop (radius z)) x :=
    (hasDerivAt_drop _).differentiableAt.comp x hrad
  have hf : DifferentiableAt ℝ (fun z : E3 => factor (z 0) (radius z)) x :=
    (differentiableAt_const (1 : ℝ)).sub ((hw.mul hdrop).mul (hrad.inv hr.ne'))
  set D := fderiv ℝ (fun z : E3 => factor (z 0) (radius z)) x
  -- along the radius
  set e : E3 := x 1 • EuclideanSpace.single 1 1 + x 2 • EuclideanSpace.single 2 1 with he
  set st := deriv Real.smoothTransition (radius x - 2)
  have hray : D e = window (x 0) * st + (1 - l) := by
    have hl' : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => x + t • e) (0 : ℝ)
      hf.hasFDerivAt hl' (by simp)
    refine h1.unique ?_
    have h2 : HasDerivAt (fun t : ℝ => factor (x 0) ((1 + t) * radius x))
        ((window (x 0) * st + (1 - l))) 0 := by
      have hin : HasDerivAt (fun t : ℝ => (1 + t) * radius x) (radius x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (radius x)
      have h3 : HasDerivAt (fun r => factor (x 0) r) (-((window (x 0) * -st * radius x -
          window (x 0) * drop (radius x) * 1) / radius x ^ 2)) ((1 + 0) * radius x) := by
        rw [add_zero, one_mul]
        exact (((hasDerivAt_drop _).const_mul (window (x 0))).div
          (hasDerivAt_id _) hr.ne').const_sub
          1
      refine (h3.comp 0 hin).congr_deriv ?_
      simp only [l, factor]
      field_simp
      ring
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : (-1 : ℝ) < t := ht
    simp only [comp_apply]
    congr 1
    · simp [he]
    · rw [radius, show (x + t • e) 1 ^ 2 + (x + t • e) 2 ^ 2 = (1 + t) ^ 2 * radius x ^ 2 by
        rw [radius_sq]; simp [he]; ring, ← mul_pow, Real.sqrt_sq (by nlinarith)]
  have he0 : D e = x 1 * D (EuclideanSpace.single 1 1) + x 2 * D (EuclideanSpace.single 2 1) := by
    simp [he]
  have h0 : ∀ j,
    fderiv ℝ shrink x (EuclideanSpace.single j 1) 0 = if (0 : Fin 3) = j then 1 else 0 :=
    fun j => by
      rw [fderiv_coord hd, show (fun z => shrink z 0) = (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) from
        funext fun z => by simp [shrink]]
      rw [ContinuousLinearMap.fderiv]
      simp
  have hi : ∀ i : Fin 3, i ≠ 0 → ∀ j, fderiv ℝ shrink x (EuclideanSpace.single j 1) i =
      (if i = j then l else 0) + x i * D (EuclideanSpace.single j 1) := fun i hi j => by
    rw [fderiv_coord hd, show (fun z => shrink z i) = fun z => factor (z 0) (radius z) * z i from
      funext fun z => by fin_cases i <;> simp_all [shrink],
      fderiv_fun_mul hf (hc i), show fderiv ℝ (fun z : E3 => z i) x =
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) from (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).fderiv]
    simp [l, D]
  rw [det_eq_entries _ (fun i j => fderiv ℝ shrink x (EuclideanSpace.single j 1) i)
    fun i j => rfl, Matrix.det_fin_three]
  simp [h0, hi 1 (by decide), hi 2 (by decide)]
  have hst : 0 ≤ window (x 0) * st :=
    mul_nonneg (window_nonneg _) Real.smoothTransition.monotone.deriv_nonneg
  have hkey : 0 < l * (l + (x 1 * D (EuclideanSpace.single 1 1) +
      x 2 * D (EuclideanSpace.single 2 1))) := by
    rw [← he0, hray]
    exact mul_pos hl (by linarith)
  linarith [hkey]

theorem isClosed_boxCore : IsClosed boxCore := by
  have hw : Continuous window := by
    have := Real.smoothTransition.continuous
    unfold window
    fun_prop
  exact (isClosed_le (by fun_prop : Continuous fun x : E3 => x 0 ^ 2) continuous_const).inter
    (isClosed_le (continuous_height.comp
      ((by fun_prop : Continuous fun x : E3 => x 0).prodMk continuous_radius))
      ((continuous_const.sub (hw.comp (by fun_prop : Continuous fun x : E3 => x 0))).div_const _))

theorem smooth_move {x : E3} (hx : x ∉ boxCore) :
    ContDiffAt ℝ ∞ move x ∧ 0 < LinearMap.det (fderiv ℝ move x).toLinearMap := by
  rcases notMem_boxCore hx with h | ⟨hr, hh, -⟩
  · have he : move =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun z : E3 => z 0 ^ 2)
        ).mem_nhds h] with z hz using move_eq_self_of_far hz
    refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq, fderiv_id]
    simp
  have hq : 0 < shrink x 1 ^ 2 + shrink x 2 ^ 2 := by
    rw [radial_shrink, height_eq_factor_mul hr.ne']
    positivity
  have h1 := contDiffAt_shrink (x := x) (.inr hr)
  have h2 := contDiffAt_spread (y := shrink x) (add_pos_of_nonneg_of_pos (sq_nonneg _) hq)
  refine ⟨h2.comp x h1, ?_⟩
  rw [show move = spread ∘ shrink from rfl,
    fderiv_comp x (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))]
  show 0 < LinearMap.det ((fderiv ℝ spread (shrink x)).toLinearMap ∘ₗ
    (fderiv ℝ shrink x).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (det_spread_pos hq) (det_shrink_pos hr hh)

theorem injOn_move : InjOn move boxCoreᶜ := by
  intro x hx x' hx' he
  have key : ∀ {z : E3}, z ∉ boxCore → radius z = 0 →
      move z = z ∧ move z 1 ^ 2 + move z 2 ^ 2 = 0 := fun {z} hz h0 => by
    obtain h := (notMem_boxCore hz).resolve_right fun h => h.1.ne' h0
    rw [move_eq_self_of_far h, ← radius_sq, h0]
    simp
  have key' : ∀ {z : E3}, z ∉ boxCore → 0 < radius z → 0 < height (z 0) (radius z) ∧
      move z 1 ^ 2 + move z 2 ^ 2 = height (z 0) (radius z) ^ 2 := fun {z} hz hr => by
    refine ⟨?_, by rw [radial_move, height_eq_factor_mul hr.ne']⟩
    rcases notMem_boxCore hz with h | h
    · rwa [height, window_eq_zero (by linarith), zero_mul, sub_zero]
    · exact h.2.1
  rcases (radius_nonneg x).eq_or_lt with hr | hr <;>
    rcases (radius_nonneg x').eq_or_lt with hr' | hr'
  · rwa [(key hx hr.symm).1, (key hx' hr'.symm).1] at he
  · obtain ⟨h, h'⟩ := key' hx' hr'
    rw [← he, (key hx hr.symm).2] at h'
    exact absurd h'.symm (pow_ne_zero 2 h.ne')
  · obtain ⟨h, h'⟩ := key' hx hr
    rw [he, (key hx' hr'.symm).2] at h'
    exact absurd h'.symm (pow_ne_zero 2 h.ne')
  obtain ⟨hh, hm⟩ := key' hx hr
  obtain ⟨hh', hm'⟩ := key' hx' hr'
  have hheq : height (x 0) (radius x) = height (x' 0) (radius x') :=
    (sq_eq_sq₀ hh.le hh'.le).1 (hm ▸ hm' ▸ by rw [he])
  have h1 : shrink x 1 = shrink x' 1 := by
    simpa [move, spread] using congrArg (fun z : E3 => z 1) he
  have h2 : shrink x 2 = shrink x' 2 := by
    simpa [move, spread] using congrArg (fun z : E3 => z 2) he
  have hq : 0 < shrink x 1 ^ 2 + shrink x 2 ^ 2 := by
    rw [radial_shrink, height_eq_factor_mul hr.ne']
    positivity
  have h0 : x 0 = x' 0 := by
    have e := congrArg (fun z : E3 => z 0) he
    simp only [move, spread, Matrix.cons_val] at e
    rw [← h1, ← h2] at e
    simpa [shrink] using (strictMono_spreadCoord hq).injective e
  have hre : radius x = radius x' := (strictMono_height (x 0)).injective (hheq.trans (by rw [h0]))
  have hl : 0 < factor (x 0) (radius x) :=
    pos_of_mul_pos_left (height_eq_factor_mul hr.ne' ▸ hh) hr.le
  simp only [shrink, Matrix.cons_val, ← h0, ← hre] at h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact mul_left_cancel₀ hl.ne' h1
  · exact mul_left_cancel₀ hl.ne' h2

/-- Off the core the reading map is a positive local diffeomorphism. -/
theorem move_local {x : E3} (hx : x ∉ boxCore) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ move x ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) move x := by
  refine ⟨isLocalDiffeomorphAt_of_injOn isClosed_boxCore.isOpen_compl
    (fun y hy => (smooth_move hy).1.contMDiffAt.contMDiffWithinAt) injOn_move (fun y hy => ?_) hx,
    ?_⟩
  · rw [mfderiv_eq_fderiv]
    have hd : LinearMap.det (fderiv ℝ move y).toLinearMap ≠ 0 := (smooth_move hy).2.ne'
    exact (LinearMap.equivOfDetNeZero _ hd).bijective
  · show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos]
    show 0 < LinearMap.det (differential (𝓡 3) (𝓡 3) move x).toLinearMap
    rw [differential, mfderiv_eq_fderiv]
    exact (smooth_move hx).2

end Canon.SliceBox

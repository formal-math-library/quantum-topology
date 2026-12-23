import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Mathlib.LinearAlgebra.CrossProduct

/-!
# A chart round a straight band

Let `u` be the vector of a segment and `T₁`, `T₂` two directions normal to it. The chart runs the
`x`-axis along the segment, slowly near the ends, and turns the `y`-axis from `T₁` to `-T₂`; the
`z`-axis is normal to both. At each end the sides `x = ± 1` are straight lines along `T₁` and
along `T₂`.

## Main results

* `Canon.BandAxes.isBandChart`: the chart is a smooth injective immersion.
* `Canon.BandAxes.chart_eq_left_iff`, `Canon.BandAxes.chart_eq_right_iff`: the two sides.
* `Canon.BandAxes.det_fderiv_chart_pos`: the chart is positive.
* `Canon.BandAxes.exists_dist_chart_le`: the cube lies near the segment.
-/

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace Matrix

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cross product with a fixed vector on the left. -/
def crossLeft (u : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }

lemma inner_eq_dotProduct (v w : E3) : ⟪v, w⟫ = v.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma inner_crossLeft_left (u v : E3) : ⟪crossLeft u v, u⟫ = 0 := by
  rw [inner_eq_dotProduct, dotProduct_comm]
  exact dot_self_cross u.ofLp v.ofLp

lemma inner_crossLeft_right (u v : E3) : ⟪crossLeft u v, v⟫ = 0 := by
  rw [inner_eq_dotProduct, dotProduct_comm]
  exact dot_cross_self u.ofLp v.ofLp

lemma inner_crossLeft_self {u v : E3} (h : ⟪v, u⟫ = 0) :
    ⟪crossLeft u v, crossLeft u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ := by
  have e := cross_dot_cross u.ofLp v.ofLp u.ofLp v.ofLp
  simp only [← inner_eq_dotProduct] at e
  rw [h, mul_zero, sub_zero] at e
  rw [inner_eq_dotProduct]
  exact e

/-- A normal vector and its product with `u` are independent. -/
lemma eq_zero_of_smul_add_crossLeft {u v : E3} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪v, u⟫ = 0)
    {a b : ℝ} (e : a • v + b • crossLeft u v = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (fun x => ⟪x, v⟫) e
  have h2 := congrArg (fun x => ⟪x, crossLeft u v⟫) e
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, inner_crossLeft_right,
    real_inner_comm (crossLeft u v) v, inner_crossLeft_self h, mul_zero, add_zero, zero_add,
    mul_eq_zero, inner_self_eq_zero, hu, hv, or_false] at h1 h2
  exact ⟨h1, h2⟩

/-- The vector of a segment and the directions of the two curves at its ends, normal to it and
independent. -/
structure BandAxes where
  /-- The start of the segment. -/
  start : E3
  /-- The vector of the segment. -/
  axis : E3
  /-- The direction at the start. -/
  first : E3
  /-- The direction at the end. -/
  second : E3
  normal_first : ⟪first, axis⟫ = 0
  normal_second : ⟪second, axis⟫ = 0
  independent : LinearIndependent ℝ ![first, second]
  axis_ne_zero : axis ≠ 0

namespace BandAxes

variable (P : BandAxes)

/-- The share of the far end at `x`. -/
def mix (x : ℝ) : ℝ := Real.smoothTransition (x + 1 / 2)

lemma mix_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : mix x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma mix_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : mix x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiff_mix : ContDiff ℝ ∞ mix :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

/-- The position along the segment. -/
def along (κ x : ℝ) : ℝ := κ * x + κ + (1 - 2 * κ) * mix x

lemma contDiff_along (κ : ℝ) : ContDiff ℝ ∞ (along κ) :=
  ((contDiff_const.mul contDiff_id).add contDiff_const).add (contDiff_const.mul contDiff_mix)

lemma hasDerivAt_along_pos {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (along κ) d x := by
  have h : HasDerivAt mix (deriv Real.smoothTransition (x + 1 / 2)) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (x + 1 / 2)).hasDerivAt.comp_add_const x (1 / 2)
  refine ⟨κ + (1 - 2 * κ) * deriv Real.smoothTransition (x + 1 / 2), ?_, ?_⟩
  · have : 0 ≤ deriv Real.smoothTransition (x + 1 / 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith
  · show HasDerivAt (fun x => κ * x + κ + (1 - 2 * κ) * mix x) _ x
    simpa using ((((hasDerivAt_id x).const_mul κ).add_const κ).fun_add
      (h.const_mul (1 - 2 * κ)))

lemma strictMono_along {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) : StrictMono (along κ) :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_along_pos hκ hκ' x
    rwa [h.deriv]

lemma along_neg_one (κ : ℝ) : along κ (-1) = 0 := by
  rw [along, mix_of_le (by norm_num)]
  ring

lemma along_one (κ : ℝ) : along κ 1 = 1 := by
  rw [along, mix_of_ge (by norm_num)]
  ring

/-- The direction of the `y`-axis at `x`. -/
def side (x : ℝ) : E3 := (1 - mix x) • P.first + mix x • -P.second

lemma side_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : P.side x = P.first := by
  simp [side, mix_of_le h]

lemma side_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : P.side x = -P.second := by
  simp [side, mix_of_ge h]

lemma inner_side (x : ℝ) : ⟪P.side x, P.axis⟫ = 0 := by
  simp [side, inner_add_left, real_inner_smul_left, P.normal_first, P.normal_second]

lemma side_ne_zero (x : ℝ) : P.side x ≠ 0 := fun h => by
  have := LinearIndependent.pair_iff.1 P.independent (1 - mix x) (-mix x)
    (by simpa [side, neg_smul, smul_neg] using h)
  linarith [this.1, this.2]

lemma contDiff_side : ContDiff ℝ ∞ P.side :=
  ((contDiff_const.sub contDiff_mix).smul contDiff_const).add (contDiff_mix.smul contDiff_const)

/-- The direction of the `z`-axis at `x`. -/
def up (x : ℝ) : E3 := crossLeft P.axis (P.side x)

lemma contDiff_up : ContDiff ℝ ∞ P.up := (crossLeft P.axis).contDiff.comp P.contDiff_side

lemma inner_up (x : ℝ) : ⟪P.up x, P.axis⟫ = 0 := inner_crossLeft_left _ _

/-- The chart of a band of size `κ`. -/
def chart (κ : ℝ) (q : E3) : E3 :=
  P.start + along κ (q 0) • P.axis + (κ * q 1) • P.side (q 0) +
    (κ / 5 * q 2) • P.up (q 0)

variable {κ : ℝ}

lemma inner_chart (q : E3) :
    ⟪P.chart κ q - P.start, P.axis⟫ = along κ (q 0) * ⟪P.axis, P.axis⟫ := by
  simp [chart, add_assoc, inner_add_left, real_inner_smul_left, P.inner_side, P.inner_up]

lemma contDiff_chart : ContDiff ℝ ∞ (P.chart κ) := by
  have hq : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact ((contDiff_const.add (((contDiff_along κ).comp (hq 0)).smul contDiff_const)).add
    ((contDiff_const.mul (hq 1)).smul (P.contDiff_side.comp (hq 0)))).add
    ((contDiff_const.mul (hq 2)).smul (P.contDiff_up.comp (hq 0)))

/-- The chart is a smooth injective immersion. -/
theorem isBandChart (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) : IsBandChart (P.chart κ) := by
  have hsolve : ∀ {x a b : ℝ}, a • P.side x + b • P.up x = 0 → a = 0 ∧ b = 0 := fun {x a b} e =>
    eq_zero_of_smul_add_crossLeft P.axis_ne_zero (P.side_ne_zero x) (P.inner_side x) e
  refine ⟨P.contDiff_chart, fun q q' e => ?_, fun q => ?_⟩
  · have h0 : q 0 = q' 0 := by
      refine (strictMono_along hκ hκ').injective (mul_right_cancel₀
        (b := ⟪P.axis, P.axis⟫) (by simpa using P.axis_ne_zero) ?_)
      rw [← P.inner_chart, ← P.inner_chart, e]
    simp only [chart, h0] at e
    obtain ⟨h1, h2⟩ := hsolve (x := q' 0) (a := κ * q 1 - κ * q' 1)
      (b := κ / 5 * q 2 - κ / 5 * q' 2) (by linear_combination (norm := module) e)
    ext k
    fin_cases k
    · exact h0
    · exact mul_left_cancel₀ hκ.ne' (sub_eq_zero.1 h1)
    · exact mul_left_cancel₀ (by positivity) (sub_eq_zero.1 h2)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hq : ∀ k : Fin 3, HasFDerivAt (fun q : E3 => q k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) q :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    obtain ⟨d, hd, hX⟩ := hasDerivAt_along_pos hκ hκ' (q 0)
    have hY := (P.contDiff_side.differentiable (by simp) (q 0)).hasDerivAt
    have hZ := (P.contDiff_up.differentiable (by simp) (q 0)).hasDerivAt
    have hD := (((hX.comp_hasFDerivAt q (hq 0)).smul_const P.axis).const_add P.start).add
      (((hq 1).const_mul κ).smul (hY.hasFDerivAt.comp q (hq 0))) |>.add
      (((hq 2).const_mul (κ / 5)).smul (hZ.hasFDerivAt.comp q (hq 0)))
    replace hD : HasFDerivAt (P.chart κ) _ q := hD
    have h0 : v 0 = 0 := by
      have e := congrArg (fun f : E3 →L[ℝ] E3 => ⟪f v, P.axis⟫) hD.fderiv
      change ⟪fderiv ℝ (P.chart κ) q v, P.axis⟫ = _ at e
      rw [hv, inner_zero_left] at e
      have i1 : ⟪deriv P.side (q 0), P.axis⟫ = 0 := by
        have h := hY.inner ℝ (hasDerivAt_const (q 0) P.axis)
        simp only [P.inner_side, inner_zero_right, zero_add] at h
        exact (h.unique (hasDerivAt_const (q 0) 0))
      have i2 : ⟪deriv P.up (q 0), P.axis⟫ = 0 := by
        have h := hZ.inner ℝ (hasDerivAt_const (q 0) P.axis)
        simp only [P.inner_up, inner_zero_right, zero_add] at h
        exact (h.unique (hasDerivAt_const (q 0) 0))
      simp [inner_add_left, real_inner_smul_left, P.inner_side, P.inner_up, i1, i2, hd.ne',
        P.axis_ne_zero] at e
      exact e
    rw [hD.fderiv] at hv
    simp [h0] at hv
    obtain ⟨h1, h2⟩ := hsolve (by linear_combination (norm := module) hv :
      (κ * v 1) • P.side (q 0) + (κ / 5 * v 2) • P.up (q 0) = 0)
    ext k
    fin_cases k
    · exact h0
    · exact (mul_eq_zero.1 h1).resolve_left hκ.ne'
    · exact (mul_eq_zero.1 h2).resolve_left (by positivity)

lemma chart_of_le {q : E3} (h : q 0 ≤ -(1 / 2)) :
    P.chart κ q = P.start + (κ * q 0 + κ) • P.axis + (κ * q 1) • P.first +
      (κ / 5 * q 2) • crossLeft P.axis P.first := by
  simp [chart, along, up, P.side_of_le h, mix_of_le h]

lemma chart_of_ge {q : E3} (h : 1 / 2 ≤ q 0) :
    P.chart κ q = P.start + (κ * q 0 + (1 - κ)) • P.axis + (κ * q 1) • -P.second +
      (κ / 5 * q 2) • crossLeft P.axis (-P.second) := by
  rw [chart, along, up, P.side_of_ge h, mix_of_ge h]
  module

/-- The vertical vector of the chart. -/
lemma fderiv_chart_vertical (q : E3) :
    fderiv ℝ (P.chart κ) q (EuclideanSpace.single 2 1) = (κ / 5) • P.up (q 0) := by
  have h : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add q
  have h1 := (P.contDiff_chart (κ := κ)).differentiable (by simp) q
  have h2 := (h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp))
  refine h2.unique ?_
  have he : (P.chart κ ∘ fun t : ℝ => q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      fun t => P.chart κ q + (κ / 5 * t) • P.up (q 0) := by
    funext t
    simp [chart]
    module
  rw [he]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (κ / 5)).smul_const (P.up (q 0))).const_add
    (P.chart κ q)

/-- The chart is positive. -/
theorem det_fderiv_chart_pos (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (q : E3) :
    0 < Matrix.det (Matrix.of fun i k => fderiv ℝ (P.chart κ) q (EuclideanSpace.single k 1) i) := by
  set c := fun k => fderiv ℝ (P.chart κ) q (EuclideanSpace.single k 1)
  have hd := ((P.contDiff_chart (κ := κ)).differentiable (by simp) q).hasFDerivAt
  have c2 : c 2 = (κ / 5) • P.up (q 0) := P.fderiv_chart_vertical q
  have c1 : c 1 = κ • P.side (q 0) := by
    have h : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add q
    refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)).unique ?_
    have he : (P.chart κ ∘ fun t : ℝ => q + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        fun t => P.chart κ q + (κ * t) • P.side (q 0) := by
      funext t
      simp [chart]
      module
    rw [he]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul κ).smul_const (P.side (q 0))).const_add
      (P.chart κ q)
  obtain ⟨d, hd0, hX⟩ := hasDerivAt_along_pos hκ hκ' (q 0)
  have c0 : ⟪c 0, P.axis⟫ = d * ⟪P.axis, P.axis⟫ := by
    have h1 := (hd.sub_const P.start).inner ℝ (hasFDerivAt_const P.axis q)
    have h2 := (hX.comp_hasFDerivAt q
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := q))).mul_const
      ⟪P.axis, P.axis⟫
    rw [funext fun y => P.inner_chart (κ := κ) y] at h1
    have h3 := h1.unique h2
    have h4 := congrArg (fun f : E3 →L[ℝ] ℝ => f (EuclideanSpace.single 0 1)) h3
    simp [fderivInnerCLM_apply] at h4
    show ⟪fderiv ℝ (P.chart κ) q (EuclideanSpace.single 0 1), P.axis⟫ = _
    rw [h4, real_inner_self_eq_norm_sq]
    ring
  have hs : (P.side (q 0)).ofLp ⨯₃ (P.up (q 0)).ofLp =
      ⟪P.side (q 0), P.side (q 0)⟫ • P.axis.ofLp := by
    have h := P.inner_side (q 0)
    rw [inner_eq_dotProduct] at h
    show (P.side (q 0)).ofLp ⨯₃ (P.axis.ofLp ⨯₃ (P.side (q 0)).ofLp) = _
    rw [inner_eq_dotProduct, cross_cross_eq_smul_sub_smul', dotProduct_comm P.axis.ofLp, h,
      zero_smul, sub_zero]
  have hdet : Matrix.det (Matrix.of fun i k => c k i) =
      κ * (κ / 5) * ⟪P.side (q 0), P.side (q 0)⟫ * ⟪c 0, P.axis⟫ := by
    rw [← Matrix.det_transpose, show (Matrix.of fun i k => c k i).transpose =
      ![(c 0).ofLp, (c 1).ofLp, (c 2).ofLp] from Matrix.ext fun k i => by fin_cases k <;> rfl,
      ← triple_product_eq_det, c1, c2]
    simp only [WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, hs, smul_smul, dotProduct_smul,
      smul_eq_mul, inner_eq_dotProduct (c 0) P.axis]
    ring
  refine lt_of_lt_of_eq ?_ hdet.symm
  rw [c0]
  have := real_inner_self_pos.2 (P.side_ne_zero (q 0))
  have := real_inner_self_pos.2 P.axis_ne_zero
  positivity

/-- The points of the chart in the normal plane at the start lie on `x = -1`. -/
theorem chart_eq_left_iff (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) {q : E3} {a b : ℝ} :
    P.chart κ q = P.start + a • P.first + b • crossLeft P.axis P.first ↔
      q 0 = -1 ∧ κ * q 1 = a ∧ κ / 5 * q 2 = b := by
  constructor
  · intro e
    have h0 : q 0 = -1 := by
      have := P.inner_chart (κ := κ) q
      rw [e] at this
      simp [add_assoc, inner_add_left, real_inner_smul_left, P.normal_first, inner_crossLeft_left,
        P.axis_ne_zero] at this
      exact (strictMono_along hκ hκ').injective (by rw [along_neg_one, this])
    rw [P.chart_of_le (by linarith), h0] at e
    have := eq_zero_of_smul_add_crossLeft P.axis_ne_zero (P.independent.ne_zero 0) P.normal_first
      (a := κ * q 1 - a) (b := κ / 5 * q 2 - b) (by
        simp only [Matrix.cons_val_zero]
        linear_combination (norm := module) e)
    exact ⟨h0, sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  · rintro ⟨h0, rfl, rfl⟩
    rw [P.chart_of_le (by linarith), h0]
    module

/-- The points of the chart in the normal plane at the end lie on `x = 1`. -/
theorem chart_eq_right_iff (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) {q : E3} {a b : ℝ} :
    P.chart κ q = P.start + P.axis + a • P.second + b • crossLeft P.axis (-P.second) ↔
      q 0 = 1 ∧ κ * q 1 = -a ∧ κ / 5 * q 2 = b := by
  constructor
  · intro e
    have h0 : q 0 = 1 := by
      have := P.inner_chart (κ := κ) q
      rw [e] at this
      simp [add_assoc, inner_add_left, real_inner_smul_left, P.normal_second, inner_crossLeft_left,
        P.axis_ne_zero] at this
      exact (strictMono_along hκ hκ').injective (by rw [along_one, this])
    rw [P.chart_of_ge (by linarith), h0] at e
    have := eq_zero_of_smul_add_crossLeft (v := -P.second) P.axis_ne_zero
      (neg_ne_zero.2 (P.independent.ne_zero 1))
      (by simp [inner_neg_left, P.normal_second] : ⟪-P.second, P.axis⟫ = 0)
      (a := κ * q 1 + a) (b := κ / 5 * q 2 - b) (by linear_combination (norm := module) e)
    exact ⟨h0, eq_neg_of_add_eq_zero_left this.1, sub_eq_zero.1 this.2⟩
  · rintro ⟨h0, h1, rfl⟩
    rw [P.chart_of_ge (by linarith), h0, h1]
    module

/-- The cube of a small chart lies near the segment. -/
theorem exists_dist_chart_le : ∃ C, ∀ κ, 0 < κ → κ ≤ 1 / 2 → ∀ q ∈ bandCube,
    ∃ c ∈ Icc (0 : ℝ) 1, dist (P.chart κ q) (P.start + c • P.axis) ≤ C * κ := by
  set B := ‖P.first‖ + ‖P.second‖
  refine ⟨‖P.axis‖ + 2 * B + 2 * (‖crossLeft P.axis‖ * B), fun κ hκ hκ' q hq => ?_⟩
  have h0 := abs_le.1 (hq 0)
  have hm0 : 0 ≤ mix (q 0) := Real.smoothTransition.nonneg _
  have hm1 : mix (q 0) ≤ 1 := Real.smoothTransition.le_one _
  have hside : ‖P.side (q 0)‖ ≤ B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, hm1⟩)
  have hup : ‖P.up (q 0)‖ ≤ ‖crossLeft P.axis‖ * B :=
    ((crossLeft P.axis).le_opNorm _).trans (mul_le_mul_of_nonneg_left hside (norm_nonneg _))
  have hlo : -κ ≤ along κ (q 0) := by
    rw [along]; nlinarith [mul_le_mul_of_nonneg_left h0.1 hκ.le, hm0]
  have hhi : along κ (q 0) ≤ 1 + κ := by
    rw [along]; nlinarith [mul_le_mul_of_nonneg_left h0.2 hκ.le, hm1]
  refine ⟨max 0 (min 1 (along κ (q 0))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    ?_⟩
  have hax : |along κ (q 0) - max 0 (min 1 (along κ (q 0)))| ≤ κ := by
    rw [abs_le]
    constructor <;>
      rcases max_cases 0 (min 1 (along κ (q 0))) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases min_cases 1 (along κ (q 0)) with ⟨e', _⟩ | ⟨e', _⟩ <;> linarith
  rw [dist_eq_norm, show P.chart κ q - (P.start + max 0 (min 1 (along κ (q 0))) • P.axis) =
    (along κ (q 0) - max 0 (min 1 (along κ (q 0)))) • P.axis + (κ * q 1) • P.side (q 0) +
      (κ / 5 * q 2) • P.up (q 0) by simp only [chart]; module]
  have hy : |κ * q 1| ≤ 2 * κ := by
    rw [abs_mul, abs_of_pos hκ]; nlinarith [hq 1]
  have hz : |κ / 5 * q 2| ≤ 2 * κ := by
    have := abs_le.1 (hq 2)
    rw [abs_le]; constructor <;> nlinarith
  calc _ ≤ _ := norm_add₃_le
    _ ≤ κ * ‖P.axis‖ + 2 * κ * B + 2 * κ * (‖crossLeft P.axis‖ * B) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hax (norm_nonneg _))
        (mul_le_mul hy hside (norm_nonneg _) (by positivity)))
        (mul_le_mul hz hup (norm_nonneg _) (by positivity))
    _ = _ := by ring

end BandAxes

end Canon

end

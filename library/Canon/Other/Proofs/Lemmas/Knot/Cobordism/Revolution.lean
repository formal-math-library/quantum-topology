import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent
import Canon.Other.Proofs.Lemmas.Knot.FlatDisc
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Surfaces of revolution about the time axis

The points `((x, y, 0), t)` with `0 ≤ t ≤ 1` and `x² + y² = w t` are cut out by `z` and
`x² + y² - w t`. Away from the axis a rotation of the `xy`-plane gives coordinates as in the
definition of a cobordism, on the axis a local inverse of `w` does, and the gradient of the equation
gives an orientation. A level with `w = 1` is the round unknot, one with `w < 0` is empty.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Revolution

/-- The surface swept by the circles of squared radius `w t` for `t` in `[0, 1]`. -/
def surface (w : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.1 2 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 = w p.2}

variable {w : ℝ → ℝ}

/-- The span of the directions tangent to the surface at a point. -/
def plane (w : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  Submodule.span ℝ (tangentConeAt ℝ (surface w) p)

theorem mem_surface {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ surface w ↔ p.1 2 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 = w p.2 := Iff.rfl

theorem isCompact_surface (hw : Continuous w) : IsCompact (surface w) := by
  have hc : IsClosed (surface w) :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hw.continuousOn
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|M| + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hc fun p hp => ⟨?_, hp.2.1⟩
  have hn : ‖p.1‖ ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp
  have := hM p.2 hp.2.1
  rw [Real.norm_eq_abs] at this
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [hp.1, hp.2.2] at hn
  nlinarith [norm_nonneg p.1, le_abs_self (w p.2), le_abs_self M, abs_nonneg M]

/-- Coordinates off the axis: `α t + β`, `c y - s x`, `x² + y² - w t` and `z`. -/
def rimMap (w : ℝ → ℝ) (c s α β : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[α * p.2 + β, c * p.1 1 - s * p.1 0, p.1 0 ^ 2 + p.1 1 ^ 2 - w p.2, p.1 2]

/-- The distance along the direction `(c, s)` that the coordinates of `rimMap` determine. -/
def rimHeight (w : ℝ → ℝ) (α β : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (w ((q 0 - β) / α) + q 2 - q 1 ^ 2)

/-- The inverse of `rimMap`. -/
def rimInv (w : ℝ → ℝ) (c s α β : ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[c * rimHeight w α β q - s * q 1, s * rimHeight w α β q + c * q 1, q 3], (q 0 - β) / α)

/-- Coordinates near the points off the axis with `c x + s y > 0` and time in the open set `J`. -/
def rimChart (hw : ContDiff ℝ ∞ w) (c s α β : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hα : α ≠ 0)
    {J : Set ℝ} (hJ : IsOpen J) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)) where
  toFun := rimMap w c s α β
  invFun := rimInv w c s α β
  source := {p | p.2 ∈ J ∧ 0 < c * p.1 0 + s * p.1 1}
  target := {q | (q 0 - β) / α ∈ J ∧ 0 < w ((q 0 - β) / α) + q 2 - q 1 ^ 2}
  map_source' p hp := by
    have h1 : α * p.2 / α = p.2 := mul_div_cancel_left₀ _ hα
    refine ⟨by simpa [rimMap, h1] using hp.1, ?_⟩
    simp [rimMap, h1]
    nlinarith [mul_pos hp.2 hp.2]
  map_target' q hq := by
    refine ⟨by simpa [rimInv] using hq.1, ?_⟩
    simp [rimInv, rimHeight]
    have := Real.sqrt_pos.2 hq.2
    nlinarith
  left_inv' p hp := by
    have h1 : α * p.2 / α = p.2 := mul_div_cancel_left₀ _ hα
    have h2 : rimHeight w α β (rimMap w c s α β p) = c * p.1 0 + s * p.1 1 := by
      rw [rimHeight, Real.sqrt_eq_iff_mul_self_eq_of_pos hp.2]
      simp [rimMap, h1]
      linear_combination (p.1 0 ^ 2 + p.1 1 ^ 2) * hcs
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp [rimInv, rimMap, h1])
    fin_cases i <;> simp [rimInv, h2] <;> simp [rimMap]
    · linear_combination p.1 0 * hcs
    · linear_combination p.1 1 * hcs
  right_inv' q hq := by
    have h1 := Real.mul_self_sqrt hq.2.le
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [rimInv, rimMap, rimHeight]
    · field_simp
      ring
    · linear_combination q 1 * hcs
    · linear_combination (c ^ 2 + s ^ 2) * h1 + (w ((q 0 - β) / α) + q 2) * hcs
  open_source := by
    refine (hJ.preimage continuous_snd).inter ?_
    exact isOpen_lt (f := fun _ : EuclideanSpace ℝ (Fin 3) × ℝ => (0 : ℝ))
      (g := fun p => c * p.1 0 + s * p.1 1) continuous_const (by fun_prop)
  open_target := by
    have := hw.continuous
    refine (hJ.preimage (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 4) =>
      (q 0 - β) / α)).inter ?_
    exact isOpen_lt (f := fun _ : EuclideanSpace ℝ (Fin 4) => (0 : ℝ))
      (g := fun q => w ((q 0 - β) / α) + q 2 - q 1 ^ 2) continuous_const (by fun_prop)
  continuousOn_toFun := by
    have := hw.continuous
    refine Continuous.continuousOn ?_
    unfold rimMap
    fun_prop
  continuousOn_invFun := by
    have := hw.continuous
    refine Continuous.continuousOn ?_
    unfold rimInv rimHeight
    fun_prop

theorem contDiff_rimMap (hw : ContDiff ℝ ∞ w) (c s α β : ℝ) :
    ContDiff ℝ ∞ (rimMap w c s α β) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [rimMap] <;> fun_prop

theorem contDiffOn_rimInv (hw : ContDiff ℝ ∞ w) (c s α β : ℝ)
    {T : Set (EuclideanSpace ℝ (Fin 4))}
    (hT : ∀ q ∈ T, 0 < w ((q 0 - β) / α) + q 2 - q 1 ^ 2) :
    ContDiffOn ℝ ∞ (rimInv w c s α β) T := by
  have hpoly : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 4) => w ((q 0 - β) / α) + q 2 - q 1 ^ 2) := by fun_prop
  have hsqrt : ContDiffOn ℝ ∞ (rimHeight w α β) T :=
    ContDiffOn.sqrt hpoly.contDiffOn fun q hq => (hT q hq).ne'
  have hq1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 4) => q 1) := by fun_prop
  have hq3 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 4) => q 3) := by fun_prop
  have ht : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 4) => (q 0 - β) / α) := by fun_prop
  refine ContDiffOn.prodMk (contDiffOn_euclidean.2 fun i => ?_) ht.contDiffOn
  fin_cases i <;> simp
  · exact (contDiffOn_const.mul hsqrt).sub (contDiffOn_const.mul hq1.contDiffOn)
  · exact (contDiffOn_const.mul hsqrt).add (contDiffOn_const.mul hq1.contDiffOn)
  · exact hq3.contDiffOn

/-- Near a point off the axis the surface has coordinates as a cobordism needs. -/
theorem exists_chart_rim (hw : ContDiff ℝ ∞ w) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ surface w) (hpos : 0 < w p.2) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ surface w ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  obtain ⟨J, α, β, hJ, hpJ, hα, hslab⟩ : ∃ (J : Set ℝ) (α β : ℝ), IsOpen J ∧ p.2 ∈ J ∧ α ≠ 0 ∧
      ∀ t ∈ J, t ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ α * t + β := by
    rcases hp.2.1.2.lt_or_eq with h | h
    · exact ⟨Iio 1, 1, 0, isOpen_Iio, h, one_ne_zero, fun t ht =>
        ⟨fun h' => by simpa using h'.1, fun h' => ⟨by simpa using h', le_of_lt ht⟩⟩⟩
    · exact ⟨Ioi 0, -1, 1, isOpen_Ioi, by simp [h], by norm_num, fun t ht =>
        ⟨fun h' => by linarith [h'.2], fun h' => ⟨le_of_lt ht, by linarith⟩⟩⟩
  have hxy : 0 < p.1 0 ^ 2 + p.1 1 ^ 2 := hp.2.2 ▸ hpos
  have hr := Real.sqrt_pos.2 hxy
  have hr2 := Real.mul_self_sqrt hxy.le
  set r := Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)
  have hcs : (p.1 0 / r) ^ 2 + (p.1 1 / r) ^ 2 = 1 := by field_simp; linarith
  refine ⟨rimChart hw (p.1 0 / r) (p.1 1 / r) α β hcs hα hJ, ⟨hpJ, ?_⟩,
    (contDiff_rimMap hw _ _ α β).contDiffOn,
    contDiffOn_rimInv hw _ _ α β fun q hq => hq.2,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact div_pos (by nlinarith) hr
  · simpa [rimChart, rimMap] using hslab x.2 hx.1
  · have h := hslab x.2 hx.1
    simp [rimChart, rimMap, mem_surface, sub_eq_zero] at h ⊢
    tauto

/-- The coordinates of `axisChart`. -/
def axisMap (w : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.1 0 + 2, p.1 1, p.1 0 ^ 2 + p.1 1 ^ 2 - w p.2, p.1 2]

/-- The inverse of `axisMap` for a local inverse `g` of `w`. -/
def axisInv (g : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[q 0 - 2, q 1, q 3], g ((q 0 - 2) ^ 2 + q 1 ^ 2 - q 2))

/-- Coordinates near the axis: `x + 2`, `y`, `x² + y² - w t` and `z`, where `g` inverts `w` on the
open set `J` of times. -/
def axisChart (hw : ContDiff ℝ ∞ w) {J T : Set ℝ} {g : ℝ → ℝ} (hJ : IsOpen J) (hT : IsOpen T)
    (hwJ : MapsTo w J T) (hgT : MapsTo g T J) (hgw : ∀ t ∈ J, g (w t) = t)
    (hwg : ∀ v ∈ T, w (g v) = v) (hg : ContDiffOn ℝ ∞ g T) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)) where
  toFun := axisMap w
  invFun := axisInv g
  source := {p | p.2 ∈ J ∧ -2 < p.1 0}
  target := {q | (q 0 - 2) ^ 2 + q 1 ^ 2 - q 2 ∈ T ∧ 0 < q 0}
  map_source' p hp := by
    refine ⟨?_, ?_⟩
    · simpa [axisMap] using hwJ hp.1
    · simp [axisMap]; linarith [hp.2]
  map_target' q hq := ⟨hgT hq.1, by simp [axisInv]; linarith [hq.2]⟩
  left_inv' p hp := by
    refine Prod.ext (PiLp.ext fun i => ?_) ?_
    · fin_cases i <;> simp [axisMap, axisInv]
    · simp [axisMap, axisInv, hgw p.2 hp.1]
  right_inv' q hq := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [axisMap, axisInv, hwg _ hq.1]
  open_source := (hJ.preimage continuous_snd).inter (isOpen_lt
    (f := fun _ : EuclideanSpace ℝ (Fin 3) × ℝ => (-2 : ℝ)) (g := fun p => p.1 0) continuous_const
    (by fun_prop))
  open_target := (hT.preimage (f := fun q : EuclideanSpace ℝ (Fin 4) =>
      (q 0 - 2) ^ 2 + q 1 ^ 2 - q 2) (by fun_prop)).inter (isOpen_lt
    (f := fun _ : EuclideanSpace ℝ (Fin 4) => (0 : ℝ)) (g := fun q => q 0) continuous_const
    (by fun_prop))
  continuousOn_toFun := by
    have := hw.continuous
    unfold axisMap
    exact Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    unfold axisInv
    refine ContinuousOn.prodMk (Continuous.continuousOn (by fun_prop)) ?_
    exact hg.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun q hq => hq.1

/-- Near a point of the axis where `w` is locally invertible the surface has coordinates as a
cobordism needs. -/
theorem exists_chart_axis (hw : ContDiff ℝ ∞ w) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ surface w) (hp0 : w p.2 = 0) {J T : Set ℝ} {g : ℝ → ℝ} (hJ : IsOpen J)
    (hJ01 : J ⊆ Ioo 0 1) (hT : IsOpen T)
    (hwJ : MapsTo w J T) (hgT : MapsTo g T J) (hgw : ∀ t ∈ J, g (w t) = t)
    (hwg : ∀ v ∈ T, w (g v) = v) (hg : ContDiffOn ℝ ∞ g T) (hpJ : p.2 ∈ J) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ surface w ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  set φ := axisChart hw hJ hT hwJ hgT hgw hwg hg
  have hφ : ⇑φ = axisMap w := rfl
  have hψ : ⇑φ.symm = axisInv g := rfl
  refine ⟨φ, ⟨hpJ, ?_⟩, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hp.2.2
    nlinarith [sq_nonneg (p.1 1)]
  · rw [hφ]
    refine (contDiff_euclidean.2 fun i => ?_).contDiffOn
    fin_cases i <;> simp [axisMap] <;> fun_prop
  · rw [hψ]
    unfold axisInv
    refine ContDiffOn.prodMk (ContDiff.contDiffOn ?_) ?_
    · refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    · exact hg.comp (ContDiff.contDiffOn (by fun_prop)) fun q hq => hq.1
  · have h1 : 0 ≤ x.1 0 + 2 := by linarith [hx.2]
    simpa [hφ, axisMap, h1] using Ioo_subset_Icc_self (hJ01 hx.1)
  · have h1 : 0 ≤ x.1 0 + 2 := by linarith [hx.2]
    have h2 := Ioo_subset_Icc_self (hJ01 hx.1)
    simp [hφ, axisMap, mem_surface, sub_eq_zero, h1] at h2 ⊢
    tauto

/-- The coordinate functions on space-time, as continuous linear maps. -/
def coord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)

/-- The time, as a continuous linear map. -/
def timeCoord : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ

/-- The antisymmetrised product of two linear functionals. -/
def wedge (f g : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
  f.smulRight g - g.smulRight f

/-- The two-form that orients the surface: the gradient of `x² + y² - w t` contracted with the
volume form of `(x, y, t)`, with the sign for which an anticlockwise circle after a vector rising
in time is positive. -/
def form (w : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
  (2 * p.1 0) • wedge timeCoord (coord 1) + (2 * p.1 1) • wedge (coord 0) timeCoord +
    deriv w p.2 • wedge (coord 0) (coord 1)

theorem form_apply (w : ℝ → ℝ) (p u v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    form w p u v = 2 * p.1 0 * (u.2 * v.1 1 - u.1 1 * v.2) +
      2 * p.1 1 * (u.1 0 * v.2 - u.2 * v.1 0) +
      deriv w p.2 * (u.1 0 * v.1 1 - u.1 1 * v.1 0) := by
  simp [form, wedge, coord, timeCoord]

theorem continuous_form (hw : ContDiff ℝ ∞ w) : Continuous (form w) := by
  have hd : Continuous (deriv w) := hw.continuous_deriv (by simp)
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (2 * p.1 0) • wedge timeCoord (coord 1) :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => 2 * p.1 0).smul
      continuous_const
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (2 * p.1 1) • wedge (coord 0) timeCoord :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => 2 * p.1 1).smul
      continuous_const
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      deriv w p.2 • wedge (coord 0) (coord 1) :=
    (hd.comp continuous_snd).smul continuous_const
  have : ContinuousAdd (EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ) :=
    @SeminormedAddCommGroup.toIsTopologicalAddGroup _
      ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup |>.toContinuousAdd
  exact (h0.add h1).add h2

/-- A tangent vector is horizontal in the `z`-direction and satisfies the linearised equation. -/
theorem of_mem_tangentSpan (hw : ContDiff ℝ ∞ w) {p u : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ surface w) (hu : u ∈ plane w p) :
    u.1 2 = 0 ∧ 2 * p.1 0 * u.1 0 + 2 * p.1 1 * u.1 1 = deriv w p.2 * u.2 := by
  have h2 := tangentSpan_le_ker (S := surface w) (coord 2).hasFDerivAt
    (eventually_nhdsWithin_of_forall fun q hq => by simp [coord, hq.1, hp.1]) hu
  have hd := (((coord 0).hasFDerivAt (x := p)).pow 2).add (((coord 1).hasFDerivAt (x := p)).pow 2)
  have hwd := ((hw.differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt p
    (timeCoord.hasFDerivAt (x := p))
  have h := tangentSpan_le_ker (S := surface w) (hd.sub hwd)
    (eventually_nhdsWithin_of_forall fun q hq => by
      simp [coord, hq.2.2, hp.2.2]) hu
  simp [coord, timeCoord] at h2 h
  exact ⟨h2, by linarith⟩

/-- In a plane orthogonal to a nonzero vector, an independent pair spans a nonzero area along
it. -/
theorem area_ne_zero {A B D a₀ a₁ aₜ b₀ b₁ bₜ : ℝ} (hN : 0 < A ^ 2 + B ^ 2 + D ^ 2)
    (ha : A * a₀ + B * a₁ = D * aₜ) (hb : A * b₀ + B * b₁ = D * bₜ)
    (hind : ∀ c d : ℝ, c * a₀ + d * b₀ = 0 → c * a₁ + d * b₁ = 0 → c * aₜ + d * bₜ = 0 →
      c = 0 ∧ d = 0) :
    A * (aₜ * b₁ - a₁ * bₜ) + B * (a₀ * bₜ - aₜ * b₀) + D * (a₀ * b₁ - a₁ * b₀) ≠ 0 := by
  intro h
  set x := aₜ * b₁ - a₁ * bₜ with hx
  set y := a₀ * bₜ - aₜ * b₀ with hy
  set z := a₀ * b₁ - a₁ * b₀ with hz
  have e₀ : B * z - D * y = 0 := by linear_combination a₀ * hb - b₀ * ha
  have e₁ : D * x - A * z = 0 := by linear_combination a₁ * hb - b₁ * ha
  have e₂ : B * x - A * y = 0 := by linear_combination aₜ * hb - bₜ * ha
  have key : (x ^ 2 + y ^ 2 + z ^ 2) * (A ^ 2 + B ^ 2 + D ^ 2) = 0 := by
    linear_combination (A * x + B * y + D * z) * h + (B * z - D * y) * e₀ +
      (D * x - A * z) * e₁ + (B * x - A * y) * e₂
  have hzero := (mul_eq_zero.1 key).resolve_right hN.ne'
  have hx0 : x = 0 := by nlinarith
  have hy0 : y = 0 := by nlinarith
  have hz0 : z = 0 := by nlinarith
  obtain ⟨-, h₀⟩ := hind b₀ (-a₀) (by ring) (by linarith) (by linarith)
  obtain ⟨-, h₁⟩ := hind b₁ (-a₁) (by linarith) (by ring) (by linarith)
  obtain ⟨-, hₜ⟩ := hind bₜ (-aₜ) (by linarith) (by linarith) (by ring)
  exact one_ne_zero (hind 1 0 (by linarith) (by linarith) (by linarith)).1

/-- The orienting form does not vanish on a tangent plane where the gradient is not zero. -/
theorem form_ne_zero (hw : ContDiff ℝ ∞ w)
    (hax : ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 → deriv w t ≠ 0)
    {p u v : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ surface w)
    (hu : u ∈ plane w p) (hv : v ∈ plane w p)
    (hlin : LinearIndependent ℝ ![u, v]) : form w p u v ≠ 0 := by
  obtain ⟨hu2, hu'⟩ := of_mem_tangentSpan hw hp hu
  obtain ⟨hv2, hv'⟩ := of_mem_tangentSpan hw hp hv
  rw [form_apply]
  refine area_ne_zero ?_ hu' hv' fun c d h₀ h₁ hₜ => ?_
  · by_cases hwt : w p.2 = 0
    · have := hax p.2 hp.2.1 hwt
      positivity
    · have hpos : 0 < w p.2 := lt_of_le_of_ne (hp.2.2 ▸ by positivity) (Ne.symm hwt)
      nlinarith [hp.2.2, sq_nonneg (deriv w p.2)]
  · rw [LinearIndependent.pair_iff] at hlin
    exact hlin c d (Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp [h₀, h₁, hu2, hv2])
      (by simp [hₜ]))

/-- The positive frames of the surface for its orienting form. -/
def IsPositive (w : ℝ → ℝ) (p u v : EuclideanSpace ℝ (Fin 3) × ℝ) : Prop :=
  p ∈ surface w ∧ u ∈ plane w p ∧ v ∈ plane w p ∧
    0 < form w p u v

/-- The vector rising in time along a meridian of the surface. -/
def meridian (w : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((deriv w p.2 / (2 * w p.2)) • p.1, 1)

/-- The meridian vector is tangent to the surface. -/
theorem meridian_mem_plane (hw : ContDiff ℝ ∞ w) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ surface w) (hpos : 0 < w p.2) : meridian w p ∈ plane w p := by
  set t := p.2
  have hd : HasDerivAt w (deriv w t) t := ((hw.differentiable (by simp)) t).hasDerivAt
  have hr : HasDerivAt (fun u => Real.sqrt (w u) / Real.sqrt (w t))
      (deriv w t / (2 * w t)) t := by
    refine ((hd.sqrt hpos.ne').div_const _).congr_deriv ?_
    rw [div_div, mul_assoc, Real.mul_self_sqrt hpos.le]
  have hγ := (hr.smul_const p.1).prodMk (hasDerivAt_id t)
  have hev : ∀ᶠ u in 𝓝 t, 0 < w u :=
    (isOpen_lt continuous_const hw.continuous).mem_nhds hpos
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  have hA : AccPt t (𝓟 (Icc (max 0 (t - ε / 2)) (min 1 (t + ε / 2)))) := by
    obtain ⟨h0, h1⟩ := hp.2.1
    have hlt : max 0 (t - ε / 2) < min 1 (t + ε / 2) :=
      max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
    exact (uniqueDiffOn_Icc hlt t
      ⟨max_le h0 (by linarith), le_min h1 (by linarith)⟩).accPt
  have h := mem_tangentSpan_of_hasDerivWithinAt (S := surface w) hγ.hasDerivWithinAt hA ?_
  · simpa [meridian, plane, t, div_self (Real.sqrt_pos.2 hpos).ne'] using h
  · intro u hu
    have h0 : 0 ≤ u := (le_max_left _ _).trans hu.1
    have h1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
    have hwu : 0 < w u := hsub (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;>
        linarith [(le_max_right _ _).trans hu.1, hu.2.trans (min_le_right _ _)])
    refine ⟨by simp [hp.1], ⟨h0, h1⟩, ?_⟩
    simp [mul_pow, div_pow, Real.sq_sqrt hwu.le, Real.sq_sqrt hpos.le, t]
    rw [← hp.2.2]
    have hne := hpos.ne'
    rw [← hp.2.2] at hne
    field_simp

/-- An anticlockwise horizontal tangent vector after the meridian vector is a positive frame. -/
theorem form_meridian_pos {p : EuclideanSpace ℝ (Fin 3) × ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hpos : 0 < w p.2) (hv : 0 < p.1 0 * v 1 - p.1 1 * v 0) :
    0 < form w p (meridian w p) (v, 0) := by
  have h : form w p (meridian w p) (v, 0) =
      (2 + deriv w p.2 ^ 2 / (2 * w p.2)) * (p.1 0 * v 1 - p.1 1 * v 0) := by
    rw [form_apply]
    simp [meridian]
    field_simp
    ring
  rw [h]
  positivity

/-- A level of squared radius one is the round unknot, and along it the meridian vector followed
by the anticlockwise velocity is a positive frame. -/
theorem slice_unlink_one (hw : ContDiff ℝ ∞ w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : w t = 1) :
    {x | (x, t) ∈ surface w} = (Link.unlink 1).image ∧
      ∀ i s, IsPositive w ((Link.unlink 1).curve i s, t)
        (meridian w ((Link.unlink 1).curve i s, t)) (deriv ((Link.unlink 1).curve i) s, 0) := by
  have himg : {x | (x, t) ∈ surface w} = (Link.unlink 1).image := by
    rw [FlatDisc.image_unlink_one]
    ext x
    simp [mem_surface, h1, ht.1, ht.2]
  refine ⟨himg, fun i s => ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hcurve : (Link.unlink 1).curve (0 : Fin 1) = Link.unitCircleAt 0 := by
    simp [Link.unlink]
  have hp : ∀ u, ((Link.unlink 1).curve (0 : Fin 1) u, t) ∈ surface w := fun u =>
    himg.symm.subset (mem_iUnion.2 ⟨(0 : Fin 1), mem_range_self u⟩)
  refine ⟨hp s, meridian_mem_plane hw (hp s) (by simp [h1]), ?_, ?_⟩
  · exact mem_tangentSpan_of_eventually (γ := fun u => ((Link.unlink 1).curve (0 : Fin 1) u, t))
      (a := s) ((((Link.unlink 1).smooth _).differentiable (by simp) s).hasDerivAt.prodMk
        (hasDerivAt_const s t)) (Eventually.of_forall hp)
  · refine form_meridian_pos (by simp [h1]) ?_
    rw [hcurve, FlatDisc.deriv_unitCircleAt]
    simp [Link.unitCircleAt]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s), Real.pi_pos]

/-- A level of negative squared radius is empty. -/
theorem slice_unlink_zero {t : ℝ} (h : w t < 0) :
    {x | (x, t) ∈ surface w} = (Link.unlink 0).image := by
  ext x
  have : ¬ x 0 ^ 2 + x 1 ^ 2 = w t := fun h' => by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simp [mem_surface, this, Link.image, Link.unlink]

end Canon.Revolution

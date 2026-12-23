/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.IntervalOverPoint
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The unit circle of the plane minus an open disc

The unit interval over a point is sent onto the unit circle of the plane minus the open disc of
radius `32/65` about `(1, 0)` by `t ↦ γ (63/16 * (2 t - 1))`, where
`γ s = ((s² - 1)/(s² + 1), 2 s/(s² + 1))` is the rational parametrisation of the circle off
`(1, 0)`.

## Main results

* `ArcInCircle.isSmoothEmbedding_arc`: this map is a smooth embedding of the interval.
* `ArcInCircle.range_arc`: its image is the circle outside the disc.
* `ArcInCircle.mem_range_ends_iff`: its two ends are the points of the circle on the rim of the
  disc.
-/

open Set Manifold Fact.Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ArcInCircle

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit interval over a point. -/
abbrev Segment : Type := EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1

/-- The rational parametrisation of the unit circle off `(1, 0)`. -/
def gamma (s : ℝ) : Plane := !₂[(s ^ 2 - 1) / (s ^ 2 + 1), 2 * s / (s ^ 2 + 1)]

/-- The radius of the disc that is removed. -/
def radius : ℝ := 32 / 65

/-- The point `(1, 0)` of the circle. -/
def pole : Plane := EuclideanSpace.single 0 1

theorem norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem norm_gamma (s : ℝ) : ‖gamma s‖ = 1 := by
  have h : ‖gamma s‖ ^ 2 = 1 := by
    rw [norm_sq]
    have : s ^ 2 + 1 ≠ 0 := by positivity
    simp [gamma]
    field_simp
    ring
  nlinarith [norm_nonneg (gamma s)]

theorem gamma_zero_lt (s : ℝ) : gamma s 0 < 1 := by
  have : 0 < s ^ 2 + 1 := by positivity
  simp [gamma]
  rw [div_lt_one this]
  linarith

theorem norm_sq_gamma_sub_pole (s : ℝ) : ‖gamma s - pole‖ ^ 2 = 4 / (s ^ 2 + 1) := by
  rw [norm_sq]
  have : s ^ 2 + 1 ≠ 0 := by positivity
  simp [gamma, pole]
  field_simp
  ring

/-- The parameter of a point of the plane read from `(1, 0)`, and its radial coordinate. -/
def straighten (a : ℝ) : OpenPartialHomeomorph Plane Plane where
  toFun x := !₂[x 1 / (‖x‖ - x 0) - a, ‖x‖ - 1]
  invFun p := (1 + p 1) • gamma (p 0 + a)
  source := {x | x 0 < ‖x‖}
  target := {p | -1 < p 1}
  map_source' x hx := by
    change x 0 < ‖x‖ at hx
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    have := norm_pos_iff.2 h0
    change -1 < (!₂[x 1 / (‖x‖ - x 0) - a, ‖x‖ - 1] : Plane) 1
    simp
    exact h0
  map_target' p hp := by
    change -1 < p 1 at hp
    change ((1 + p 1) • gamma (p 0 + a)) 0 < ‖(1 + p 1) • gamma (p 0 + a)‖
    rw [norm_smul, norm_gamma, Real.norm_of_nonneg (by linarith), PiLp.smul_apply, smul_eq_mul]
    have := gamma_zero_lt (p 0 + a)
    nlinarith
  left_inv' x hx := by
    change x 0 < ‖x‖ at hx
    have hd : ‖x‖ - x 0 ≠ 0 := by linarith
    have h := norm_sq x
    have h0 : ‖x‖ ≠ 0 := by
      intro h'
      rw [h'] at hx h
      nlinarith [sq_nonneg (x 1), hx]
    have hs : (x 1 / (‖x‖ - x 0)) ^ 2 + 1 = 2 * ‖x‖ / (‖x‖ - x 0) := by
      field_simp
      linear_combination -h
    ext i
    fin_cases i
    · simp [gamma, hs]
      field_simp
      linear_combination -h
    · simp [gamma, hs]
      field_simp
  right_inv' p hp := by
    change -1 < p 1 at hp
    have hn : ‖(1 + p 1) • gamma (p 0 + a)‖ = 1 + p 1 := by
      rw [norm_smul, norm_gamma, Real.norm_of_nonneg (by linarith), mul_one]
    have h1 : (1 + p 1) ≠ 0 := by linarith
    have h2 : (p 0 + a) ^ 2 + 1 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp [hn]
      simp [gamma]
      field_simp
      ring
    · simp [hn]
  open_source := isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_norm
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  continuousOn_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact ((ContinuousOn.div (f := fun x : Plane => x 1) (g := fun x : Plane => ‖x‖ - x 0)
        (PiLp.continuous_apply 2 _ 1).continuousOn
        (continuous_norm.sub (PiLp.continuous_apply 2 _ 0)).continuousOn
        fun x hx => ne_of_gt (sub_pos.2 hx)).sub continuousOn_const)
    · exact (continuous_norm.sub continuous_const).continuousOn
  continuousOn_invFun := by
    have hg : Continuous gamma := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;>
        exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity
    exact ((continuous_const.add (PiLp.continuous_apply 2 _ 1)).smul
      (hg.comp ((PiLp.continuous_apply 2 _ 0).add continuous_const))).continuousOn

theorem straighten_mem_maximalAtlas (a : ℝ) :
    straighten a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ Plane := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine contMDiffOn_iff_contDiffOn.2 fun x hx => ContDiffAt.contDiffWithinAt ?_
    change x 0 < ‖x‖ at hx
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i
    · exact (((contDiffAt_piLp_apply (p := 2) (i := (1 : Fin 2))).div
        ((contDiffAt_norm ℝ h0).sub (contDiffAt_piLp_apply (p := 2) (i := (0 : Fin 2))))
        (ne_of_gt (sub_pos.2 hx))).sub contDiffAt_const)
    · exact (contDiffAt_norm ℝ h0).sub contDiffAt_const
  · refine contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn ?_)
    have hg : ContDiff ℝ ∞ gamma := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> exact ContDiff.div (by fun_prop) (by fun_prop) fun s => by positivity
    exact (contDiff_const.add (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2)))).smul
      (hg.comp ((contDiff_piLp_apply (p := 2) (E := fun _ : Fin 2 => ℝ) (i := (0 : Fin 2))).add
        (contDiff_const (c := a))))

theorem straighten_gamma (a s : ℝ) : straighten a (gamma s) = !₂[s - a, 0] := by
  have hs : straighten a ((straighten a).symm !₂[s - a, 0]) = !₂[s - a, 0] :=
    (straighten a).right_inv (show -1 < (!₂[s - a, 0] : Plane) 1 by simp)
  have e : (straighten a).symm !₂[s - a, 0] = gamma s := by
    change (1 + (!₂[s - a, 0] : Plane) 1) • gamma ((!₂[s - a, 0] : Plane) 0 + a) = gamma s
    simp
  rwa [e] at hs

theorem gamma_mem_source (a s : ℝ) : gamma s ∈ (straighten a).source := by
  change gamma s 0 < ‖gamma s‖
  rw [norm_gamma]
  exact gamma_zero_lt s

/-- The interval as the circle minus the disc. -/
def arc (x : Segment) : Plane := gamma (63 / 16 * (2 * (x.2 : ℝ) - 1))

theorem continuous_arc : Continuous arc := by
  have hg : Continuous gamma := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity
  exact hg.comp (by fun_prop)

theorem injective_arc : Function.Injective arc := by
  intro x y h
  have := congrArg (fun z => straighten 0 z 0) h
  simp only [arc, straighten_gamma] at this
  simp at this
  have := IntervalOverPoint.subsingleton_euclidean_zero
  exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by linarith))

/-- The isomorphism `((·, w), v) ↦ (b w, v)` onto the plane. -/
def planeEquiv (b : ℝ) (hb : b ≠ 0) :
    ((EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) × ℝ) ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => !₂[b * u.1.2 0, u.2]
      invFun := fun p => ((0, !₂[b⁻¹ * p 0]), p 1)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun u => by
        have := IntervalOverPoint.subsingleton_euclidean_zero
        refine Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_) (by simp)
        ext i
        rw [Subsingleton.elim i 0]
        simp [hb]
      right_inv := fun p => by ext i; fin_cases i <;> simp [hb] }

/-- In each of the two charts of the interval the arc is a straight segment after straightening,
so it is a smooth embedding. -/
theorem isSmoothEmbedding_arc :
    IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ arc := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_,
    (continuous_arc.isClosedEmbedding injective_arc).isEmbedding⟩
  by_cases hx : (x.2 : ℝ) < 1
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_arc.continuousAt
      (planeEquiv (63 / 8) (by norm_num)) (chartAt _ x) (straighten (-(63 / 16)))
      (mem_chart_source _ _) (gamma_mem_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (straighten_mem_maximalAtlas _) fun u hu => ?_
    have h := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).right_inv hu
    simp only [Function.comp_apply]
    generalize ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).symm u = p at h
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
      WithLp.ofLp v.2 0) h
    simp [prodChartedSpace_chartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      IccLeftChart_apply, modelWithCornersEuclideanHalfSpace] at h'
    simp only [arc, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.comp_apply, id_eq, straighten_gamma]
    ext i
    fin_cases i <;> simp [planeEquiv, ← h']
    ring
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_arc.continuousAt
      (planeEquiv (-(63 / 8)) (by norm_num)) (chartAt _ x) (straighten (63 / 16))
      (mem_chart_source _ _) (gamma_mem_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (straighten_mem_maximalAtlas _) fun u hu => ?_
    have h := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).right_inv hu
    simp only [Function.comp_apply]
    generalize ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).symm u = p at h
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
      WithLp.ofLp v.2 0) h
    simp [prodChartedSpace_chartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hx),
      IccRightChart_apply, modelWithCornersEuclideanHalfSpace] at h'
    simp only [arc, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.comp_apply, id_eq, straighten_gamma]
    ext i
    fin_cases i <;> simp [planeEquiv, ← h']
    ring

/-- Every point of the circle other than `(1, 0)` is `γ s` for some `s`. -/
theorem exists_gamma_eq {x : Plane} (hx : ‖x‖ = 1) (hp : x ≠ pole) : ∃ s, gamma s = x := by
  have h := norm_sq x
  rw [hx] at h
  have h0 : x 0 < ‖x‖ := by
    rw [hx]
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg (x 1)]) fun e => hp ?_
    have : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp [pole, e, this]
  refine ⟨straighten 0 x 0, ?_⟩
  have h2 := (straighten 0).left_inv h0
  change (1 + straighten 0 x 1) • gamma (straighten 0 x 0 + 0) = x at h2
  have h3 : straighten 0 x 1 = 0 := by
    change (!₂[x 1 / (‖x‖ - x 0) - 0, ‖x‖ - 1] : Plane) 1 = 0
    simp [hx]
  simpa [h3] using h2

theorem radius_le_iff (s : ℝ) : radius ≤ ‖gamma s - pole‖ ↔ |s| ≤ 63 / 16 := by
  rw [← sq_le_sq₀ (by norm_num [radius]) (norm_nonneg _), norm_sq_gamma_sub_pole,
    le_div_iff₀ (by positivity), ← sq_le_sq₀ (abs_nonneg s) (by norm_num), sq_abs]
  constructor <;> intro h <;> norm_num [radius] at h ⊢ <;> linarith

theorem norm_eq_radius_iff (s : ℝ) : ‖gamma s - pole‖ = radius ↔ |s| = 63 / 16 := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num [radius]) two_ne_zero, norm_sq_gamma_sub_pole,
    div_eq_iff (by positivity), ← pow_left_inj₀ (abs_nonneg s) (by norm_num) two_ne_zero, sq_abs]
  constructor <;> intro h <;> norm_num [radius] at h ⊢ <;> linarith

/-- The image of the arc is the circle outside the disc. -/
theorem range_arc : range arc = {x | ‖x‖ = 1 ∧ radius ≤ ‖x - pole‖} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨norm_gamma _, (radius_le_iff _).2 (abs_le.2 ?_)⟩
    have := p.2.2
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨hx, hr⟩
    have hp : x ≠ pole := by
      rintro rfl
      norm_num [radius] at hr
    obtain ⟨s, rfl⟩ := exists_gamma_eq hx hp
    have hs := abs_le.1 ((radius_le_iff s).1 hr)
    refine ⟨(0, ⟨(s / (63 / 16) + 1) / 2, ?_, ?_⟩), ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · change gamma _ = gamma s
      congr 1
      ring

/-- The two ends of the arc are the points of the circle on the rim of the disc. -/
theorem mem_range_ends_iff (x : Plane) :
    (x = arc (0, ⊥) ∨ x = arc (0, ⊤)) ↔ ‖x - pole‖ = radius ∧ ‖x‖ = 1 := by
  have hb : arc (0, ⊥) = gamma (-(63 / 16)) := by
    simp only [arc]
    congr 1
    change (63 / 16 : ℝ) * (2 * 0 - 1) = _
    norm_num
  have ht : arc (0, ⊤) = gamma (63 / 16) := by
    simp only [arc]
    congr 1
    change (63 / 16 : ℝ) * (2 * 1 - 1) = _
    norm_num
  rw [hb, ht]
  constructor
  · rintro (rfl | rfl) <;>
      exact ⟨(norm_eq_radius_iff _).2 (by norm_num [abs_of_pos]), norm_gamma _⟩
  · rintro ⟨hr, hx⟩
    have hp : x ≠ pole := by
      rintro rfl
      norm_num [radius] at hr
    obtain ⟨s, rfl⟩ := exists_gamma_eq hx hp
    rcases (abs_eq (by norm_num)).1 ((norm_eq_radius_iff s).1 hr) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

end ArcInCircle

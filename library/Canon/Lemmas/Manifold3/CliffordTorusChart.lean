/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.PuncturedTorus

/-!
# The Clifford torus, its chart and its two solid tori

The Clifford chart with both signs positive is an open embedding of `ℝ³` into the unit sphere of
`ℝ⁴`. On the plane `z = 0` it is the standard parametrisation of the Clifford torus by
`Circle × Circle`, read in the tangents of the half angles. The two solid tori are homeomorphic
to `Circle × D²` through the directions of the second and of the first pair of coordinates.

## Main definitions and results

* `Manifold3.isOpenEmbedding_cliffordChart_one`: the chart is an open embedding.
* `Manifold3.cliffordLowerSide`, `Manifold3.cliffordUpperSide`: the two solid tori.
* `Manifold3.cliffordTorusMap`, `Manifold3.cliffordTorusHomeomorph`: the torus.
* `Manifold3.cliffordLowerHomeomorph`, `Manifold3.cliffordSideSwap`: the two solid tori as
  products.
-/

open Metric Topology

namespace Manifold3

/-- The squared norm of the first pair of coordinates. -/
def cliffordNormFst (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The squared norm of the second pair of coordinates. -/
def cliffordNormSnd (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 2 ^ 2 + x 3 ^ 2

/-- On the unit sphere the two squared norms add up to one. -/
theorem cliffordNorm_add (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cliffordNormFst x + cliffordNormSnd x = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [cliffordNormFst, cliffordNormSnd]
  linarith

theorem cliffordNormFst_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ cliffordNormFst x := by
  simp only [cliffordNormFst]
  positivity

theorem cliffordNormSnd_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ cliffordNormSnd x := by
  simp only [cliffordNormSnd]
  positivity

theorem continuous_cliffordNorm : Continuous cliffordNormFst ∧ Continuous cliffordNormSnd := by
  have h : ∀ i : Fin 4, Continuous fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact ⟨((h 0).pow 2).add ((h 1).pow 2), ((h 2).pow 2).add ((h 3).pow 2)⟩

theorem cos_two_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

theorem sin_two_arctan (t : ℝ) : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt h.le]

theorem cos_sq_cliffordAngle (z : ℝ) :
    Real.cos (cliffordAngle z) ^ 2 = (1 + z / √(1 + z ^ 2)) / 2 := by
  have h : 2 * cliffordAngle z = Real.pi / 2 - Real.arctan z := by
    unfold cliffordAngle
    ring
  rw [Real.cos_sq, h, Real.cos_pi_div_two_sub, Real.sin_arctan]
  ring

/-- The domain of the inverse of the chart: points off the two half planes at the angle `π`. -/
def cliffordChartRange : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | 0 < √(cliffordNormFst x) + (x : EuclideanSpace ℝ (Fin 4)) 0 ∧
    0 < √(cliffordNormSnd x) + (x : EuclideanSpace ℝ (Fin 4)) 2}

/-- The inverse of the Clifford chart on its range. -/
noncomputable def cliffordChartInv (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(x : EuclideanSpace ℝ (Fin 4)) 1 /
      (√(cliffordNormFst x) + (x : EuclideanSpace ℝ (Fin 4)) 0),
    (x : EuclideanSpace ℝ (Fin 4)) 3 /
      (√(cliffordNormSnd x) + (x : EuclideanSpace ℝ (Fin 4)) 2),
    (cliffordNormFst x - cliffordNormSnd x) /
      (2 * (√(cliffordNormFst x) * √(cliffordNormSnd x)))]

/-- A point whose radius plus first coordinate is positive is on no radius at the angle `π`. -/
theorem sqrt_pos_of_add_pos {a b : ℝ} (h : 0 < √(a ^ 2 + b ^ 2) + a) : 0 < √(a ^ 2 + b ^ 2) := by
  by_contra hc
  have h0 : √(a ^ 2 + b ^ 2) = 0 := le_antisymm (not_lt.1 hc) (Real.sqrt_nonneg _)
  have h1 : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
  have h2 : a ^ 2 + b ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h0
  have ha : a = 0 := by
    have : a ^ 2 = 0 := le_antisymm (h2 ▸ h1) (sq_nonneg a)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  linarith

/-- The tangent of the half angle of a point of the plane gives back its direction. -/
theorem radius_mul_half_angle {a b : ℝ} (h : 0 < √(a ^ 2 + b ^ 2) + a) :
    √(a ^ 2 + b ^ 2) * Real.cos (2 * Real.arctan (b / (√(a ^ 2 + b ^ 2) + a))) = a ∧
      √(a ^ 2 + b ^ 2) * Real.sin (2 * Real.arctan (b / (√(a ^ 2 + b ^ 2) + a))) = b := by
  have hr := sqrt_pos_of_add_pos h
  have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  set r := √(a ^ 2 + b ^ 2)
  set w := r + a with hw
  have hd : w ^ 2 + b ^ 2 = 2 * r * w := by
    rw [hw]
    nlinarith
  have hd0 : 0 < w ^ 2 + b ^ 2 := by positivity
  have e : (1 : ℝ) + (b / w) ^ 2 = 2 * r / w := by
    field_simp
    linarith
  rw [cos_two_arctan, sin_two_arctan, e]
  constructor
  · field_simp
    rw [hw]
    nlinarith
  · field_simp

/-- The chart lands in its range. -/
theorem cliffordChart_mem_range (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) v ∈ cliffordChartRange := by
  have hc := cos_cliffordAngle_pos (v 2)
  have hs := sin_cliffordAngle_pos (v 2)
  have h1 : cliffordNormFst (cliffordMap 1 1 v) = Real.cos (cliffordAngle (v 2)) ^ 2 :=
    cliffordMap_sq_add_lower (one_mul 1) v
  have h2 : cliffordNormSnd (cliffordMap 1 1 v) = Real.sin (cliffordAngle (v 2)) ^ 2 :=
    cliffordMap_sq_add_upper (one_mul 1) v
  have key : ∀ t : ℝ, 0 < 1 + Real.cos (2 * Real.arctan t) := fun t => by
    rw [cos_two_arctan]
    have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp
    linarith
  refine ⟨?_, ?_⟩
  · change 0 < √(cliffordNormFst (cliffordMap 1 1 v)) + cliffordMap 1 1 v 0
    rw [h1, Real.sqrt_sq hc.le, cliffordMap_apply_zero, one_mul]
    nlinarith [mul_pos hc (key (v 0))]
  · change 0 < √(cliffordNormSnd (cliffordMap 1 1 v)) + cliffordMap 1 1 v 2
    rw [h2, Real.sqrt_sq hs.le, cliffordMap_apply_two, one_mul]
    nlinarith [mul_pos hs (key (v 1))]

/-- The inverse formula gives back each point of the range. -/
theorem cliffordChart_inv {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ cliffordChartRange) :
    cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) (cliffordChartInv x) = x := by
  obtain ⟨h1, h2⟩ := hx
  have hr1 := sqrt_pos_of_add_pos h1
  have hr2 := sqrt_pos_of_add_pos h2
  have hsum := cliffordNorm_add x
  set N₁ := cliffordNormFst x with hN₁
  set N₂ := cliffordNormSnd x with hN₂
  have hN1 : 0 < √N₁ := hr1
  have hN2 : 0 < √N₂ := hr2
  have s1 : √N₁ ^ 2 = N₁ := Real.sq_sqrt (cliffordNormFst_nonneg _)
  have s2 : √N₂ ^ 2 = N₂ := Real.sq_sqrt (cliffordNormSnd_nonneg _)
  set z := (N₁ - N₂) / (2 * (√N₁ * √N₂)) with hz
  have hz2 : √(1 + z ^ 2) = 1 / (2 * (√N₁ * √N₂)) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), hz]
    field_simp
    rw [s1, s2]
    have h12 : N₁ + N₂ = 1 := hsum
    nlinarith
  have hc : Real.cos (cliffordAngle z) = √N₁ := by
    rw [← pow_left_inj₀ (cos_cliffordAngle_pos z).le hN1.le two_ne_zero, cos_sq_cliffordAngle,
      hz2, s1, hz]
    field_simp
    linarith
  have hs : Real.sin (cliffordAngle z) = √N₂ := by
    rw [← pow_left_inj₀ (sin_cliffordAngle_pos z).le hN2.le two_ne_zero, Real.sin_sq, hc, s1, s2]
    linarith
  have e2 : cliffordChartInv x 2 = z := rfl
  obtain ⟨a0, a1⟩ := radius_mul_half_angle h1
  obtain ⟨b0, b1⟩ := radius_mul_half_angle h2
  refine Subtype.ext ?_
  change cliffordMap 1 1 (cliffordChartInv x) = (x : EuclideanSpace ℝ (Fin 4))
  ext i
  fin_cases i
  · change cliffordMap 1 1 _ 0 = _
    rw [cliffordMap_apply_zero, e2, hc, one_mul]
    exact a0
  · change cliffordMap 1 1 _ 1 = _
    rw [cliffordMap_apply_one, e2, hc, one_mul]
    exact a1
  · change cliffordMap 1 1 _ 2 = _
    rw [cliffordMap_apply_two, e2, hs, one_mul]
    exact b0
  · change cliffordMap 1 1 _ 3 = _
    rw [cliffordMap_apply_three, e2, hs, one_mul]
    exact b1

/-- **The Clifford chart is an open embedding.** -/
theorem isOpenEmbedding_cliffordChart_one :
    IsOpenEmbedding (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))) := by
  have hp : ∀ i : Fin 4, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hN1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      √(cliffordNormFst x) :=
    Real.continuous_sqrt.comp (continuous_cliffordNorm.1.comp continuous_subtype_val)
  have hN2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      √(cliffordNormSnd x) :=
    Real.continuous_sqrt.comp (continuous_cliffordNorm.2.comp continuous_subtype_val)
  have hopen : IsOpen cliffordChartRange :=
    (isOpen_lt continuous_const (hN1.add (hp 0))).inter
      (isOpen_lt continuous_const (hN2.add (hp 2)))
  have hinv : ContinuousOn cliffordChartInv cliffordChartRange := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact (hp 1).continuousOn.div (hN1.add (hp 0)).continuousOn fun x hx => hx.1.ne'
    · exact (hp 3).continuousOn.div (hN2.add (hp 2)).continuousOn fun x hx => hx.2.ne'
    · refine ContinuousOn.div ?_ ?_ fun x hx => ?_
      · exact ((continuous_cliffordNorm.1.sub continuous_cliffordNorm.2).comp
          continuous_subtype_val).continuousOn
      · exact (continuous_const.mul (hN1.mul hN2)).continuousOn
      · have h1 := sqrt_pos_of_add_pos hx.1
        have h2 := sqrt_pos_of_add_pos hx.2
        exact ne_of_gt (mul_pos two_pos (mul_pos h1 h2))
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ cliffordChartRange :=
    { toFun := fun v => ⟨_, cliffordChart_mem_range v⟩
      invFun := fun x => cliffordChartInv x
      left_inv := fun v => cliffordMap_injective (one_mul 1) (one_mul 1)
        (congrArg Subtype.val (cliffordChart_inv (cliffordChart_mem_range v)))
      right_inv := fun x => Subtype.ext (cliffordChart_inv x.2)
      continuous_toFun := (contMDiff_cliffordChart _ _).continuous.subtype_mk _
      continuous_invFun := hinv.domRestrict }
  exact hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-! ### The torus -/

/-- The solid torus where the first pair of coordinates is dominated by the second. -/
abbrev cliffordLowerSide : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The solid torus where the second pair of coordinates is dominated by the first. -/
abbrev cliffordUpperSide : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The point `(p, q) / √2` of the Clifford torus. -/
noncomputable def cliffordTorusMap :
    C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun p => ⟨!₂[(p.1 : ℂ).re / √2, (p.1 : ℂ).im / √2, (p.2 : ℂ).re / √2, (p.2 : ℂ).im / √2],
      mem_sphere_zero_iff_norm.2 (norm_clifford_point p.1 p.2)⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop⟩

/-- The coordinates of a point of the Clifford torus. -/
theorem coe_cliffordTorusMap (p : Circle × Circle) :
    (cliffordTorusMap p : EuclideanSpace ℝ (Fin 4)) =
      !₂[(p.1 : ℂ).re / √2, (p.1 : ℂ).im / √2, (p.2 : ℂ).re / √2, (p.2 : ℂ).im / √2] := rfl

theorem cliffordTorusMap_mem (p : Circle × Circle) :
    cliffordTorusMap p ∈ cliffordLowerSide ∩ cliffordUpperSide := by
  have h1 := Circle.re_sq_add_im_sq p.1
  have h2 := Circle.re_sq_add_im_sq p.2
  have h : ((p.1 : ℂ).re / √2) ^ 2 + ((p.1 : ℂ).im / √2) ^ 2 =
      ((p.2 : ℂ).re / √2) ^ 2 + ((p.2 : ℂ).im / √2) ^ 2 := by
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, h1, h2]
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, coe_cliffordTorusMap]
    simpa using h.le
  · simp only [Set.mem_ofPred_eq, coe_cliffordTorusMap]
    simpa using h.ge

theorem cliffordTorusMap_injective : Function.Injective cliffordTorusMap := by
  intro p q h
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have e := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4))) h
  have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e
  have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) e
  have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) e
  simp only [coe_cliffordTorusMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at e0 e1 e2 e3
  exact Prod.ext (Circle.ext (Complex.ext ((div_left_inj' h2).1 e0) ((div_left_inj' h2).1 e1)))
    (Circle.ext (Complex.ext ((div_left_inj' h2).1 e2) ((div_left_inj' h2).1 e3)))

theorem exists_cliffordTorusMap_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ cliffordLowerSide ∩ cliffordUpperSide) : ∃ p, cliffordTorusMap p = x := by
  set y := (x : EuclideanSpace ℝ (Fin 4)) with hy
  have h1 : y 0 ^ 2 + y 1 ^ 2 ≤ y 2 ^ 2 + y 3 ^ 2 := hx.1
  have h2 : y 2 ^ 2 + y 3 ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := hx.2
  have hsum := cliffordNorm_add x
  simp only [cliffordNormFst, cliffordNormSnd, ← hy] at hsum
  have hs : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 2 →
      (⟨√2 * a, √2 * b⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun a b h => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  refine ⟨(⟨⟨√2 * y 0, √2 * y 1⟩, hmem _ _ (by linarith)⟩,
    ⟨⟨√2 * y 2, √2 * y 3⟩, hmem _ _ (by linarith)⟩), Subtype.ext ?_⟩
  rw [coe_cliffordTorusMap]
  ext i
  fin_cases i <;> simp [hy, hs]

/-- The Clifford torus is `Circle × Circle`. -/
noncomputable def cliffordTorusHomeomorph :
    Circle × Circle ≃ₜ ↥(cliffordLowerSide ∩ cliffordUpperSide) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p => (⟨cliffordTorusMap p, cliffordTorusMap_mem p⟩ :
        ↥(cliffordLowerSide ∩ cliffordUpperSide)))
      ⟨fun _ _ h => cliffordTorusMap_injective (congrArg Subtype.val h), fun x => by
        obtain ⟨p, hp⟩ := exists_cliffordTorusMap_eq x.2
        exact ⟨p, Subtype.ext hp⟩⟩)
    (cliffordTorusMap.continuous.subtype_mk _)

theorem coe_cliffordTorusHomeomorph (p : Circle × Circle) :
    (cliffordTorusHomeomorph p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = cliffordTorusMap p :=
  rfl

/-- On the plane `z = 0` the chart is the torus map in the tangents of the half angles. -/
theorem cliffordChart_eq_torusMap {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) v =
      cliffordTorusMap (Circle.ofTan (v 0), Circle.ofTan (v 1)) := by
  refine Subtype.ext ?_
  change cliffordMap 1 1 v = _
  rw [coe_cliffordTorusMap]
  ext i
  fin_cases i <;>
    simp [cliffordMap, hv, cliffordAngle_zero, Circle.re_ofTan, Circle.im_ofTan, cos_two_arctan,
      sin_two_arctan, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two] <;> ring

/-! ### The two solid tori -/

theorem cliffordLowerSide_ne_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ cliffordLowerSide) :
    (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) ≠ 0 := by
  intro h
  have h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := congrArg Complex.re h
  have h3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.im h
  have hsum := cliffordNorm_add x
  have hle : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := hx
  simp only [cliffordNormFst, cliffordNormSnd] at hsum
  rw [h2, h3] at hle hsum
  nlinarith

/-- The second pair of coordinates on the lower solid torus. -/
def cliffordLowerPair (x : cliffordLowerSide) : ℂ :=
  ⟨(x.1 : EuclideanSpace ℝ (Fin 4)) 2, (x.1 : EuclideanSpace ℝ (Fin 4)) 3⟩

theorem continuous_cliffordLowerPair : Continuous cliffordLowerPair := by
  have hp : ∀ i : Fin 4, Continuous fun x : cliffordLowerSide =>
      (x.1 : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  refine (Complex.equivRealProdCLM.symm.continuous.comp ((hp 2).prodMk (hp 3))).congr fun x => ?_
  rfl

/-- The direction of the second pair of coordinates. -/
noncomputable def cliffordLowerAngle : C(cliffordLowerSide, Circle) :=
  Circle.unitVectorMap cliffordLowerPair continuous_cliffordLowerPair
    fun x => cliffordLowerSide_ne_zero x.2

theorem cliffordLowerFibre_mem (x : cliffordLowerSide) :
    (⟨(x.1 : EuclideanSpace ℝ (Fin 4)) 0, (x.1 : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) /
      (‖cliffordLowerPair x‖ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have hn : 0 < ‖cliffordLowerPair x‖ := norm_pos_iff.2 (cliffordLowerSide_ne_zero x.2)
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm, div_le_one hn,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_mk, cliffordLowerPair, Complex.normSq_mk]
  have h := x.2
  simp only [Set.mem_ofPred_eq] at h
  linarith

theorem cliffordLowerInv_norm (p : Circle × closedBall (0 : ℂ) 1) :
    ‖(!₂[(p.2 : ℂ).re / √(1 + ‖(p.2 : ℂ)‖ ^ 2), (p.2 : ℂ).im / √(1 + ‖(p.2 : ℂ)‖ ^ 2),
      (p.1 : ℂ).re / √(1 + ‖(p.2 : ℂ)‖ ^ 2), (p.1 : ℂ).im / √(1 + ‖(p.2 : ℂ)‖ ^ 2)] :
      EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  have hs : (0 : ℝ) < 1 + ‖(p.2 : ℂ)‖ ^ 2 := by positivity
  have h1 := Circle.re_sq_add_im_sq p.1
  have h2 : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = ‖(p.2 : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [div_pow, Real.sq_sqrt hs.le]
  field_simp
  linarith

theorem cliffordLowerInv_mem (p : Circle × closedBall (0 : ℂ) 1) :
    (⟨_, mem_sphere_zero_iff_norm.2 (cliffordLowerInv_norm p)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cliffordLowerSide := by
  have hb := mem_closedBall_zero_iff.1 p.2.2
  have h1 := Circle.re_sq_add_im_sq p.1
  have h2 : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = ‖(p.2 : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hle : ‖(p.2 : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  simp [div_pow]
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The lower solid torus is `Circle × D²`, through the direction of the second pair of
coordinates. -/
noncomputable def cliffordLowerHomeomorph :
    cliffordLowerSide ≃ₜ Circle × closedBall (0 : ℂ) 1 where
  toFun x := (cliffordLowerAngle x, ⟨_, cliffordLowerFibre_mem x⟩)
  invFun p := ⟨_, cliffordLowerInv_mem p⟩
  left_inv x := by
    have hn : 0 < ‖cliffordLowerPair x‖ := norm_pos_iff.2 (cliffordLowerSide_ne_zero x.2)
    have hsum := cliffordNorm_add x.1
    simp only [cliffordNormFst, cliffordNormSnd] at hsum
    have hp : ‖cliffordLowerPair x‖ ^ 2 =
        (x.1 : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x.1 : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
      rw [Complex.sq_norm, cliffordLowerPair, Complex.normSq_mk]
      ring
    have hs : √(1 + ‖(⟨(x.1 : EuclideanSpace ℝ (Fin 4)) 0, (x.1 : EuclideanSpace ℝ (Fin 4)) 1⟩ :
        ℂ) / (‖cliffordLowerPair x‖ : ℂ)‖ ^ 2) = 1 / ‖cliffordLowerPair x‖ := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_div, Complex.norm_real,
        norm_norm, div_pow, div_pow, Complex.sq_norm, Complex.normSq_mk, one_pow]
      field_simp
      nlinarith
    have hang : ((cliffordLowerAngle x : Circle) : ℂ) =
        cliffordLowerPair x / (‖cliffordLowerPair x‖ : ℂ) := rfl
    refine Subtype.ext (Subtype.ext ?_)
    dsimp only
    rw [hs, hang]
    ext i
    fin_cases i <;> simp [cliffordLowerPair] <;>
      exact div_mul_cancel₀ _ hn.ne'
  right_inv p := by
    have hs : (0 : ℝ) < √(1 + ‖(p.2 : ℂ)‖ ^ 2) := by positivity
    have hpair : cliffordLowerPair ⟨_, cliffordLowerInv_mem p⟩ =
        ((1 / √(1 + ‖(p.2 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.1 : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp [cliffordLowerPair] <;> ring
    have hnorm : ‖cliffordLowerPair ⟨_, cliffordLowerInv_mem p⟩‖ =
        1 / √(1 + ‖(p.2 : ℂ)‖ ^ 2) := by
      rw [hpair, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by positivity)]
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · show cliffordLowerPair _ / (‖cliffordLowerPair _‖ : ℂ) = _
      rw [hnorm, hpair, mul_div_assoc, mul_comm, div_mul_cancel₀]
      exact_mod_cast (by positivity : (1 / √(1 + ‖(p.2 : ℂ)‖ ^ 2) : ℝ) ≠ 0)
    · show (⟨_, _⟩ : ℂ) / _ = _
      rw [hnorm, div_eq_iff (by exact_mod_cast
        (by positivity : (1 / √(1 + ‖(p.2 : ℂ)‖ ^ 2) : ℝ) ≠ 0))]
      refine Complex.ext ?_ ?_ <;> simp <;> ring
  continuous_toFun := by
    refine cliffordLowerAngle.continuous.prodMk (Continuous.subtype_mk (Continuous.div₀ ?_
      (Complex.continuous_ofReal.comp continuous_cliffordLowerPair.norm) fun x => ?_) _)
    · have hp : ∀ i : Fin 4, Continuous fun x : cliffordLowerSide =>
          (x.1 : EuclideanSpace ℝ (Fin 4)) i := fun i =>
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
          (continuous_subtype_val.comp continuous_subtype_val)
      exact (Complex.equivRealProdCLM.symm.continuous.comp ((hp 0).prodMk (hp 1))).congr
        fun x => rfl
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (cliffordLowerSide_ne_zero x.2))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    have hs : ∀ p : Circle × closedBall (0 : ℂ) 1, √(1 + ‖(p.2 : ℂ)‖ ^ 2) ≠ 0 := fun p =>
      (Real.sqrt_pos.2 (by positivity)).ne'
    fin_cases i <;> simp <;> exact Continuous.div (by fun_prop) (by fun_prop) hs

/-- The exchange of the two pairs of coordinates carries the upper solid torus onto the lower
one. -/
noncomputable def cliffordSideSwap : cliffordUpperSide ≃ₜ cliffordLowerSide where
  toFun x := ⟨⟨!₂[(x.1 : EuclideanSpace ℝ (Fin 4)) 2, (x.1 : EuclideanSpace ℝ (Fin 4)) 3,
      (x.1 : EuclideanSpace ℝ (Fin 4)) 0, (x.1 : EuclideanSpace ℝ (Fin 4)) 1], by
    have h := mem_sphere_zero_iff_norm.1 x.1.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp at h ⊢
    linarith⟩, by
    have hx := x.2
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simpa using hx⟩
  invFun x := ⟨⟨!₂[(x.1 : EuclideanSpace ℝ (Fin 4)) 2, (x.1 : EuclideanSpace ℝ (Fin 4)) 3,
      (x.1 : EuclideanSpace ℝ (Fin 4)) 0, (x.1 : EuclideanSpace ℝ (Fin 4)) 1], by
    have h := mem_sphere_zero_iff_norm.1 x.1.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp at h ⊢
    linarith⟩, by
    have hx := x.2
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simpa using hx⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i <;> simp
  right_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i <;> simp <;> fun_prop

end Manifold3

import Canon.Lemmas.Montesinos.Polygon.Chamber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Pairs of lines in the hyperbolic plane

The hyperbolic plane is the future sheet in `Fin 3 → ℝ` with the form `x₀y₀ + x₁y₁ - x₂y₂`, a
line is the orthogonal of a unit vector.  Two lines meet exactly when the product `c` of the unit
vectors has absolute value below `1`, and then the product of the reflections has order dividing
`m` only if `c = -cos (k π / m)` with `0 < k < m`.

## Main results

* `PolygonPlane.form_mul_form_pos`
* `PolygonPlane.exists_future_orthogonal`, `PolygonPlane.sq_lt_one_of_orthogonal`
* `PolygonPlane.exists_eq_neg_cos`
* `PolygonPlane.exists_norm_le`, `PolygonPlane.norm_pow_le`
-/

noncomputable section

open MirrorChamber

namespace PolygonPlane

/-- The form of signature `(2, 1)`. -/
def form : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 + x 1 * y 1 - x 2 * y 2)
    (fun x y z => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem form_apply (x y : Fin 3 → ℝ) : form x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 :=
  rfl

theorem form_comm (x y : Fin 3 → ℝ) : form x y = form y x := by
  simp only [form_apply]; ring

/-- The future sheet of timelike vectors. -/
def future : Set (Fin 3 → ℝ) :=
  {x | form x x < 0 ∧ 0 < x 2}

/-- The last coordinate of a nonzero causal vector is not zero. -/
theorem coord_ne_zero {y : Fin 3 → ℝ} (hy : form y y ≤ 0) (hy0 : y ≠ 0) : y 2 ≠ 0 := by
  intro h2
  rw [form_apply, h2] at hy
  apply hy0
  have h0 : y 0 = 0 := mul_self_eq_zero.1
    (le_antisymm (by nlinarith [mul_self_nonneg (y 1)]) (mul_self_nonneg _))
  have h1 : y 1 = 0 := mul_self_eq_zero.1
    (le_antisymm (by nlinarith [mul_self_nonneg (y 0)]) (mul_self_nonneg _))
  funext i
  fin_cases i <;> assumption

/-- A future timelike vector and a nonzero causal vector pair with the sign opposite to that of the
last coordinate of the second. -/
theorem form_mul_coord_neg {x y : Fin 3 → ℝ} (hx : x ∈ future) (hy : form y y ≤ 0) (hy0 : y ≠ 0) :
    form x y * y 2 < 0 := by
  obtain ⟨hxx, hx2⟩ := hx
  have hy2 := coord_ne_zero hy hy0
  rw [form_apply] at hxx hy ⊢
  have hb : 0 < (y 2) ^ 2 := by positivity
  have key : (x 0 * y 0 + x 1 * y 1) ^ 2 ≤
      (x 0 * x 0 + x 1 * x 1) * (y 0 * y 0 + y 1 * y 1) := by
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
  have h2 : (x 0 * x 0 + x 1 * x 1) * (y 0 * y 0 + y 1 * y 1) <
      (x 2 * x 2) * (y 2 * y 2) := by
    rcases (add_nonneg (mul_self_nonneg (y 0)) (mul_self_nonneg (y 1))).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact mul_pos (mul_pos hx2 hx2) (mul_self_pos.2 hy2)
    · exact mul_lt_mul_of_pos_right (show x 0 * x 0 + x 1 * x 1 < x 2 * x 2 by linarith) h |>.trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (mul_self_nonneg _))
  have hsq : (x 0 * y 0 + x 1 * y 1) ^ 2 < (x 2 * y 2) ^ 2 := by nlinarith
  rcases lt_or_gt_of_ne hy2 with h | h
  · have hlt : x 2 * y 2 < x 0 * y 0 + x 1 * y 1 := by
      nlinarith [mul_pos hx2 (neg_pos.2 h)]
    exact mul_neg_of_pos_of_neg (by linarith) h
  · have hlt : x 0 * y 0 + x 1 * y 1 < x 2 * y 2 := by nlinarith [mul_pos hx2 h]
    exact mul_neg_of_neg_of_pos (by linarith) h

/-- Two future timelike vectors pair negatively. -/
theorem form_neg {x y : Fin 3 → ℝ} (hx : x ∈ future) (hy : y ∈ future) : form x y < 0 := by
  have h := form_mul_coord_neg hx hy.1.le fun h => by have := hy.2; simp [h] at this
  nlinarith [hy.2]

/-- A nonzero causal vector pairs with the same sign with all future timelike vectors. -/
theorem form_mul_form_pos {p u v : Fin 3 → ℝ} (hp : form p p ≤ 0) (hp0 : p ≠ 0)
    (hu : u ∈ future) (hv : v ∈ future) : 0 < form p u * form p v := by
  have a := form_mul_coord_neg hu hp hp0
  have b := form_mul_coord_neg hv hp hp0
  rw [form_comm p u, form_comm p v]
  have hc : 0 < (p 2) ^ 2 := by
    have := coord_ne_zero hp hp0
    positivity
  nlinarith [mul_pos (neg_pos.2 a) (neg_pos.2 b)]

/-- The orthogonal of a timelike vector is positive definite. -/
theorem form_self_pos {z x : Fin 3 → ℝ} (hz : z ∈ future) (hzx : form z x = 0) (hx : x ≠ 0) :
    0 < form x x := by
  by_contra h
  have := form_mul_coord_neg hz (not_lt.1 h) hx
  simp [hzx] at this

/-- A vector with negative self-pairing has a sign that puts it in the future. -/
theorem smul_mem_future {x : Fin 3 → ℝ} (hx : form x x < 0) :
    x ∈ future ∨ -x ∈ future := by
  have h2 : x 2 ≠ 0 := coord_ne_zero hx.le fun h => by simp [h] at hx
  rcases lt_or_gt_of_ne h2 with h | h
  · refine Or.inr ⟨?_, by simpa using h⟩
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hx
  · exact Or.inl ⟨hx, h⟩

/-- Positive combinations of future vectors are future. -/
theorem add_mem_future {x y : Fin 3 → ℝ} (hx : x ∈ future) (hy : y ∈ future) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) : a • x + b • y ∈ future := by
  constructor
  · have hxy := form_neg hx hy
    have hxx := hx.1
    have hyy := hy.1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      form_comm y x]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      nlinarith [mul_pos hab hab]
    · nlinarith [mul_pos ha' ha', mul_nonneg hb hb, mul_nonneg ha hb]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      simpa using mul_pos hab hy.2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)

/-- Reflections keep the future. -/
theorem reflect_mem_future {u x : Fin 3 → ℝ} (hu : form u u = 1) (hx : x ∈ future) :
    reflect form u x ∈ future := by
  have hself : form (reflect form u x) (reflect form u x) = form x x := by
    rw [pairing_reflect form_comm, reflect_reflect hu]
  have hx' : form x (reflect form u x) < 0 := by
    rw [reflect_apply, map_sub, map_smul, smul_eq_mul, form_comm u x]
    nlinarith [hx.1, mul_self_nonneg (form x u)]
  rcases smul_mem_future (hself.trans_lt hx.1) with h | h
  · exact h
  · have := form_neg hx h
    rw [map_neg] at this
    linarith

/-- The product of two vectors orthogonal to both. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)]

theorem form_cross_left (u v : Fin 3 → ℝ) : form u (cross u v) = 0 := by
  simp only [form_apply, cross, Matrix.cons_val]; ring

theorem form_cross_right (u v : Fin 3 → ℝ) : form v (cross u v) = 0 := by
  simp only [form_apply, cross, Matrix.cons_val]; ring

theorem form_cross_self (u v : Fin 3 → ℝ) :
    form (cross u v) (cross u v) = form u v ^ 2 - form u u * form v v := by
  simp only [form_apply, cross, Matrix.cons_val]; ring

/-- Vectors orthogonal to two meeting lines are multiples of the cross product. -/
theorem exists_smul_cross {u v z : Fin 3 → ℝ} (hne : cross u v ≠ 0) (hu : form u z = 0)
    (hv : form v z = 0) : ∃ t : ℝ, z = t • cross u v := by
  rw [form_apply] at hu hv
  set w := cross u v with hw
  have k01 : z 0 * w 1 = z 1 * w 0 := by
    simp only [hw, cross, Matrix.cons_val]; linear_combination u 2 * hv - v 2 * hu
  have k02 : z 0 * w 2 = z 2 * w 0 := by
    simp only [hw, cross, Matrix.cons_val]; linear_combination u 1 * hv - v 1 * hu
  have k12 : z 1 * w 2 = z 2 * w 1 := by
    simp only [hw, cross, Matrix.cons_val]; linear_combination v 0 * hu - u 0 * hv
  have key : ∀ i j, z i * w j = z j * w i := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | assumption | (symm; assumption)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine ⟨z j / w j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  exact key i j

/-- Meeting lines have a common point. -/
theorem exists_future_orthogonal {u v : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1)
    (hc : form u v ^ 2 < 1) : ∃ z ∈ future, form u z = 0 ∧ form v z = 0 := by
  have h : form (cross u v) (cross u v) < 0 := by rw [form_cross_self, hu, hv]; linarith
  rcases smul_mem_future h with h | h
  · exact ⟨_, h, form_cross_left u v, form_cross_right u v⟩
  · exact ⟨_, h, by simp [form_cross_left], by simp [form_cross_right]⟩

/-- Lines with a common point meet. -/
theorem sq_lt_one_of_orthogonal {u v z : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1)
    (hz : z ∈ future) (huz : form u z = 0) (hvz : form v z = 0) (h1 : u ≠ v) (h2 : u ≠ -v) :
    form u v ^ 2 < 1 := by
  set y := u - form u v • v with hy
  have hzy : form z y = 0 := by
    simp [hy, form_comm z u, form_comm z v, huz, hvz]
  have hyy : form y y = 1 - form u v ^ 2 := by
    simp [hy, hu, hv, form_comm v u]; ring
  by_cases h0 : y = 0
  · have e : u = form u v • v := sub_eq_zero.1 h0
    have : form u v ^ 2 = 1 := by
      rw [h0] at hyy; simp at hyy; linarith
    rcases sq_eq_one_iff.1 this with h | h
    · exact absurd (by rw [e, h, one_smul]) h1
    · exact absurd (by rw [e, h, neg_smul, one_smul]) h2
  · have := form_self_pos hz hzy h0
    linarith

/-- The coefficients of the powers of a product of two reflections. -/
def coeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => -(2 * c) * coeff c (k + 1) - coeff c k

/-- The powers of the product of two reflections on the second normal. -/
theorem pow_apply_right {u v : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1) (k : ℕ) :
    ((reflect form u * reflect form v) ^ (k + 1)) v =
      -coeff (form u v) (2 * k + 2) • u - coeff (form u v) (2 * k + 1) • v := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, Module.End.mul_apply, reflect_self hv, map_neg, reflect_apply,
      coeff, sub_zero, mul_one]
    module
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, coeff, coeff]
    simp only [Module.End.mul_apply, reflect_apply, map_sub, map_smul, hu, hv, form_comm v u,
      coeff]
    module

/-- The coefficients grow when the lines do not meet. -/
theorem natCast_le_abs_coeff {c : ℝ} (hc : 1 ≤ c ^ 2) (k : ℕ) :
    (k : ℝ) ≤ |coeff c k| ∧ |coeff c k| + 1 ≤ |coeff c (k + 1)| := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    refine ⟨by push_cast; linarith, ?_⟩
    have h2 : 2 ≤ |2 * c| := by
      rw [abs_mul, abs_two]
      nlinarith [sq_abs c, abs_nonneg c]
    have h3 : |2 * c * coeff c (k + 1)| - |coeff c k| ≤ |coeff c (k + 2)| := by
      rw [coeff, show -(2 * c) * coeff c (k + 1) - coeff c k =
        -(2 * c * coeff c (k + 1) + coeff c k) by ring, abs_neg]
      have := abs_add_le (2 * c * coeff c (k + 1) + coeff c k) (-coeff c k)
      rw [add_neg_cancel_right, abs_neg] at this
      linarith
    rw [abs_mul] at h3
    nlinarith [ih.2, abs_nonneg (coeff c (k + 1))]

/-- The coefficients of meeting lines. -/
theorem coeff_mul_sin (φ : ℝ) : ∀ k : ℕ,
    coeff (-Real.cos φ) k * Real.sin φ = Real.sin (k * φ)
  | 0 => by simp [coeff]
  | 1 => by simp [coeff]
  | k + 2 => by
    rw [coeff, sub_mul, mul_assoc, coeff_mul_sin φ (k + 1), coeff_mul_sin φ k]
    push_cast
    rw [show ((k : ℝ) + 2) * φ = ((k : ℝ) + 1) * φ + φ by ring,
      show (k : ℝ) * φ = ((k : ℝ) + 1) * φ - φ by ring, Real.sin_add, Real.sin_sub]
    ring

/-- Two different lines have independent normals. -/
theorem eq_zero_of_smul_add {u v : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1)
    (h1 : u ≠ v) (h2 : u ≠ -v) {a b : ℝ} (h : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    have e : u = (-b / a) • v := by
      rw [eq_neg_of_add_eq_zero_left h |> fun e => (eq_inv_smul_iff₀ ha).2 e, smul_neg, smul_smul,
        ← neg_smul]
      congr 1
      ring
    have h3 := hu
    rw [e] at h3
    simp [hv] at h3
    rcases mul_self_eq_one_iff.1 h3 with h' | h'
    · exact h1 (by rw [e, h', one_smul])
    · exact h2 (by rw [e, h', neg_smul, one_smul])
  subst ha
  refine ⟨rfl, ?_⟩
  have h3 := congrArg (form v) h
  simpa [hv] using h3

/-- **Lines whose reflections have a product of finite order.**  They meet, at an angle
`k π / m`. -/
theorem exists_eq_neg_cos {u v : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1) (h1 : u ≠ v)
    (h2 : u ≠ -v) {m : ℕ} (hm : m ≠ 0) (hpow : (reflect form u * reflect form v) ^ m = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ form u v = -Real.cos (k * Real.pi / m) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have e := pow_apply_right hu hv m'
  rw [Nat.succ_eq_add_one] at hpow
  rw [hpow, Module.End.one_apply] at e
  obtain ⟨e0, e1⟩ := eq_zero_of_smul_add hu hv h1 h2
    (a := coeff (form u v) (2 * m' + 2)) (b := coeff (form u v) (2 * m' + 1) + 1)
    (by rw [add_smul, one_smul]; linear_combination (norm := module) e)
  have hc : form u v ^ 2 < 1 := by
    by_contra hc
    have h := (natCast_le_abs_coeff (not_lt.1 hc) (2 * m' + 2)).1
    rw [e0, abs_zero] at h
    push_cast at h
    linarith
  set φ := Real.arccos (-form u v) with hφ
  have habs : |form u v| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hl, hr⟩ := abs_lt.1 habs
  have hcos : Real.cos φ = -form u v := Real.cos_arccos (by linarith) (by linarith)
  have hφ0 : 0 < φ := Real.arccos_pos.2 (by linarith)
  have hφπ : φ < Real.pi := Real.arccos_lt_pi.2 (by linarith)
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hneg : form u v = -Real.cos φ := by rw [hcos, neg_neg]
  have s2 := coeff_mul_sin φ (2 * m' + 2)
  have s1 := coeff_mul_sin φ (2 * m' + 1)
  rw [← hneg] at s1 s2
  rw [e0, zero_mul] at s2
  rw [show coeff (form u v) (2 * m' + 1) = -1 by linarith] at s1
  set ψ : ℝ := (2 * m' + 2 : ℕ) * φ with hψ
  have hs : Real.sin ψ = 0 := s2.symm
  have hcψ : Real.cos ψ = 1 := by
    rw [show ((2 * m' + 1 : ℕ) : ℝ) * φ = ψ - φ by rw [hψ]; push_cast; ring, Real.sin_sub, hs]
      at s1
    nlinarith
  obtain ⟨l, hl'⟩ := (Real.cos_eq_one_iff ψ).1 hcψ
  have hψ0 : 0 < ψ := by rw [hψ]; positivity
  have hψ1 : ψ < 2 * Real.pi * (m' + 1) := by
    rw [hψ]; push_cast; nlinarith
  have hl0 : (0 : ℝ) < l := by nlinarith [Real.pi_pos]
  have hl1 : (l : ℝ) < (m' + 1 : ℕ) := by push_cast; nlinarith [Real.pi_pos]
  lift l to ℕ using le_of_lt (by exact_mod_cast hl0) with k
  push_cast at hl0 hl1 hl'
  refine ⟨k, Nat.cast_pos.1 hl0, ?_, ?_⟩
  · exact_mod_cast hl1
  · rw [hneg]
    congr 2
    rw [eq_div_iff (by positivity)]
    rw [hψ] at hl'
    push_cast at hl' ⊢
    linarith

/-- Vectors with bounded products with a bounded timelike vector of fixed norm are bounded. -/
theorem exists_norm_le {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ C : ℝ, ∀ z : Fin 3 → ℝ, z ∈ future → form z z = -δ → ‖z‖ ≤ R → ∀ x : Fin 3 → ℝ,
      |form x x| ≤ R → |form z x| ≤ R → ‖x‖ ≤ C := by
  refine ⟨√((R + R * R / δ) * (3 * (R * R)) / δ) + R / δ * R,
    fun z hz hzz hzR x hxx hzx => ?_⟩
  have hR : 0 ≤ R := (abs_nonneg _).trans hxx
  set t := -(form z x / δ) with ht
  set y := x - t • z with hy
  have hzy : form z y = 0 := by
    simp only [hy, map_sub, map_smul, smul_eq_mul, hzz, ht]
    field_simp
    ring
  have hyy : form y y = form x x + form z x * form z x / δ := by
    simp only [hy, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hzz,
      form_comm x z, ht]
    field_simp
    ring
  have hA : |form y y| ≤ R + R * R / δ := by
    rw [hyy]
    refine (abs_add_le _ _).trans (add_le_add hxx ?_)
    rw [abs_div, abs_mul, abs_of_pos hδ]
    gcongr
  have hx : x = y + t • z := by rw [hy, sub_add_cancel]
  rw [hx]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  swap
  · rw [norm_smul, Real.norm_eq_abs, ht, abs_neg, abs_div, abs_of_pos hδ]
    gcongr
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ((le_div_iff₀ hδ).2 ?_)
  have hz2 : ∀ j, z j * z j ≤ R * R := fun j => by
    have h := (norm_le_pi_norm z j).trans hzR
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_le.1 h]
  rw [form_apply] at hzy hzz
  have hcs : (y 2 * z 2) ^ 2 ≤ (y 0 * y 0 + y 1 * y 1) * (z 0 * z 0 + z 1 * z 1) := by
    rw [show y 2 * z 2 = y 0 * z 0 + y 1 * z 1 by linarith]
    nlinarith [sq_nonneg (y 0 * z 1 - y 1 * z 0)]
  have hA0 := le_trans (le_abs_self _) hA
  have hA1 : 0 ≤ R + R * R / δ := by positivity
  rw [form_apply] at hA0
  have hb : (y 0 * y 0 + y 1 * y 1) * δ ≤ (R + R * R / δ) * (z 2 * z 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hA0 (mul_self_nonneg (z 2))]
  have h2 : y 2 * y 2 * δ ≤ (R + R * R / δ) * (z 0 * z 0 + z 1 * z 1) := by
    have hq : 0 ≤ z 0 * z 0 + z 1 * z 1 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have h3 : y 2 * y 2 * δ * (z 2 * z 2) ≤
        (R + R * R / δ) * (z 0 * z 0 + z 1 * z 1) * (z 2 * z 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hcs hδ.le, mul_le_mul_of_nonneg_left hb hq]
    exact le_of_mul_le_mul_right h3 (mul_self_pos.2 hz.2.ne')
  have e0 := mul_le_mul_of_nonneg_left (hz2 0) hA1
  have e1 := mul_le_mul_of_nonneg_left (hz2 1) hA1
  have e2 := mul_le_mul_of_nonneg_left (hz2 2) hA1
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, sq]
  · linarith [mul_nonneg (mul_self_nonneg (y 1)) hδ.le, mul_nonneg hA1 (mul_self_nonneg R)]
  · linarith [mul_nonneg (mul_self_nonneg (y 0)) hδ.le, mul_nonneg hA1 (mul_self_nonneg R)]
  · linarith [mul_nonneg hA1 (mul_self_nonneg R)]

/-- Meeting lines: the powers of the product of the reflections are bounded on each vector. -/
theorem norm_pow_le {u v : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1)
    (hc : form u v ^ 2 < 1) (x : Fin 3 → ℝ) :
    ∃ C : ℝ, ∀ k : ℕ, ‖((reflect form u * reflect form v) ^ k) x‖ ≤ C := by
  obtain ⟨z, hz, huz, hvz⟩ := exists_future_orthogonal hu hv hc
  set T := reflect form u * reflect form v
  obtain ⟨C, hC⟩ := exists_norm_le (δ := -form z z) (neg_pos.2 hz.1)
    (‖z‖ + |form x x| + |form z x|)
  have hTform : ∀ a b, form (T a) (T b) = form a b := fun a b => by
    simp only [T, Module.End.mul_apply]
    rw [pairing_reflect form_comm, reflect_reflect hu, pairing_reflect form_comm,
      reflect_reflect hv]
  have hTz : T z = z := by simp [T, reflect_apply, huz, hvz]
  have hk : ∀ k : ℕ, form ((T ^ k) x) ((T ^ k) x) = form x x ∧ form z ((T ^ k) x) = form z x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, hTform]
      refine ⟨ih.1, ?_⟩
      conv_lhs => rw [← hTz]
      rw [hTform, ih.2]
  refine ⟨C, fun k => hC z hz (neg_neg _).symm ?_ _ ?_ ?_⟩
  · linarith [abs_nonneg (form x x), abs_nonneg (form z x)]
  · rw [(hk k).1]; linarith [abs_nonneg (form z x), norm_nonneg z]
  · rw [(hk k).2]; linarith [abs_nonneg (form x x), norm_nonneg z]

end PolygonPlane

end

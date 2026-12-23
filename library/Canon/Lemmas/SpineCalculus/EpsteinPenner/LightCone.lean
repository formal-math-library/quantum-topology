/-
The light cone of Hermitian matrices in the coordinates of the Klein model.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.Hyperbolic.SiteCells.Tetrahedra
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The light cone and the Klein model

The height `x₀₀ + x₁₁` of a Hermitian matrix and the three coordinates `kleinMap` identify the
space of Hermitian matrices with `ℝ × ℝ³`. The point `klein x` is the point of the Klein model on
the ray of `x`; on the null vectors it is compatible with `Hyperbolic.kleinPoint`.

## Main results

* `SpineCalculus.EpsteinPenner.polar_le_polar_mul_polar`: the polar form of two vectors of the
  closed cone is at most the product of their values at a point.
* `SpineCalculus.EpsteinPenner.exists_polar_eq`: the polar form is nondegenerate.
* `SpineCalculus.EpsteinPenner.eq_zero_of_sum_three`: three null vectors of different rays are
  linearly independent.
-/

noncomputable section

open Complex ComplexConjugate Hyperbolic Hyperbolic.SiteCells
open scoped OnePoint

namespace SpineCalculus.EpsteinPenner

/-- The polar form with `x` of two vectors of the closed cone is at most the product of their
values at a unit vector of the open cone. -/
theorem polar_le_polar_mul_polar {v x y : Space} (hv : v ∈ causal) (hx : x ∈ causal)
    (hy : y ∈ future) (hy1 : quad y = 1) : polar v x ≤ polar v y * polar x y := by
  have hb := snd_pos_of_mem_future hy
  have ha := hy.1
  have hx' := norm_sq_le_of_mem_causal hx
  have hy' : ‖y.2.2‖ ^ 2 = y.1 * y.2.1 - 1 := by
    rw [quad, ← Complex.sq_norm] at hy1
    linarith
  have hre := re_mul_conj_le x.2.2 y.2.2
  have key : ∀ s t c d : ℝ, 0 ≤ s → 0 ≤ t → 0 < c →
      ‖x.2.2‖ ^ 2 ≤ s * t → ‖y.2.2‖ ^ 2 = c * d - 1 →
      s ≤ (s * d + t * c - 2 * (x.2.2 * conj y.2.2).re) * c := by
    intro s t c d hs ht hc hst hcd
    have h1 : s * ‖y.2.2‖ ^ 2 + t * c ^ 2 - 2 * c * (‖x.2.2‖ * ‖y.2.2‖) ≥ 0 := by
      rcases hs.lt_or_eq with hs' | hs'
      · have : s * (s * ‖y.2.2‖ ^ 2 + t * c ^ 2 - 2 * c * (‖x.2.2‖ * ‖y.2.2‖)) ≥ 0 := by
          nlinarith [sq_nonneg (s * ‖y.2.2‖ - c * ‖x.2.2‖),
            mul_le_mul_of_nonneg_left hst (sq_nonneg c)]
        exact nonneg_of_mul_nonneg_right this hs'
      · subst hs'
        have : ‖x.2.2‖ = 0 := by nlinarith [sq_nonneg ‖x.2.2‖]
        rw [this]; nlinarith [mul_nonneg ht (sq_nonneg c)]
    nlinarith [mul_le_mul_of_nonneg_left hre hc.le]
  have hz : polar x y • y - x ∈ causal := by
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ polar x y * y.1 - x.1
      rw [polar_apply, sub_nonneg]
      exact key x.1 x.2.1 y.1 y.2.1 hx.1 hx.2.1 ha hx' hy'
    · show 0 ≤ polar x y * y.2.1 - x.2.1
      rw [polar_apply, sub_nonneg]
      have := key x.2.1 x.1 y.2.1 y.1 hx.2.1 hx.1 hb (by rwa [mul_comm]) (by rwa [mul_comm])
      linarith
    · have e : polar x y • y - x = polar x y • y + (-1 : ℝ) • x := by
        rw [neg_one_smul, sub_eq_add_neg]
      rw [e, quad_add, quad_smul, quad_smul, map_smul, map_smul, LinearMap.smul_apply, hy1,
        polar_comm y x, smul_eq_mul, smul_eq_mul]
      linarith [hx.2.2]
  have := polar_nonneg hv hz
  rw [map_sub, map_smul, smul_eq_mul] at this
  linarith

/-- Every linear form on Hermitian matrices is the polar form with exactly one vector. -/
theorem exists_polar_eq (φ : Space →ₗ[ℝ] ℝ) : ∃ x : Space, polar x = φ := by
  refine ⟨(φ (0, 1, 0), φ (1, 0, 0), (-φ (0, 0, 1) / 2 : ℝ) + (-φ (0, 0, I) / 2 : ℝ) * I),
    LinearMap.ext fun y => ?_⟩
  have e : y = y.1 • ((1, 0, 0) : Space) + y.2.1 • ((0, 1, 0) : Space) +
      y.2.2.re • ((0, 0, 1) : Space) + y.2.2.im • ((0, 0, I) : Space) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp
  conv_rhs => rw [e]
  simp only [map_add, map_smul, smul_eq_mul, polar_apply]
  simp
  ring

/-- A vector with zero polar form against all vectors is zero. -/
theorem eq_zero_of_forall_polar_eq_zero {x : Space} (h : ∀ y, polar x y = 0) : x = 0 := by
  refine eq_of_forall_polar_ofPoint_eq fun p => ?_
  rw [h, map_zero, LinearMap.zero_apply]

/-- Three null vectors of the cone on different rays are linearly independent. -/
theorem eq_zero_of_sum_three {u v w : Space} (hu : quad u = 0) (hv : quad v = 0) (hw : quad w = 0)
    (huv : polar u v ≠ 0) (huw : polar u w ≠ 0) (hvw : polar v w ≠ 0) {a b c : ℝ}
    (h : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hu' : polar u u = 0 := by rw [polar_self, hu, mul_zero]
  have hv' : polar v v = 0 := by rw [polar_self, hv, mul_zero]
  have hw' : polar w w = 0 := by rw [polar_self, hw, mul_zero]
  have e : ∀ y, a * polar u y + b * polar v y + c * polar w y = 0 := fun y => by
    have := congrArg (fun z => polar z y) h
    simpa using this
  have eu := e u
  have ev := e v
  have ew := e w
  rw [hu', mul_zero, zero_add, polar_comm v u, polar_comm w u] at eu
  rw [hv', mul_zero, add_zero, polar_comm w v] at ev
  rw [hw', mul_zero, add_zero] at ew
  have ha : a = 0 := by
    have : 2 * a * (polar u v * polar u w) = 0 := by
      linear_combination polar u w * ev + polar u v * ew - polar v w * eu
    simpa [huv, huw] using this
  subst ha
  simp only [zero_mul, zero_add] at ev ew
  exact ⟨rfl, (mul_eq_zero.1 ew).resolve_right hvw, (mul_eq_zero.1 ev).resolve_right hvw⟩

/-- The height of a vector of Hermitian matrices: the trace. -/
def height : Space →ₗ[ℝ] ℝ where
  toFun x := x.1 + x.2.1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- The three coordinates of a Hermitian matrix orthogonal to the identity. -/
def kleinMap : Space →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![2 * x.2.2.re, 2 * x.2.2.im, x.1 - x.2.1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

/-- The point of the Klein model on the ray of a vector. -/
def klein (x : Space) : Fin 3 → ℝ := (height x)⁻¹ • kleinMap x

/-- The vector of height one over a point of the Klein model. -/
def ofKlein (u : Fin 3 → ℝ) : Space :=
  ((1 + u 2) / 2, (1 - u 2) / 2, ((u 0 / 2 : ℝ) : ℂ) + ((u 1 / 2 : ℝ) : ℂ) * I)

/-- The vector over a point has height one. -/
theorem height_ofKlein (u : Fin 3 → ℝ) : height (ofKlein u) = 1 := by
  show (1 + u 2) / 2 + (1 - u 2) / 2 = (1 : ℝ)
  ring

/-- The vector over a point lies over it. -/
theorem klein_ofKlein (u : Fin 3 → ℝ) : klein (ofKlein u) = u := by
  rw [klein, height_ofKlein, inv_one, one_smul]
  show ![_, _, _] = u
  ext i
  fin_cases i <;> simp [ofKlein] <;> ring

/-- A vector of height one is the vector over its point of the Klein model. -/
theorem ofKlein_klein {x : Space} (hx : height x = 1) : ofKlein (klein x) = x := by
  rw [klein, hx, inv_one, one_smul]
  have h : x.1 + x.2.1 = 1 := hx
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein, kleinMap] <;> linarith

/-- A vector is its height times the vector over its point of the Klein model. -/
theorem height_smul_ofKlein_klein {x : Space} (hx : height x ≠ 0) :
    height x • ofKlein (klein x) = x := by
  have e : klein ((height x)⁻¹ • x) = klein x := by
    rw [klein, klein, map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hx, inv_one, one_smul]
  rw [← e, ofKlein_klein (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]),
    smul_smul, mul_inv_cancel₀ hx, one_smul]

/-- A nonzero vector of the closed cone has positive height. -/
theorem height_pos {x : Space} (hx : x ∈ causal) (hx0 : x ≠ 0) : 0 < height x := by
  refine lt_of_le_of_ne (add_nonneg hx.1 hx.2.1) fun h => hx0 ?_
  have h' : x.1 + x.2.1 = 0 := h.symm
  have h1 : x.1 = 0 := by linarith [hx.1, hx.2.1]
  have h2 : x.2.1 = 0 := by linarith
  have h3 := hx.2.2
  simp [quad, h1] at h3
  exact Prod.ext h1 (Prod.ext h2 (Complex.normSq_eq_zero.1 (le_antisymm h3 (normSq_nonneg _))))

/-- The point of the Klein model of a null vector is the point of the sphere at its ideal point. -/
theorem klein_eq_kleinPoint {v : Space} (hv : v ∈ causal) (hv0 : v ≠ 0) (hq : quad v = 0) :
    klein v = kleinPoint (nullPoint v) := by
  rw [quad] at hq
  by_cases hb : v.2.1 = 0
  · have hw : v.2.2 = 0 := by simpa [hb, normSq_eq_zero] using hq
    have ha : v.1 ≠ 0 := fun ha => hv0 (Prod.ext ha (Prod.ext hb hw))
    rw [nullPoint, if_pos hb]
    ext i
    fin_cases i <;> simp [klein, height, kleinMap, kleinPoint, idealPointMatrix, hb, hw, ha]
  · rw [nullPoint, if_neg hb]
    have ha : v.1 = normSq v.2.2 / v.2.1 := by field_simp; linarith
    have hpos : normSq v.2.2 + v.2.1 ^ 2 ≠ 0 := by
      have := pow_pos (lt_of_le_of_ne hv.2.1 (Ne.symm hb)) 2
      linarith [normSq_nonneg v.2.2]
    ext i
    fin_cases i <;>
      simp [klein, height, kleinMap, kleinPoint, idealPointMatrix, ha] <;>
      norm_cast <;> field_simp

/-- The polar form with a vector, as an affine function of the Klein model. -/
def polarAffine (d : Space) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ where
  toFun u := polar d (ofKlein u)
  linear :=
    { toFun := fun u => polar d (ofKlein u - ofKlein 0)
      map_add' := fun u v => by
        rw [← map_add]
        refine congrArg _ ?_
        refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein] <;> ring
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg _ ?_
        refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein] <;> ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_add]
    refine congrArg _ ?_
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein] <;> ring

/-- The value of the affine function of a vector. -/
theorem polarAffine_apply (d : Space) (u : Fin 3 → ℝ) : polarAffine d u = polar d (ofKlein u) :=
  rfl

/-- The polar form at a vector is its height times the affine function at its point. -/
theorem height_mul_polarAffine_klein (d : Space) {x : Space} (hx : height x ≠ 0) :
    height x * polarAffine d (klein x) = polar d x := by
  rw [polarAffine_apply, ← smul_eq_mul, ← map_smul, height_smul_ofKlein_klein hx]

end SpineCalculus.EpsteinPenner

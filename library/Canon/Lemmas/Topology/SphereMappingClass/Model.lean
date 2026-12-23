/-
The unit sphere of three-space as the one-point compactification of the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The sphere as the one-point compactification of the plane

The stereographic projection from the point `(1, 0, 0)` maps the point `x` of the unit sphere of
`ℝ³` to the complex number `(x₁ + i x₂) / (1 - x₀)`; its inverse maps `z` to the point
`(|z|² - 1, 2 Re z, 2 Im z) / (|z|² + 1)`.  It identifies the sphere with the one-point
compactification of the plane, and the reflection `x₂ ↦ -x₂` with the complex conjugation.

* `SphereMappingClass.stereoHomeomorph`: the plane is homeomorphic to the sphere without the
  point `(1, 0, 0)`.
* `SphereMappingClass.exists_homeomorph_sphere_onePoint`: the homeomorphism of the sphere with
  the one-point compactification of the plane, and its compatibility with the reflection.
-/

open Metric OnePoint

namespace SphereMappingClass

/-- A vector of `ℝ³` has norm one if and only if the squares of its coordinates add up to one. -/
theorem norm_eq_one_iff (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- The point of the unit sphere over the complex number `z` under the stereographic projection
from the point `(1, 0, 0)`. -/
noncomputable def stereoInv (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1), 2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1),
    2 * z.im / (z.re ^ 2 + z.im ^ 2 + 1)], by
    have h : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
    rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring⟩

/-- The pole `(1, 0, 0)` of the stereographic projection. -/
noncomputable def pole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[1, 0, 0], by rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]; simp⟩

/-- A point of the unit sphere other than the pole has first coordinate different from one. -/
theorem one_sub_ne_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ≠ pole) :
    1 - x.1 0 ≠ 0 := by
  intro h
  have h0 : x.1 0 = 1 := by linarith
  have hn := (norm_eq_one_iff x.1).1 (mem_sphere_zero_iff_norm.1 x.2)
  rw [h0] at hn
  have h1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
  have h2 : x.1 2 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
  refine hx (Subtype.ext ?_)
  ext i
  fin_cases i <;> simp [pole, h0, h1, h2]

/-- The stereographic projection from the point `(1, 0, 0)`, as a homeomorphism of the plane
with the complement of that point in the unit sphere; its inverse maps `x` to
`(x₁ + i x₂) / (1 - x₀)`. -/
noncomputable def stereoHomeomorph :
    ℂ ≃ₜ {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ pole} where
  toFun z := ⟨stereoInv z, fun h => by
    have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 0) h
    have hd : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
    simp only [stereoInv, pole, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
    rw [div_eq_one_iff_eq hd] at h0
    linarith⟩
  invFun x := ⟨x.1.1 1 / (1 - x.1.1 0), x.1.1 2 / (1 - x.1.1 0)⟩
  left_inv z := by
    have hd : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
    have h1 : 1 - (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1) =
        2 / (z.re ^ 2 + z.im ^ 2 + 1) := by
      field_simp
      ring
    simp only [stereoInv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h1]
    apply Complex.ext
    · change 2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1) / (2 / (z.re ^ 2 + z.im ^ 2 + 1)) = z.re
      field_simp
    · change 2 * z.im / (z.re ^ 2 + z.im ^ 2 + 1) / (2 / (z.re ^ 2 + z.im ^ 2 + 1)) = z.im
      field_simp
  right_inv x := by
    have hd := one_sub_ne_zero x.2
    have hn := (norm_eq_one_iff x.1.1).1 (mem_sphere_zero_iff_norm.1 x.1.2)
    have h1 : (x.1.1 1 / (1 - x.1.1 0)) ^ 2 + (x.1.1 2 / (1 - x.1.1 0)) ^ 2 + 1 =
        2 / (1 - x.1.1 0) := by
      field_simp
      linear_combination hn
    have h2 : (x.1.1 1 / (1 - x.1.1 0)) ^ 2 + (x.1.1 2 / (1 - x.1.1 0)) ^ 2 - 1 =
        2 * x.1.1 0 / (1 - x.1.1 0) := by
      field_simp
      linear_combination hn
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i
    · change ((x.1.1 1 / (1 - x.1.1 0)) ^ 2 + (x.1.1 2 / (1 - x.1.1 0)) ^ 2 - 1) /
        ((x.1.1 1 / (1 - x.1.1 0)) ^ 2 + (x.1.1 2 / (1 - x.1.1 0)) ^ 2 + 1) = x.1.1 0
      rw [h1, h2]
      field_simp
    · change 2 * (x.1.1 1 / (1 - x.1.1 0)) /
        ((x.1.1 1 / (1 - x.1.1 0)) ^ 2 + (x.1.1 2 / (1 - x.1.1 0)) ^ 2 + 1) = x.1.1 1
      rw [h1]
      field_simp
    · change 2 * (x.1.1 2 / (1 - x.1.1 0)) /
        ((x.1.1 1 / (1 - x.1.1 0)) ^ 2 + (x.1.1 2 / (1 - x.1.1 0)) ^ 2 + 1) = x.1.1 2
      rw [h1]
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hd : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := fun z => by positivity
    fun_prop (disch := exact hd _)
  continuous_invFun := by
    have hc : ∀ i : Fin 3, Continuous
        fun x : {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ pole} => x.1.1 i :=
      fun i => by fun_prop
    have hd : Continuous
        fun x : {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ pole} => 1 - x.1.1 0 :=
      continuous_const.sub (hc 0)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((hc 1).div hd fun x => one_sub_ne_zero x.2).prodMk
        ((hc 2).div hd fun x => one_sub_ne_zero x.2))

/-- The unit sphere of `ℝ³` is the one-point compactification of the plane, in such a way that
the reflection in the plane `x₂ = 0` is the complex conjugation. -/
theorem exists_homeomorph_sphere_onePoint :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint ℂ,
      ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        y.1 0 = x.1 0 → y.1 1 = x.1 1 → y.1 2 = -x.1 2 →
          e y = Complex.conjCLE.toHomeomorph.onePointCongr (e x) := by
  have hf : Topology.IsEmbedding fun z : ℂ => (stereoHomeomorph z).1 :=
    Topology.IsEmbedding.subtypeVal.comp stereoHomeomorph.isEmbedding
  have hy : Set.range (fun z : ℂ => (stereoHomeomorph z).1) = {pole}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (stereoHomeomorph z).2
    · intro hx
      exact ⟨stereoHomeomorph.symm ⟨x, hx⟩,
        congrArg Subtype.val (stereoHomeomorph.apply_symm_apply ⟨x, hx⟩)⟩
  set E := OnePoint.equivOfIsEmbeddingOfRangeEq pole _ hf hy with hE
  -- the inverse carries the conjugation to the reflection
  have key : ∀ a : OnePoint ℂ,
      (E (Complex.conjCLE.toHomeomorph.onePointCongr a)).1 0 = (E a).1 0 ∧
      (E (Complex.conjCLE.toHomeomorph.onePointCongr a)).1 1 = (E a).1 1 ∧
      (E (Complex.conjCLE.toHomeomorph.onePointCongr a)).1 2 = -(E a).1 2 := by
    intro a
    induction a using OnePoint.rec with
    | infty =>
      change pole.1 0 = pole.1 0 ∧ pole.1 1 = pole.1 1 ∧ pole.1 2 = -pole.1 2
      simp [pole]
    | coe z =>
      change (stereoInv (starRingEnd ℂ z)).1 0 = (stereoInv z).1 0 ∧
        (stereoInv (starRingEnd ℂ z)).1 1 = (stereoInv z).1 1 ∧
        (stereoInv (starRingEnd ℂ z)).1 2 = -(stereoInv z).1 2
      simp [stereoInv, neg_div]
  refine ⟨E.symm, fun x y h0 h1 h2 => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  obtain ⟨k0, k1, k2⟩ := key (E.symm x)
  rw [Homeomorph.apply_symm_apply] at k0 k1 k2
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0.trans k0.symm
  · exact h1.trans k1.symm
  · exact h2.trans k2.symm

end SphereMappingClass

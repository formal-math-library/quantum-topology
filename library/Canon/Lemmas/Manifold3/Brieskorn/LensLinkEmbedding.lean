/-
The lens space `L(4, 1)` embedded onto the link of `z₀² + z₁² + z₂⁴`.
-/
import Canon.Lemmas.Manifold3.Brieskorn.WeightedNormalize
import Canon.Lemmas.Manifold3.LensFundamentalCycle
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SphereCover
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LocalHomeomorph
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The lens space `L(4, 1)` on the surface `z₀² + z₁² + z₂⁴ = 0`

With `u = x₀ + ix₁` and `v = x₂ - ix₃` the quaternion `i` acts by `(u, v) ↦ (iu, -iv)`, and
`(u⁴ - v⁴, i (u⁴ + v⁴), √2 uv)` maps the orbit space of `{1, i, -1, -i}` onto the points of
norm `1` of the surface.  As `(u, v)` orient `ℝ⁴` negatively, the orientation of the boundary of
the surface in the ball is the reversed one of the orbit space.

The set and the orientation are written out, so that the file does not depend on the definition
of Brieskorn manifolds.

## Main results

* `Manifold3.exists_lensSurfaceEmbedding`: the embedding, its image and the sign of the square of
  the Kähler form along it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Module Complex Metric Set Function

noncomputable section

namespace Manifold3

/-- Renumbering by an equality of a number with itself keeps an orientation. -/
theorem orientation_reindex_finCongr_self {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (h : n = n) (θ : _root_.Orientation ℝ W (Fin n)) :
    _root_.Orientation.reindex ℝ W (finCongr h) θ = θ := by
  simp

/-! ### Coordinates of `ℝ⁴` and the homogeneous map -/

/-- The coordinate `x₀ + ix₁`. -/
def lensFst : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0) +
    I • ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1)

/-- The coordinate `x₂ - ix₃`. -/
def lensSnd : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2) -
    I • ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 3)

/-- The first coordinate in components. -/
theorem lensFst_apply (x : EuclideanSpace ℝ (Fin 4)) : lensFst x = (x 0 : ℂ) + I * (x 1 : ℂ) := by
  simp [lensFst]

/-- The second coordinate in components. -/
theorem lensSnd_apply (x : EuclideanSpace ℝ (Fin 4)) : lensSnd x = (x 2 : ℂ) - I * (x 3 : ℂ) := by
  simp [lensSnd]

/-- The two coordinates determine the point. -/
theorem eq_of_lensFst_eq_of_lensSnd_eq {x y : EuclideanSpace ℝ (Fin 4)}
    (h₁ : lensFst x = lensFst y) (h₂ : lensSnd x = lensSnd y) : x = y := by
  rw [lensFst_apply, lensFst_apply, Complex.ext_iff] at h₁
  rw [lensSnd_apply, lensSnd_apply, Complex.ext_iff] at h₂
  simp at h₁ h₂
  ext i
  fin_cases i <;> simp [h₁, h₂]

/-- The map `(u, v) ↦ (u⁴ - v⁴, i (u⁴ + v⁴), √2 uv)` into the surface `z₀² + z₁² + z₂⁴ = 0`. -/
def lensMap (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![lensFst x ^ 4 - lensSnd x ^ 4, I * (lensFst x ^ 4 + lensSnd x ^ 4),
    (√2 : ℂ) * (lensFst x * lensSnd x)]

/-- The weights of the surface. -/
def lensWeight : Fin 3 → ℕ := ![2, 2, 1]

/-- The weights are positive. -/
theorem lensWeight_pos : ∀ i, 0 < lensWeight i := by decide

/-- The fourth power of the root of two. -/
theorem sqrt_two_pow_four : (√2 : ℂ) ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The map takes its values on the surface. -/
theorem sum_pow_lensMap (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i, lensMap x i ^ (![2, 2, 4] : Fin 3 → ℕ) i = 0 := by
  simp [lensMap, Fin.sum_univ_three, mul_pow, sqrt_two_pow_four]
  ring

/-- Off the origin the map does not vanish. -/
theorem lensMap_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) : lensMap x ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
  simp [lensMap] at h0 h1
  have hu : lensFst x = 0 := by
    refine eq_zero_of_pow_eq_zero (n := 4) ?_
    linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1
  have hv : lensSnd x = 0 := by
    refine eq_zero_of_pow_eq_zero (n := 4) ?_
    linear_combination (-1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1
  exact hx (eq_of_lensFst_eq_of_lensSnd_eq (by simpa using hu) (by simpa using hv))

/-- The map is smooth. -/
theorem contDiff_lensMap : ContDiff ℝ ∞ lensMap := by
  rw [contDiff_piLp]
  intro i
  have h₁ := lensFst.contDiff (n := (∞ : ℕ∞ω))
  have h₂ := lensSnd.contDiff (n := (∞ : ℕ∞ω))
  fin_cases i <;> simp [lensMap]
  · exact (h₁.pow 4).sub (h₂.pow 4)
  · exact contDiff_const.mul ((h₁.pow 4).add (h₂.pow 4))
  · exact contDiff_const.mul (h₁.mul h₂)

/-- The homogeneity of the map: a positive multiple of `x` gives a weighted scaling. -/
theorem lensMap_smul {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 4)) :
    lensMap (t • x) = weightScale lensWeight ((2 * Real.log t : ℝ) : ℂ) (lensMap x) := by
  have h : cexp ((2 * Real.log t : ℝ) : ℂ) = (t : ℂ) ^ 2 := by
    rw [← ofReal_exp, two_mul, Real.exp_add, Real.exp_log ht]
    push_cast
    ring
  ext i
  fin_cases i <;>
    simp only [lensMap, weightScale_apply, lensWeight, Complex.exp_nat_mul, h, map_smul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.real_smul] <;> ring

/-- The first vector of the differential. -/
def lensFrameFst (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![4 * lensFst x ^ 3, I * (4 * lensFst x ^ 3), (√2 : ℂ) * lensSnd x]

/-- The second vector of the differential. -/
def lensFrameSnd (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![-(4 * lensSnd x ^ 3), I * (4 * lensSnd x ^ 3), (√2 : ℂ) * lensFst x]

/-- The differential is complex linear in the two coordinates. -/
theorem fderiv_lensMap (x h : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ lensMap x h = lensFst h • lensFrameFst x + lensSnd h • lensFrameSnd x := by
  have hd : DifferentiableAt ℝ lensMap x := contDiff_lensMap.differentiable (by simp) x
  have hu := (lensFst.hasFDerivAt (x := x))
  have hv := (lensSnd.hasFDerivAt (x := x))
  ext i
  have hi : HasFDerivAt (fun y => lensMap y i)
      (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ) ∘L fderiv ℝ lensMap x) x :=
    (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt).comp x hd.hasFDerivAt
  fin_cases i
  · have := congrArg (fun T : _ →L[ℝ] ℂ => T h) (hi.unique ((hu.pow 4).sub (hv.pow 4)))
    simp [lensFrameFst, lensFrameSnd] at this ⊢
    rw [this]
    ring
  · have := congrArg (fun T : _ →L[ℝ] ℂ => T h)
      (hi.unique (((hu.pow 4).add (hv.pow 4)).const_mul I))
    simp [lensFrameFst, lensFrameSnd] at this ⊢
    rw [this]
    ring
  · have := congrArg (fun T : _ →L[ℝ] ℂ => T h) (hi.unique ((hu.mul hv).const_mul (√2 : ℂ)))
    simp [lensFrameFst, lensFrameSnd] at this ⊢
    rw [this]
    ring

/-- Euler's formula for the map. -/
theorem fderiv_lensMap_self (x : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ lensMap x x = (2 : ℝ) • weightMul lensWeight (lensMap x) := by
  rw [fderiv_lensMap]
  ext i
  fin_cases i <;> simp [lensFrameFst, lensFrameSnd, lensMap, lensWeight] <;> ring

/-- The vector `(zᵢ / pᵢ)` of the exponents `2, 2, 4`. -/
theorem toLp_div_two_two_four (z : EuclideanSpace ℂ (Fin 3)) :
    WithLp.toLp 2 (fun i => z i / ((![2, 2, 4] : Fin 3 → ℕ) i : ℂ)) =
      (1 / 4 : ℝ) • weightMul lensWeight z := by
  ext i
  fin_cases i <;> simp [lensWeight] <;> ring

/-- Through vectors `A`, `B` and the coordinates `(u, v)` the square of the Kähler form is a
negative multiple of the determinant. -/
theorem im_inner_lensCoordinates (A B : EuclideanSpace ℂ (Fin 3))
    (h : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    ((inner ℂ (lensFst (h 0) • A + lensSnd (h 0) • B) (lensFst (h 1) • A + lensSnd
          (h 1) • B)).im * (inner ℂ (lensFst (h 2) • A + lensSnd (h 2) • B) (lensFst
          (h 3) • A + lensSnd (h 3) • B)).im -
        (inner ℂ (lensFst (h 0) • A + lensSnd (h 0) • B) (lensFst (h 2) • A + lensSnd
          (h 2) • B)).im * (inner ℂ (lensFst (h 1) • A + lensSnd (h 1) • B) (lensFst
          (h 3) • A + lensSnd (h 3) • B)).im +
        (inner ℂ (lensFst (h 0) • A + lensSnd (h 0) • B) (lensFst (h 3) • A + lensSnd
          (h 3) • B)).im * (inner ℂ (lensFst (h 1) • A + lensSnd (h 1) • B) (lensFst
          (h 2) • A + lensSnd (h 2) • B)).im) =
      -(‖A‖ ^ 2 * ‖B‖ ^ 2 - ‖inner ℂ A B‖ ^ 2) *
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det h := by
  have hω : ∀ a b : EuclideanSpace ℝ (Fin 4),
      (inner ℂ (lensFst a • A + lensSnd a • B) (lensFst b • A + lensSnd b • B)).im =
        ‖A‖ ^ 2 * (a 0 * b 1 - a 1 * b 0) + ‖B‖ ^ 2 * (a 3 * b 2 - a 2 * b 3) +
          (inner ℂ A B).im * (a 0 * b 2 - b 0 * a 2 + (-(a 1 * b 3) + b 1 * a 3)) +
          (inner ℂ A B).re * (-(a 0 * b 3) + b 0 * a 3 - (a 1 * b 2 - b 1 * a 2)) := by
    intro a b
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, lensFst_apply, lensSnd_apply]
    rw [← inner_conj_symm B A]
    simp [← ofReal_pow, -inner_conj_symm]
    ring
  rw [hω, hω, hω, hω, hω, hω, Complex.sq_norm (inner ℂ A B), normSq_apply, Basis.det_apply,
    Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove,
    Matrix.submatrix_apply]
  ring

/-- Adding multiples of the first vector to the others keeps a determinant. -/
theorem det_cons_add_smul (x : EuclideanSpace ℝ (Fin 4)) (c : Fin 3 → ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons x fun j => v j + c j • x) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons x v) := by
  have hcons : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin 4), Fin.cons x f = ![x, f 0, f 1, f 2] :=
    fun f => by funext i; fin_cases i <;> rfl
  rw [hcons, hcons]
  simp [Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Basis.toMatrix_apply, Fin.succAbove, Matrix.submatrix_apply]
  ring

/-! ### The embedding of the orbit space -/

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Multiplication by `i` in the coordinates. -/
theorem lens_coords_iQuat_mul (a : ℍ[ℝ]) :
    lensFst (Quaternion.linearIsometryEquivTuple (Quaternion.iQuatB * a)) =
        I * lensFst (Quaternion.linearIsometryEquivTuple a) ∧
      lensSnd (Quaternion.linearIsometryEquivTuple (Quaternion.iQuatB * a)) =
        -(I * lensSnd (Quaternion.linearIsometryEquivTuple a)) := by
  constructor <;>
    simp [lensFst_apply, lensSnd_apply,
      Quaternion.iQuat_re, Quaternion.iQuat_imI, Quaternion.iQuat_imJ, Quaternion.iQuat_imK,
      Complex.ext_iff]

/-- The members of the group and the fourth roots of unity. -/
theorem exists_lens_coords_mul :
    (∀ g ∈ Quaternion.quarterSubgroup, ∃ c : ℂ, c ^ 4 = 1 ∧ ∀ a : ℍ[ℝ],
      lensFst (Quaternion.linearIsometryEquivTuple ((g : ℍ[ℝ]) * a)) =
          c * lensFst (Quaternion.linearIsometryEquivTuple a) ∧
        lensSnd (Quaternion.linearIsometryEquivTuple ((g : ℍ[ℝ]) * a)) =
          c⁻¹ * lensSnd (Quaternion.linearIsometryEquivTuple a)) ∧
    ∀ c : ℂ, c = 1 ∨ c = I ∨ c = -1 ∨ c = -I → ∃ g ∈ Quaternion.quarterSubgroup, ∀ a : ℍ[ℝ],
      lensFst (Quaternion.linearIsometryEquivTuple ((g : ℍ[ℝ]) * a)) =
          c * lensFst (Quaternion.linearIsometryEquivTuple a) ∧
        lensSnd (Quaternion.linearIsometryEquivTuple ((g : ℍ[ℝ]) * a)) =
          c⁻¹ * lensSnd (Quaternion.linearIsometryEquivTuple a) := by
  have key : ∀ (g : sphere (0 : ℍ[ℝ]) 1) (c : ℂ),
      (g = 1 ∧ c = 1 ∨ g = Quaternion.iUnitB ∧ c = I ∨ g = -1 ∧ c = -1 ∨
        g = -Quaternion.iUnitB ∧ c = -I) → ∀ a : ℍ[ℝ],
      lensFst (Quaternion.linearIsometryEquivTuple ((g : ℍ[ℝ]) * a)) =
          c * lensFst (Quaternion.linearIsometryEquivTuple a) ∧
        lensSnd (Quaternion.linearIsometryEquivTuple ((g : ℍ[ℝ]) * a)) =
          c⁻¹ * lensSnd (Quaternion.linearIsometryEquivTuple a) := by
    intro g c h a
    have hi := lens_coords_iQuat_mul a
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 1 from rfl, one_mul, inv_one, one_mul, one_mul]
      exact ⟨rfl, rfl⟩
    · rw [inv_I, neg_mul]
      exact hi
    · rw [show ((-1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = -1 from rfl, inv_neg, inv_one]
      simp only [neg_mul, one_mul, map_neg, and_self]
    · rw [show ((-Quaternion.iUnitB : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = -Quaternion.iQuatB from rfl,
        inv_neg, inv_I]
      simp only [neg_mul, neg_neg, map_neg, hi.1, hi.2, and_self]
  refine ⟨fun g hg => ?_, fun c hc => ?_⟩
  · rcases Quaternion.mem_quarterSubgroup_iff.1 hg with h | h | h | h
    · exact ⟨1, one_pow 4, key g 1 (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨I, I_pow_four, key g I (Or.inr (Or.inl ⟨h, rfl⟩))⟩
    · exact ⟨-1, by norm_num, key g _ (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))⟩
    · exact ⟨-I, by rw [neg_pow, I_pow_four]; norm_num,
        key g _ (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))⟩
  · rcases hc with h | h | h | h
    · exact ⟨1, one_mem _, key _ c (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨_, Quaternion.mem_quarterSubgroup_iff.2 (Or.inr (Or.inl rfl)),
        key _ c (Or.inr (Or.inl ⟨rfl, h⟩))⟩
    · exact ⟨_, Quaternion.mem_quarterSubgroup_iff.2 (Or.inr (Or.inr (Or.inl rfl))),
        key _ c (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩
    · exact ⟨_, Quaternion.mem_quarterSubgroup_iff.2 (Or.inr (Or.inr (Or.inr rfl))),
        key _ c (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))⟩

/-- The fourth roots of a fourth power. -/
theorem eq_or_of_pow_four_eq {s t : ℂ} (h : s ^ 4 = t ^ 4) :
    ∃ c : ℂ, (c = 1 ∨ c = I ∨ c = -1 ∨ c = -I) ∧ s = c * t := by
  have h0 : (s - t) * ((s - I * t) * ((s + t) * (s + I * t))) = 0 := by
    linear_combination h - (t ^ 2 * (s - t) * (s + t)) * I_sq
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h0
  rcases h0 with h0 | h0 | h0 | h0
  · exact ⟨1, by simp, by simp [h0]⟩
  · exact ⟨I, by simp, h0⟩
  · exact ⟨-1, by simp, by simp [h0]⟩
  · exact ⟨-I, by simp, by simp [h0]⟩

/-- Two points of the sphere have one image exactly when the map takes one value on them. -/
theorem sphereCover_quarter_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCover Quaternion.quarterSubgroup x = sphereCover Quaternion.quarterSubgroup y ↔
      lensMap y = lensMap x := by
  have hcoe : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (z : EuclideanSpace ℝ (Fin 4)) =
      Quaternion.linearIsometryEquivTuple (Quaternion.unitSphereHomeomorph.symm z : ℍ[ℝ]) :=
    fun z => by rw [← Quaternion.coe_unitSphereHomeomorph, Homeomorph.apply_symm_apply]
  obtain ⟨hcoord, hgroup⟩ := exists_lens_coords_mul
  rw [sphereCover_def, sphereCover_def, SphereQuotient.mk_eq_mk_iff]
  constructor
  · rintro ⟨g, hgG, hba⟩
    obtain ⟨c, hc, hga⟩ := hcoord g hgG
    obtain ⟨h₁, h₂⟩ := hga (Quaternion.unitSphereHomeomorph.symm x : ℍ[ℝ])
    rw [← Metric.unitSphere.coe_mul, ← hba, ← hcoe, ← hcoe] at h₁ h₂
    have hc0 : c ≠ 0 := fun h => by simp [h] at hc
    ext i
    fin_cases i <;> simp [lensMap, h₁, h₂, mul_pow, inv_pow, hc]
    field_simp
  · intro h
    have e0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
    have e1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
    have e2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
    simp only [lensMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
    set u := lensFst (x : EuclideanSpace ℝ (Fin 4)) with hu
    set v := lensSnd (x : EuclideanSpace ℝ (Fin 4)) with hv
    set u' := lensFst (y : EuclideanSpace ℝ (Fin 4)) with hu'
    set v' := lensSnd (y : EuclideanSpace ℝ (Fin 4)) with hv'
    have hu4 : u' ^ 4 = u ^ 4 := mul_left_cancel₀ (mul_ne_zero I_ne_zero
      (by norm_num : (2 : ℂ) ≠ 0)) (by linear_combination I * e0 + e1)
    have hv4 : v' ^ 4 = v ^ 4 := mul_left_cancel₀ (mul_ne_zero I_ne_zero
      (by norm_num : (2 : ℂ) ≠ 0)) (by linear_combination -I * e0 + e1)
    have e2' : u' * v' = u * v := mul_left_cancel₀
      (fun h => by simpa [h] using sqrt_two_pow_four) e2
    obtain ⟨c, hc, h₁, h₂⟩ : ∃ c : ℂ, (c = 1 ∨ c = I ∨ c = -1 ∨ c = -I) ∧
        u' = c * u ∧ v' = c⁻¹ * v := by
      by_cases hu0 : u = 0
      · have hu'0 : u' = 0 := eq_zero_of_pow_eq_zero (n := 4) (by rw [hu4, hu0]; norm_num)
        obtain ⟨c, hc, h₂⟩ := eq_or_of_pow_four_eq hv4
        refine ⟨c⁻¹, ?_, by simp [hu0, hu'0], by rw [inv_inv, h₂]⟩
        rcases hc with rfl | rfl | rfl | rfl <;> simp [inv_I]
      · obtain ⟨c, hc, h₁⟩ := eq_or_of_pow_four_eq hu4
        have hc0 : c ≠ 0 := by rcases hc with rfl | rfl | rfl | rfl <;> simp
        refine ⟨c, hc, h₁, mul_left_cancel₀ (mul_ne_zero hc0 hu0) ?_⟩
        rw [← h₁, e2', h₁]
        field_simp
    obtain ⟨g, hgG, hga⟩ := hgroup c hc
    refine ⟨g, hgG, Subtype.ext (Quaternion.linearIsometryEquivTuple.injective
      (eq_of_lensFst_eq_of_lensSnd_eq ?_ ?_))⟩ <;>
      rw [Metric.unitSphere.coe_mul, ← hcoe]
    · rw [(hga _).1, ← hcoe, ← hu, ← hu', h₁]
    · rw [(hga _).2, ← hcoe, ← hv, ← hv', h₂]

/-- The two vectors of the differential off the origin are independent. -/
theorem lensFrame_gram_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    {S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)} (hS : Injective S) :
    0 < ‖S (lensFrameFst x)‖ ^ 2 * ‖S (lensFrameSnd x)‖ ^ 2 -
      ‖inner ℂ (S (lensFrameFst x)) (S (lensFrameSnd x))‖ ^ 2 := by
  have h2 : (√2 : ℂ) ≠ 0 := by
    intro h
    simpa [h] using sqrt_two_pow_four
  have hne : lensFst x ≠ 0 ∨ lensSnd x ≠ 0 := by
    by_contra! h
    exact hx (eq_of_lensFst_eq_of_lensSnd_eq (by simpa using h.1) (by simpa using h.2))
  have hA : lensFrameFst x ≠ 0 := fun h => by
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
    have h' := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
    simp [lensFrameFst, h2] at h0 h'
    exact hne.elim (fun k => k h0) fun k => k h'
  have hB : lensFrameSnd x ≠ 0 := fun h => by
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
    have h' := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
    simp [lensFrameSnd, h2] at h0 h'
    exact hne.elim (fun k => k h') fun k => k h0
  have hA' : S (lensFrameFst x) ≠ 0 := (hS.ne_iff' (map_zero S)).2 hA
  have hB' : S (lensFrameSnd x) ≠ 0 := (hS.ne_iff' (map_zero S)).2 hB
  have hlt : ‖inner ℂ (S (lensFrameFst x)) (S (lensFrameSnd x))‖ <
      ‖S (lensFrameFst x)‖ * ‖S (lensFrameSnd x)‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm _ _) fun h => ?_
    obtain ⟨c, hc, hBA⟩ := (norm_inner_eq_norm_iff hA' hB').1 h
    rw [← map_smul] at hBA
    have h := hS hBA
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
    have h' := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
    simp [lensFrameFst, lensFrameSnd] at h0 h1 h'
    have h1' : lensSnd x ^ 3 = c * lensFst x ^ 3 := mul_left_cancel₀ (mul_ne_zero I_ne_zero
      (by norm_num : (4 : ℂ) ≠ 0)) (by linear_combination h1)
    have hv : lensSnd x = 0 :=
      eq_zero_of_pow_eq_zero (n := 3) (by linear_combination (1 / 2 : ℂ) * h1' - (1 / 8 : ℂ) * h0)
    have hu : lensFst x = 0 := by
      refine (mul_eq_zero.1 (?_ : c * lensFst x ^ 3 = 0)).elim (fun k => absurd k hc)
        eq_zero_of_pow_eq_zero
      rw [← h1', hv]
      norm_num
    exact hne.elim (fun k => k hu) fun k => k hv
  nlinarith [norm_nonneg (inner ℂ (S (lensFrameFst x)) (S (lensFrameSnd x)))]

/-- The projection of the sphere onto the orbit space is surjective. -/
theorem surjective_sphereCover_quarter : Surjective (sphereCover Quaternion.quarterSubgroup) :=
  fun y => by
    obtain ⟨a, rfl⟩ := SphereQuotient.mk_surjective Quaternion.quarterSubgroup y
    exact ⟨Quaternion.unitSphereHomeomorph a, by
      rw [sphereCover_def, Homeomorph.symm_apply_apply]⟩

/-- The map of the sphere onto the link. -/
def lensLinkOnSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℂ (Fin 3) :=
  weightNormalize lensWeight (lensMap x)

/-- The map of the orbit space onto the link. -/
def lensLink (y : SphereQuotient Quaternion.quarterSubgroup) : EuclideanSpace ℂ (Fin 3) :=
  lensLinkOnSphere (surjInv surjective_sphereCover_quarter y)

/-- On the sphere the map does not vanish. -/
theorem lensMap_coe_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lensMap (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  lensMap_ne_zero (ne_zero_of_mem_unit_sphere x)

/-- On the sphere the two maps agree. -/
theorem lensLink_sphereCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lensLink (sphereCover Quaternion.quarterSubgroup x) = lensLinkOnSphere x := by
  simp only [lensLink, lensLinkOnSphere,
    (sphereCover_quarter_eq_iff _ x).1 (surjInv_eq surjective_sphereCover_quarter _)]

/-- The map of the sphere is smooth. -/
theorem contMDiff_lensLinkOnSphere :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ lensLinkOnSphere := fun x =>
  ((contDiffAt_weightNormalize lensWeight_pos (lensMap_coe_ne_zero x)).comp _
    contDiff_lensMap.contDiffAt).contMDiffAt.comp x (contMDiff_coe_sphere x)

/-- The map of the orbit space is smooth. -/
theorem contMDiff_lensLink : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ lensLink := by
  refine ((IsLocalDiffeomorph.of_le (SphereQuotient.isLocalDiffeomorph_mk _)
    (le_top : (∞ : ℕ∞ω) ≤ ω)).contMDiff_comp_iff
      (SphereQuotient.mk_surjective Quaternion.quarterSubgroup)).1 ?_
  have e : lensLink ∘ SphereQuotient.mk Quaternion.quarterSubgroup =
      lensLinkOnSphere ∘ Quaternion.unitSphereHomeomorph := funext fun a => by
    rw [comp_apply, comp_apply, ← lensLink_sphereCover, sphereCover_def,
      Homeomorph.symm_apply_apply]
  rw [e]
  exact contMDiff_lensLinkOnSphere.comp
    (Quaternion.contMDiff_unitSphereHomeomorph.of_le (by simp))

/-- The differential of a composite, applied to a vector. -/
theorem mfderiv_apply_of_comp_eq {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {q : N → M} {F : M → EuclideanSpace ℂ (Fin 3)}
    {G : N → EuclideanSpace ℂ (Fin 3)} (hG : ∀ z, F (q z) = G z) {x : N}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F (q x))
    (hq : MDifferentiableAt (𝓡 3) (𝓡 3) q x) (w : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) F (q x) (mfderiv (𝓡 3) (𝓡 3) q x w) = mvfderiv (𝓡 3) G x w := by
  obtain rfl : G = F ∘ q := funext fun z => (hG z).symm
  exact (congrArg (fun T => T w) (mfderiv_comp x hF hq)).symm

/-- On the sphere the square of the Kähler form, after the outward vector, is a negative multiple
of the volume form. -/
theorem exists_pos_im_inner_lensLinkOnSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x,
      let D : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
        mvfderiv (𝓡 3) lensLinkOnSphere x (v (finCongr finrank_euclideanSpace_fin.symm j))
      let a : EuclideanSpace ℂ (Fin 3) :=
        WithLp.toLp 2 fun i => lensLinkOnSphere x i / ((![2, 2, 4] : Fin 3 → ℕ) i : ℂ)
      ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) = -g * Manifold.sphereForm 3 x v := by
  obtain ⟨r, D', hD', hDv⟩ := exists_hasFDerivAt_weightNormalize_comp lensWeight_pos
    ((contDiff_lensMap.differentiable (by simp) (x : EuclideanSpace ℝ (Fin 4))).hasFDerivAt)
    (lensMap_coe_ne_zero x)
  set S := weightScale lensWeight
    (weightLog lensWeight (lensMap (x : EuclideanSpace ℝ (Fin 4))) : ℂ) with hSdef
  set A := S (lensFrameFst x) with hA
  set B := S (lensFrameSnd x) with hB
  refine ⟨(‖A‖ ^ 2 * ‖B‖ ^ 2 - ‖inner ℂ A B‖ ^ 2) / 8,
    div_pos (lensFrame_gram_pos (ne_zero_of_mem_unit_sphere x) (weightScale_injective _))
      (by norm_num), fun v => ?_⟩
  have hmf : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) lensLinkOnSphere x w =
      D' (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x w) :=
    fun w => by
    have h1 := mfderiv_comp x hD'.differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞) x).mdifferentiableAt
        (by simp))
    rw [show lensLinkOnSphere = (weightNormalize lensWeight ∘ lensMap) ∘ Subtype.val from rfl, h1,
      mfderiv_eq_fderiv, hD'.fderiv]
    rfl
  let d : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j =>
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x
      (v (finCongr finrank_euclideanSpace_fin.symm j))
  let c : Fin 3 → ℝ := fun j => r (d j) / 2
  have hS : ∀ (t : ℝ) z, S (t • z) = t • S z := fun t z => by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  have hlin : ∀ h, S (fderiv ℝ lensMap x h) = lensFst h • A + lensSnd h • B := fun h => by
    rw [fderiv_lensMap, map_add, map_smul, map_smul, hA, hB]
  have hout : WithLp.toLp 2 (fun i => lensLinkOnSphere x i / ((![2, 2, 4] : Fin 3 → ℕ) i : ℂ)) =
      (1 / 8 : ℝ) • S (fderiv ℝ lensMap x (x : EuclideanSpace ℝ (Fin 4))) := by
    rw [fderiv_lensMap_self, hS, smul_smul, toLp_div_two_two_four]
    norm_num
    ext i
    simp [lensLinkOnSphere, weightNormalize, hSdef]
    ring
  have hvec : ∀ j : Fin 3, mvfderiv (𝓡 3) lensLinkOnSphere x
      (v (finCongr finrank_euclideanSpace_fin.symm j)) =
        lensFst (d j + c j • (x : EuclideanSpace ℝ (Fin 4))) • A +
          lensSnd (d j + c j • (x : EuclideanSpace ℝ (Fin 4))) • B := fun j => by
    rw [← hlin]
    show mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) lensLinkOnSphere x
      (v (finCongr finrank_euclideanSpace_fin.symm j)) = _
    rw [hmf, hDv, map_add (fderiv ℝ lensMap x), map_smul (fderiv ℝ lensMap x),
      fderiv_lensMap_self, smul_smul, show c j * 2 = r (d j) by simp [c]]
  have hsph : Manifold.sphereForm 3 x v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin 4)) d) := rfl
  have hscale : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons ((1 / 8 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)))
        fun j => d j + c j • (x : EuclideanSpace ℝ (Fin 4))) =
      (1 / 8) * Manifold.sphereForm 3 x v := by
    rw [← Fin.update_cons_zero (α := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 4))
      (x : EuclideanSpace ℝ (Fin 4)) _ ((1 / 8 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))),
      AlternatingMap.map_update_smul, Fin.update_cons_zero, det_cons_add_smul, smul_eq_mul, hsph]
  intro D a
  have ha : a = lensFst ((1 / 8 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) • A +
      lensSnd ((1 / 8 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) • B := by
    rw [← hlin, map_smul (fderiv ℝ lensMap x), hS]
    exact hout
  have key := im_inner_lensCoordinates A B (Fin.cons ((1 / 8 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)))
    fun j => d j + c j • (x : EuclideanSpace ℝ (Fin 4)))
  rw [hscale] at key
  rw [ha, show D 0 = _ from hvec 0, show D 1 = _ from hvec 1, show D 2 = _ from hvec 2]
  refine key.trans ?_
  ring

/-- Along the map of the orbit space the square of the Kähler form vanishes on no basis, and is
positive on the bases of the reversed orientation. -/
theorem im_inner_lensLink (y : SphereQuotient Quaternion.quarterSubgroup)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)) :
    let D : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
      mvfderiv (𝓡 3) lensLink y (b (finCongr finrank_euclideanSpace_fin.symm j))
    let a : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 fun i => lensLink y i / ((![2, 2, 4] : Fin 3 → ℕ) i : ℂ)
    ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) ≠ 0 ∧
      (b.orientation = (-SphereQuotient.orientation Quaternion.quarterSubgroup).toFun y →
        0 < ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im)) := by
  intro D a
  obtain ⟨x, rfl⟩ := surjective_sphereCover_quarter y
  obtain ⟨g, hg, hgv⟩ := exists_pos_im_inner_lensLinkOnSphere x
  obtain ⟨T, hT, hTo⟩ := preserves_sphereCover Quaternion.quarterSubgroup x
  set b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    b.map T.symm with hb₀
  have hpush : ∀ i, mvfderiv (𝓡 3) lensLink (sphereCover Quaternion.quarterSubgroup x) (b i) =
      mvfderiv (𝓡 3) lensLinkOnSphere x (b₀ i) := fun i => by
    rw [← mfderiv_apply_of_comp_eq lensLink_sphereCover
      ((contMDiff_lensLink _).mdifferentiableAt (by simp))
      ((contMDiff_sphereCover Quaternion.quarterSubgroup x).mdifferentiableAt (by simp)),
      ← hT, hb₀, Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hval : ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) = -g * Manifold.sphereForm 3 x b₀ := by
    rw [← hgv]
    simp only [a, D, hpush, lensLink_sphereCover]
  have hne : Manifold.sphereForm 3 x b₀ ≠ 0 := fun h => by
    refine Manifold.sphereForm_ne_zero 3 x ?_
    rw [(Manifold.sphereForm 3 x).eq_smul_basis_det b₀, h, zero_smul]
  refine ⟨by rw [hval]; exact mul_ne_zero (neg_ne_zero.2 hg.ne') hne, fun hb => ?_⟩
  rw [hval, neg_mul, ← mul_neg]
  refine mul_pos hg ?_
  have hb₀o : b₀.orientation = -(Manifold.sphereOrientation 3).toFun x := by
    rw [hb₀, Basis.orientation_map, hb]
    show _root_.Orientation.map _ T.symm
      (-(SphereQuotient.orientation Quaternion.quarterSubgroup).toFun
        (sphereCover Quaternion.quarterSubgroup x)) = _
    rw [← hTo]
    refine (congrArg _ (congrArg Neg.neg (orientation_reindex_finCongr_self _ _))).trans ?_
    refine (_root_.Orientation.map_neg _ _).trans (congrArg Neg.neg ?_)
    rw [← _root_.Orientation.map_symm]
    exact (_root_.Orientation.map _ T).symm_apply_apply _
  have hb' : rayOfNeZero ℝ b₀.det b₀.det_ne_zero =
      rayOfNeZero ℝ (-Manifold.sphereForm 3 x)
        (neg_ne_zero.2 (Manifold.sphereForm_ne_zero 3 x)) := by
    rw [← neg_rayOfNeZero]
    exact hb₀o
  have h2 := (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b₀ b₀.det (-Manifold.sphereForm 3 x)
    b₀.det_ne_zero (neg_ne_zero.2 (Manifold.sphereForm_ne_zero 3 x))).1 hb'
  rwa [b₀.det_self, one_mul, AlternatingMap.neg_apply] at h2

/-- The map of the orbit space is an immersion. -/
theorem injective_mfderiv_lensLink (y : SphereQuotient Quaternion.quarterSubgroup) :
    Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) lensLink y) := by
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) :=
    (mvfderiv (𝓡 3) lensLink y).toLinearMap
  refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
  by_contra hw0
  obtain ⟨i, hi⟩ : ∃ i, b.repr w i ≠ 0 := by
    by_contra! hall
    exact hw0 (b.repr.injective (by ext i; simpa using hall i))
  -- exchange `b i` for `w`
  have hli : LinearIndependent ℝ (update b i w) :=
    b.linearIndependent.update i w ⟨1, one_mem _, b.repr w, mem_nonZeroDivisors_of_ne_zero hi,
      by rw [one_smul, b.linearCombination_repr]⟩
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Fintype.card_fin _
  let b' := basisOfLinearIndependentOfCardEqFinrank' (update b i w) hli hcard
  obtain ⟨hne, -⟩ := im_inner_lensLink y b'
  have hzero : L (b' i) = 0 := by
    simp only [b', coe_basisOfLinearIndependentOfCardEqFinrank', update_self]
    exact hw
  obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).surjective i
  have key : ∀ a e₀ e₁ e₂ : EuclideanSpace ℂ (Fin 3), e₀ = 0 ∨ e₁ = 0 ∨ e₂ = 0 →
      ((inner ℂ a e₀).im * (inner ℂ e₁ e₂).im -
        (inner ℂ a e₁).im * (inner ℂ e₀ e₂).im +
        (inner ℂ a e₂).im * (inner ℂ e₀ e₁).im) = 0 := by
    rintro a e₀ e₁ e₂ (rfl | rfl | rfl) <;> simp
  refine hne (key _ _ _ _ ?_)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 :=
    (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j
  exacts [Or.inl hzero, Or.inr (Or.inl hzero), Or.inr (Or.inr hzero)]

/-- The map of the sphere takes its values on the link. -/
theorem lensLinkOnSphere_mem (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lensLinkOnSphere x ∈ 
      {z : EuclideanSpace ℂ (Fin 3) | ‖z‖ = 1 ∧ ∑ i, z i ^ (![2, 2, 4] : Fin 3 → ℕ) i = 0} := by
  refine ⟨norm_weightNormalize lensWeight_pos (lensMap_coe_ne_zero x), ?_⟩
  have he : ∀ z : ℂ, cexp (2 * z) = cexp z ^ 2 := fun z => by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hs : ∑ i, lensLinkOnSphere x i ^ (![2, 2, 4] : Fin 3 → ℕ) i =
      cexp (weightLog lensWeight (lensMap (x : EuclideanSpace ℝ (Fin 4)))) ^ 4 *
        ∑ i, lensMap (x : EuclideanSpace ℝ (Fin 4)) i ^ (![2, 2, 4] : Fin 3 → ℕ) i := by
    simp [lensLinkOnSphere, weightNormalize, Fin.sum_univ_three, mul_pow, lensWeight, he,
      ← pow_mul]
    ring
  rw [hs, sum_pow_lensMap, mul_zero]

/-- Every point of the surface is in the image of the map. -/
theorem exists_lensMap_eq {z : EuclideanSpace ℂ (Fin 3)}
    (hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 4 = 0) : ∃ x, lensMap x = z := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) ((z 0 - I * z 1) / 2) (n := 4)
    (by norm_num)
  have h2 : (√2 : ℂ) ≠ 0 := fun h => by simpa [h] using sqrt_two_pow_four
  obtain ⟨v, hv, huv⟩ : ∃ v : ℂ, v ^ 4 = (-z 0 - I * z 1) / 2 ∧ (√2 : ℂ) * (u * v) = z 2 := by
    by_cases hu0 : u = 0
    · obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) ((-z 0 - I * z 1) / 2) (n := 4)
        (by norm_num)
      refine ⟨v, hv, ?_⟩
      have h0 : (z 0 - I * z 1) / 2 = 0 := by rw [← hu, hu0]; norm_num
      have : z 2 ^ 4 = 0 := by
        linear_combination hz + (-2 * (z 0 + I * z 1)) * h0 - (z 1 ^ 2) * I_sq
      rw [hu0, eq_zero_of_pow_eq_zero this]
      simp
    · refine ⟨z 2 / ((√2 : ℂ) * u), ?_, by field_simp⟩
      rw [div_pow, mul_pow, sqrt_two_pow_four, div_eq_iff (by simp [hu0]), hu]
      linear_combination hz - (z 1 ^ 2) * I_sq
  refine ⟨WithLp.toLp 2 ![u.re, u.im, v.re, -v.im], ?_⟩
  have hxu : lensFst (WithLp.toLp 2 ![u.re, u.im, v.re, -v.im]) = u := by
    simp [lensFst_apply, Complex.ext_iff]
  have hxv : lensSnd (WithLp.toLp 2 ![u.re, u.im, v.re, -v.im]) = v := by
    simp [lensSnd_apply, Complex.ext_iff]
  ext i
  fin_cases i <;> simp [lensMap, hxu, hxv, hu, hv, huv]
  · ring
  · linear_combination (-z 1) * I_sq

/-- The map of the orbit space is onto the link. -/
theorem range_lensLink : range lensLink =
    {z : EuclideanSpace ℂ (Fin 3) | ‖z‖ = 1 ∧ ∑ i, z i ^ (![2, 2, 4] : Fin 3 → ℕ) i = 0} := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, rfl⟩
    exact lensLinkOnSphere_mem _
  · obtain ⟨hz1, hz2⟩ := hz
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz1
    obtain ⟨x, hxz⟩ := exists_lensMap_eq (z := z) (by simpa [Fin.sum_univ_three] using hz2)
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 fun h => by
      refine hz0 ?_
      rw [← hxz, h]
      ext i
      fin_cases i <;> simp [lensMap]
    let s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨‖x‖⁻¹ • x, by simp [norm_smul, hxn.ne']⟩
    refine ⟨sphereCover Quaternion.quarterSubgroup s, ?_⟩
    rw [lensLink_sphereCover]
    show weightNormalize lensWeight (lensMap (‖x‖⁻¹ • x)) = z
    rw [lensMap_smul (inv_pos.2 hxn), hxz, weightNormalize_weightScale lensWeight_pos _ hz0,
      weightNormalize_of_norm_eq_one lensWeight_pos hz1]

/-- The map of the orbit space is injective. -/
theorem injective_lensLink : Injective lensLink := fun y y' h => by
  obtain ⟨x, rfl⟩ := surjective_sphereCover_quarter y
  obtain ⟨x', rfl⟩ := surjective_sphereCover_quarter y'
  rw [lensLink_sphereCover, lensLink_sphereCover] at h
  obtain ⟨t, ht⟩ := exists_eq_weightScale h
  refine (sphereCover_quarter_eq_iff x x').2 ?_
  set a := Real.exp (t / 2) • (x : EuclideanSpace ℝ (Fin 4)) with ha
  have ht' : lensMap (x' : EuclideanSpace ℝ (Fin 4)) = lensMap a := by
    rw [ht, ha, lensMap_smul (Real.exp_pos _), Real.log_exp, mul_div_cancel₀ _ two_ne_zero]
  have hn : ∀ b : EuclideanSpace ℝ (Fin 4),
      ‖lensFst b‖ ^ 2 + ‖lensSnd b‖ ^ 2 = ‖b‖ ^ 2 := fun b => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm]
    simp [lensFst_apply, lensSnd_apply, normSq_apply]
    ring
  have e0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) ht'
  have e1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) ht'
  simp only [lensMap, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have hu4 : lensFst (x' : EuclideanSpace ℝ (Fin 4)) ^ 4 = lensFst a ^ 4 :=
    mul_left_cancel₀ (mul_ne_zero I_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
      (by linear_combination I * e0 + e1)
  have hv4 : lensSnd (x' : EuclideanSpace ℝ (Fin 4)) ^ 4 = lensSnd a ^ 4 :=
    mul_left_cancel₀ (mul_ne_zero I_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
      (by linear_combination -I * e0 + e1)
  have hnu := congrArg (fun z : ℂ => ‖z‖) hu4
  have hnv := congrArg (fun z : ℂ => ‖z‖) hv4
  simp only [norm_pow] at hnu hnv
  rw [pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)] at hnu hnv
  have hsum := hn (x' : EuclideanSpace ℝ (Fin 4))
  rw [hnu, hnv, hn a, ha, norm_eq_of_mem_sphere x', norm_smul, norm_eq_of_mem_sphere x, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_pow, sq_eq_one_iff] at hsum
  have h1 : Real.exp (t / 2) = 1 :=
    hsum.resolve_right fun h => by linarith [Real.exp_pos (t / 2)]
  rwa [ha, h1, one_smul] at ht'

/-- **The orbit space of `{1, i, -1, -i}` embeds onto the points of norm `1` of the surface**,
and carries the reversed orientation to that of the boundary of the surface in the ball. -/
theorem exists_lensSurfaceEmbedding :
    ∃ F : SphereQuotient Quaternion.quarterSubgroup → EuclideanSpace ℂ (Fin 3),
      Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F ∧
        range F =
          {z : EuclideanSpace ℂ (Fin 3) | ‖z‖ = 1 ∧ ∑ i, z i ^ (![2, 2, 4] : Fin 3 → ℕ) i = 0} ∧
        ∀ (y : SphereQuotient Quaternion.quarterSubgroup)
          (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)),
          b.orientation = (-SphereQuotient.orientation Quaternion.quarterSubgroup).toFun y →
            let D : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
              mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F y
                (b (finCongr finrank_euclideanSpace_fin.symm j))
            let a : EuclideanSpace ℂ (Fin 3) :=
              WithLp.toLp 2 fun i => F y i / ((![2, 2, 4] : Fin 3 → ℕ) i : ℂ)
            0 < ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) :=
  ⟨lensLink, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) contMDiff_lensLink
    injective_lensLink injective_mfderiv_lensLink, range_lensLink,
    fun y b hb => (im_inner_lensLink y b).2 hb⟩

end Manifold3

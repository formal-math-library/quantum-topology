/-
The complex affine quadric of dimension two and the two-sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Homotopy.Equiv

/-!
# The affine quadric `v₀² + v₁² + v₂² = 1` in `ℂ³`

With `v = a + i b` the equation reads `‖a‖² = 1 + ‖b‖²` and `a ⊥ b`, so the quadric retracts onto
the unit sphere of the real points.  Every level set `tr = t` of `SL₂(ℂ)` with `t² ≠ 4` is such a
quadric.

## Main results

* `FarTopology.SkeinFloer.nonempty_homotopyEquiv_quadric_sphere`: the quadric is homotopy
  equivalent to the two-sphere.
* `FarTopology.SkeinFloer.nonempty_homeomorph_traceLevel_quadric`: a regular trace level of
  `SL₂(ℂ)` is homeomorphic to the quadric.
-/

open Metric Matrix

namespace FarTopology.SkeinFloer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The pairs `(a, b)` with `‖a‖² = 1 + ‖b‖²` and `a ⊥ b`; for `F` the space `ℝⁿ` they are the
real and imaginary parts of the points of the quadric `∑ vₖ² = 1` in `ℂⁿ`. -/
abbrev realQuadric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set (F × F) :=
  {p | ‖p.1‖ ^ 2 = 1 + ‖p.2‖ ^ 2 ∧ inner ℝ p.1 p.2 = 0}

/-- The first component of a point of the quadric is not zero. -/
theorem norm_fst_pos_of_mem_realQuadric (p : realQuadric F) : 0 < ‖p.1.1‖ := by
  nlinarith [p.2.1, norm_nonneg p.1.1, sq_nonneg ‖p.1.2‖]

/-- The quadric retracts by a homotopy onto the unit sphere of its real points. -/
theorem nonempty_homotopyEquiv_quadric_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv (realQuadric F) (sphere (0 : F) 1)) := by
  have hne : ∀ p : realQuadric F, ‖p.1.1‖ ≠ 0 := fun p => (norm_fst_pos_of_mem_realQuadric p).ne'
  have hn : Continuous fun p : realQuadric F => ‖p.1.1‖⁻¹ • p.1.1 :=
    (Continuous.inv₀ (by fun_prop) hne).smul (by fun_prop)
  have hunit : ∀ p : realQuadric F, ‖‖p.1.1‖⁻¹ • p.1.1‖ = 1 := fun p => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne p)]
  let f : C(realQuadric F, sphere (0 : F) 1) :=
    ⟨fun p => ⟨‖p.1.1‖⁻¹ • p.1.1, mem_sphere_zero_iff_norm.2 (hunit p)⟩, hn.subtype_mk _⟩
  let g : C(sphere (0 : F) 1, realQuadric F) :=
    ⟨fun x => ⟨((x : F), 0), by simp [norm_eq_of_mem_sphere x]⟩, by fun_prop⟩
  have hmem : ∀ q : unitInterval × realQuadric F,
      (Real.sqrt (1 + (q.1 : ℝ) ^ 2 * ‖q.2.1.2‖ ^ 2) • (‖q.2.1.1‖⁻¹ • q.2.1.1),
        (q.1 : ℝ) • q.2.1.2) ∈ realQuadric F := by
    intro q
    constructor
    · have h : 0 ≤ 1 + (q.1 : ℝ) ^ 2 * ‖q.2.1.2‖ ^ 2 := by positivity
      rw [norm_smul, hunit q.2, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · simp [real_inner_smul_left, real_inner_smul_right, q.2.2.2]
  refine ⟨⟨f, g, ⟨{
      toFun := fun q => ⟨_, hmem q⟩
      continuous_toFun := by
        refine (Continuous.prodMk ?_ ?_).subtype_mk _
        · exact (by fun_prop : Continuous fun q : unitInterval × realQuadric F =>
            Real.sqrt (1 + (q.1 : ℝ) ^ 2 * ‖q.2.1.2‖ ^ 2)).smul (hn.comp continuous_snd)
        · fun_prop
      map_zero_left := fun p => by apply Subtype.ext; simp [f, g]
      map_one_left := fun p => by
        apply Subtype.ext
        have h : Real.sqrt (1 + ‖p.1.2‖ ^ 2) = ‖p.1.1‖ := by
          rw [← p.2.1, Real.sqrt_sq (norm_nonneg _)]
        simp [h, smul_inv_smul₀ (hne p)] }⟩, ?_⟩⟩
  have hid : f.comp g = ContinuousMap.id _ := by
    ext x
    simp [f, g, norm_eq_of_mem_sphere x]
  rw [hid]

/-- For `t² ≠ 4` the matrices of `SL₂(ℂ)` of trace `t` form a space homeomorphic to the quadric
of pairs of orthogonal vectors `a, b` of `ℝ³` with `‖a‖² = 1 + ‖b‖²`. -/
theorem nonempty_homeomorph_traceLevel_quadric {t : ℂ} (ht : t ^ 2 ≠ 4) :
    Nonempty ({A : SpecialLinearGroup (Fin 2) ℂ | Matrix.trace A.1 = t} ≃ₜ
      realQuadric (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 / 4 - 1) two_pos
  have hs0 : s ≠ 0 := fun h => ht (by rw [h] at hs; linear_combination (-4 : ℂ) * hs)
  let v : Matrix (Fin 2) (Fin 2) ℂ → Fin 3 → ℂ := fun A =>
    ![(A 0 0 - t / 2) / s, (A 0 1 + A 1 0) / (2 * s), (A 0 1 - A 1 0) / (2 * Complex.I * s)]
  let mat : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun w =>
    !![t / 2 + s * w 0, s * (w 1 + Complex.I * w 2);
      s * (w 1 - Complex.I * w 2), t / 2 - s * w 0]
  let cx : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ := fun p k =>
    (p.1 k : ℂ) + (p.2 k : ℂ) * Complex.I
  let rp : (Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun w =>
    (WithLp.toLp 2 fun k => (w k).re, WithLp.toLp 2 fun k => (w k).im)
  have hquad : ∀ w, rp w ∈ realQuadric (EuclideanSpace ℝ (Fin 3)) ↔
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    intro w
    simp only [realQuadric, Set.mem_ofPred_eq, rp]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Complex.ext_iff, pow_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Real.norm_eq_abs, abs_mul_abs_self, RCLike.inner_apply, conj_trivial]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hrc : ∀ p, rp (cx p) = p := by
    intro p
    apply Prod.ext <;> ext k <;> simp [rp, cx]
  have hcr : ∀ w, cx (rp w) = w := by
    intro w; funext k; simp [rp, cx, Complex.re_add_im]
  have hdet : ∀ w, (mat w).det = t ^ 2 / 4 - s ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    intro w
    simp only [mat, det_fin_two_of]
    linear_combination (s ^ 2 * w 2 ^ 2) * Complex.I_sq
  have hmv : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace A = t → mat (v A) = A := by
    intro A hA
    rw [trace_fin_two] at hA
    have hI := Complex.I_ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, v] <;> field_simp
    all_goals first | ring1 | linear_combination (-2 : ℂ) * hA
  have hvm : ∀ w, v (mat w) = w := by
    intro w
    have hI := Complex.I_ne_zero
    funext k
    fin_cases k <;> simp [mat, v] <;> field_simp <;> ring
  have h1 : ∀ A : {A : SpecialLinearGroup (Fin 2) ℂ | Matrix.trace A.1 = t},
      rp (v A.1.1) ∈ realQuadric (EuclideanSpace ℝ (Fin 3)) := by
    intro A
    rw [hquad]
    have h := hdet (v A.1.1)
    rw [hmv _ A.2, A.1.2, hs] at h
    have h' : (t ^ 2 / 4 - 1) ≠ 0 := hs ▸ pow_ne_zero 2 hs0
    exact mul_left_cancel₀ h' (by linear_combination h)
  have h2 : ∀ p : realQuadric (EuclideanSpace ℝ (Fin 3)), (mat (cx p.1)).det = 1 := by
    intro p
    rw [hdet, (hquad (cx p.1)).1 (by rw [hrc]; exact p.2), hs]
    ring
  exact ⟨{
    toFun := fun A => ⟨rp (v A.1.1), h1 A⟩
    invFun := fun p => ⟨⟨mat (cx p.1), h2 p⟩, by
      change Matrix.trace (mat (cx p.1)) = t
      simp [mat, trace_fin_two]⟩
    left_inv := fun A => by
      apply Subtype.ext; apply Subtype.ext
      simp only [hcr]
      exact hmv _ A.2
    right_inv := fun p => by
      apply Subtype.ext
      simp only [hvm, hrc]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      simp only [rp, v]
      fun_prop
    continuous_invFun := by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      simp only [mat, cx]
      fun_prop }⟩

end FarTopology.SkeinFloer

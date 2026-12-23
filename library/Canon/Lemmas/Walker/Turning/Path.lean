/-
The determinants of the graphs that a family of pseudo-unitary matrices moves.
-/
import Canon.Lemmas.Walker.Frames.Lagrangian
import Canon.Lemmas.Walker.Turning.Corner

/-!
# Graphs moved by a family of pseudo-unitary matrices

A continuous family of pseudo-unitary matrices moves the graphs of the identity matrix and of a
continuous family of unitary matrices.  The arguments of the determinants of the new graphs differ
by an argument of the determinants of the given matrices and by an explicit phase.

## Main result

* `ComparisonTheorems.Walker.argument_sub_eq`
-/

open Complex Set Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Type*} [TopologicalSpace S]

/-- The blocks `C` and `D` enter the determinant through a continuous phase. -/
lemma continuous_phase_block {A B C D M : S → Matrix n n ℂ}
    (h : ∀ s, IsPseudounitary (A s) (B s) (C s) (D s)) (hC : Continuous C) (hD : Continuous D)
    (hM : Continuous M) (hM' : ∀ s, M s ∈ unitaryGroup n ℂ) :
    Continuous fun s => phase (1 + (D s)⁻¹ * (C s * M s)) := by
  have hD' : Continuous fun s => (D s)⁻¹ := continuous_matrix_inv hD fun s =>
    (Matrix.isUnit_iff_isUnit_det _).2 (h s).det_ne_zero.isUnit
  exact continuous_phase (P := fun _ => 0) (by fun_prop) continuous_const fun s =>
    (h s).isContinued fun v => (normSqVec_mulVec_of_mem (Unitary.star_mem (hM' s)) v).le

/-- The arguments of the determinants of the graphs of `U` and of `1`, moved by a continuous family
of pseudo-unitary matrices. -/
lemma argument_sub_eq [PreconnectedSpace S] {A B C D U V W : S → Matrix n n ℂ}
    (h : ∀ s, IsPseudounitary (A s) (B s) (C s) (D s)) (hC : Continuous C) (hD : Continuous D)
    (hU : Continuous U) (hU' : ∀ s, U s ∈ unitaryGroup n ℂ)
    (hV : ∀ s, V s * (A s + B s * U s) = C s + D s * U s)
    (hW : ∀ s, W s * (A s + B s) = C s + D s) {θ η ω : S → ℝ} (hθ : Continuous θ)
    (hη : Continuous η) (hω : Continuous ω) (hθV : ∀ s, (V s).det = exp (2 * π * θ s * I))
    (hηW : ∀ s, (W s).det = exp (2 * π * η s * I)) (hωU : ∀ s, (U s).det = exp (2 * π * ω s * I))
    (s t : S) :
    θ s - η s - ω s - (phase (1 + (D s)⁻¹ * (C s * (U s)ᴴ)) - phase (1 + (D s)⁻¹ * C s)) / π =
      θ t - η t - ω t - (phase (1 + (D t)⁻¹ * (C t * (U t)ᴴ)) - phase (1 + (D t)⁻¹ * C t)) / π := by
  have h1 := continuous_phase_block h hC hD (M := fun s => (U s)ᴴ) (by fun_prop)
    fun s => Unitary.star_mem (hU' s)
  have h2 := continuous_phase_block h hC hD (M := fun _ => 1) (by fun_prop) fun s => one_mem _
  simp only [mul_one] at h2
  have h3 := sub_eq_sub_of_exp (f := fun s => 2 * π * θ s)
    (g := fun s => 2 * π * η s + 2 * π * ω s + 2 * (phase (1 + (D s)⁻¹ * (C s * (U s)ᴴ)) -
      phase (1 + (D s)⁻¹ * C s))) (by fun_prop) (by fun_prop) 1 (fun s => by
        rw [mul_one]
        refine Subtype.ext ?_
        rw [Circle.coe_exp, Circle.coe_exp]
        have h4 := (h s).det_eq (hU' s) (hV s) (hW s)
        rw [hθV, hηW, hωU, ← exp_add, ← exp_add] at h4
        push_cast at h4 ⊢
        rw [h4]
        ring_nf) s t
  have hπ := Real.pi_ne_zero
  field_simp
  linarith

end ComparisonTheorems.Walker

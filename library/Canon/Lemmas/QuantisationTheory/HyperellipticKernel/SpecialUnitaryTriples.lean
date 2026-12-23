/-
Four elements of `SU(2)` whose product equals the product in the reversed order.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Half turns inverting four rotations

An element of `SU(2)` has an axis vector, the imaginary part of its quaternion, and the trace of
a product of three changes under reversal by a multiple of the triple product of the axis vectors.
So when `A B C D = D C B A` the four axis vectors have a common perpendicular, and the half turn
about it inverts all four elements.

## Main results

* `QuantisationTheory.HyperellipticKernel.exists_forall_conj_eq_inv`
-/

open Matrix ComplexConjugate

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- The imaginary part of the quaternion of an element of `SU(2)`. -/
def axisVector (X : specialUnitaryGroup (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(X.1 0 0).im, (X.1 0 1).re, (X.1 0 1).im]

/-- An element of `SU(2)` is determined by its first row. -/
theorem second_row (X : specialUnitaryGroup (Fin 2) ℂ) :
    X.1 1 0 = -conj (X.1 0 1) ∧ X.1 1 1 = conj (X.1 0 0) := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 X.2
  have h1 : star X.1 = X.1.adjugate := by
    have h2 : X.1 * X.1.adjugate = 1 := by rw [mul_adjugate, hd, one_smul]
    calc star X.1 = star X.1 * (X.1 * X.1.adjugate) := by rw [h2, mul_one]
      _ = X.1.adjugate := by rw [← mul_assoc, mem_unitaryGroup_iff'.1 hu, one_mul]
  have h10 := congrFun (congrFun h1 1) 0
  have h00 := congrFun (congrFun h1 0) 0
  simp [adjugate_fin_two, star_apply] at h10 h00
  exact ⟨by linear_combination h10, h00.symm⟩

/-- The inverse has the opposite axis vector. -/
theorem axisVector_inv (X : specialUnitaryGroup (Fin 2) ℂ) :
    axisVector X⁻¹ = -axisVector X := by
  have h : (X⁻¹).1 = star X.1 := rfl
  ext i
  fin_cases i <;> simp [axisVector, h, star_apply, (second_row X).1]

/-- Reversing a product of three changes the trace by the triple product of the axis vectors. -/
theorem trace_sub_trace_reversed (A B C : specialUnitaryGroup (Fin 2) ℂ) :
    ((A * B * C).1.trace - (C * B * A).1.trace).re =
      -4 * (axisVector A ⬝ᵥ crossProduct (axisVector B) (axisVector C)) := by
  simp only [Submonoid.coe_mul, trace_fin_two, mul_apply, Fin.sum_univ_two, (second_row A).1,
    (second_row A).2, (second_row B).1, (second_row B).2, (second_row C).1, (second_row C).2,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  simp [axisVector, cross_apply]
  ring

/-- A pair of conjugate reversed triples has axis vectors in one plane. -/
theorem tripleProduct_eq_zero (A B C D : specialUnitaryGroup (Fin 2) ℂ)
    (h : A * B * C * D = D * (C * B * A)) :
    axisVector A ⬝ᵥ crossProduct (axisVector B) (axisVector C) = 0 := by
  have e : A * B * C = D * (C * B * A) * D⁻¹ := by rw [← h, mul_inv_cancel_right]
  have ht : (A * B * C).1.trace = (C * B * A).1.trace := by
    rw [e, Submonoid.coe_mul, Submonoid.coe_mul, trace_mul_cycle, ← Submonoid.coe_mul,
      inv_mul_cancel, Submonoid.coe_one, one_mul]
  have := trace_sub_trace_reversed A B C
  rw [ht, sub_self, Complex.zero_re] at this
  linarith

/-- A non-zero perpendicular to four vectors whose triple products vanish. -/
theorem exists_perpendicular (a b c d : Fin 3 → ℝ)
    (habc : a ⬝ᵥ crossProduct b c = 0) (hbcd : b ⬝ᵥ crossProduct c d = 0)
    (hcda : c ⬝ᵥ crossProduct d a = 0) (hdab : d ⬝ᵥ crossProduct a b = 0) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ v ∈ ({a, b, c, d} : Set (Fin 3 → ℝ)), n ⬝ᵥ v = 0 := by
  simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons] at habc hbcd hcda hdab
  by_cases h : ∃ u ∈ ({a, b, c, d} : Set (Fin 3 → ℝ)), ∃ v ∈ ({a, b, c, d} : Set (Fin 3 → ℝ)),
      crossProduct u v ≠ 0
  · obtain ⟨u, hu, v, hv, huv⟩ := h
    refine ⟨_, huv, fun w hw => ?_⟩
    simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl <;> linarith
  push Not at h
  by_cases h0 : ∃ u ∈ ({a, b, c, d} : Set (Fin 3 → ℝ)), u ≠ 0
  · obtain ⟨u, hu, hu0⟩ := h0
    obtain ⟨n, hn, hnu⟩ : ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ n ⬝ᵥ u = 0 := by
      by_cases h1 : u 0 = 0 ∧ u 1 = 0
      · exact ⟨![1, 0, 0], fun e => one_ne_zero (congrFun e 0), by
          rw [vec3_dotProduct]; simp [h1.1]⟩
      · refine ⟨![-u 1, u 0, 0], fun e => h1 ⟨?_, ?_⟩, ?_⟩
        · simpa using congrFun e 1
        · simpa using congrFun e 0
        · rw [vec3_dotProduct]; simp; ring
    refine ⟨n, hn, fun v hv => ?_⟩
    have e := h u hu v hv
    have hz : (u ⬝ᵥ u) * (n ⬝ᵥ v) = (u ⬝ᵥ v) * (n ⬝ᵥ u) := by
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simp only [cross_apply, Pi.zero_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons] at e0 e1 e2
      simp only [vec3_dotProduct]
      linear_combination (u 1 * n 2 - u 2 * n 1) * e0 + (u 2 * n 0 - u 0 * n 2) * e1 +
        (u 0 * n 1 - u 1 * n 0) * e2
    rw [hnu, mul_zero] at hz
    exact (mul_eq_zero.1 hz).resolve_left fun e' => hu0 (dotProduct_self_eq_zero.1 e')
  · push Not at h0
    exact ⟨![1, 0, 0], fun e => one_ne_zero (congrFun e 0), fun v hv => by simp [h0 v hv]⟩

/-- **A common perpendicular of four axis vectors.**  Let the elements of a group have vectors
that change sign under inversion, with no triple product for `A`, `B`, `C` when `C B A` is a
conjugate of `A B C`.  If `A B C D = D C B A`, some vector is perpendicular to those of all
four. -/
theorem exists_perpendicular_of_palindrome {G : Type*} [Group G] (v : G → Fin 3 → ℝ)
    (hinv : ∀ X, v X⁻¹ = -v X)
    (htriple : ∀ A B C D, A * B * C * D = D * (C * B * A) →
      v A ⬝ᵥ crossProduct (v B) (v C) = 0)
    {A B C D : G} (h : A * B * C * D = D * C * B * A) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ X ∈ ({A, B, C, D} : Set G), n ⬝ᵥ v X = 0 := by
  have h1 : B * C * D * A⁻¹ = A⁻¹ * (D * C * B) := by
    apply mul_left_cancel (a := A)
    apply mul_right_cancel (b := A)
    simpa [mul_assoc] using h
  have h2 : C * D * A⁻¹ * B⁻¹ = B⁻¹ * (A⁻¹ * D * C) := by
    apply mul_left_cancel (a := B)
    apply mul_right_cancel (b := B)
    simpa [mul_assoc] using h1
  have h3 : D * A⁻¹ * B⁻¹ * C⁻¹ = C⁻¹ * (B⁻¹ * A⁻¹ * D) := by
    apply mul_left_cancel (a := C)
    apply mul_right_cancel (b := C)
    simpa [mul_assoc] using h2
  obtain ⟨n, hn, hperp⟩ := exists_perpendicular (v A) (v B) (v C) (v D)
    (htriple A B C D (by simpa [mul_assoc] using h)) (htriple B C D A⁻¹ h1)
    (by
      have := htriple C D A⁻¹ B⁻¹ h2
      rwa [hinv, map_neg, dotProduct_neg, neg_eq_zero] at this)
    (by simpa [hinv] using htriple D A⁻¹ B⁻¹ C⁻¹ h3)
  refine ⟨n, hn, fun X hX => hperp _ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX ⊢
  rcases hX with rfl | rfl | rfl | rfl <;> simp

/-- **A half turn inverting four elements.**  If `A B C D = D C B A` in `SU(2)`, one conjugation
inverts all four. -/
theorem exists_forall_conj_eq_inv (A B C D : specialUnitaryGroup (Fin 2) ℂ)
    (h : A * B * C * D = D * C * B * A) :
    ∃ J : specialUnitaryGroup (Fin 2) ℂ,
      ∀ X ∈ ({A, B, C, D} : Set (specialUnitaryGroup (Fin 2) ℂ)), J * X * J⁻¹ = X⁻¹ := by
  obtain ⟨n, hn, hperp⟩ := exists_perpendicular_of_palindrome axisVector axisVector_inv
    tripleProduct_eq_zero h
  set r : ℝ := √(n ⬝ᵥ n) with hr
  have hpos : 0 < n ⬝ᵥ n := by
    refine lt_of_le_of_ne ?_ (Ne.symm fun e => hn (dotProduct_self_eq_zero.1 e))
    simp only [vec3_dotProduct]
    nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  have hr2 : r ^ 2 = n ⬝ᵥ n := Real.sq_sqrt hpos.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  let p : ℂ := ⟨0, n 0 / r⟩
  let q : ℂ := ⟨n 1 / r, n 2 / r⟩
  have hnorm : p * conj p + q * conj q = 1 := by
    apply Complex.ext
    · simp only [p, q, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.one_re]
      field_simp
      rw [vec3_dotProduct] at hr2
      linear_combination -hr2
    · simp [p, q]; ring
  have hJ : !![p, q; -conj q, conj p] ∈ specialUnitaryGroup (Fin 2) ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_apply, star_apply, Fin.sum_univ_two]
      · linear_combination hnorm
      · ring
      · ring
      · linear_combination hnorm
    · rw [det_fin_two]
      simp
      linear_combination hnorm
  refine ⟨⟨_, hJ⟩, fun X hX => ?_⟩
  have hdot : n 0 * (X.1 0 0).im + n 1 * (X.1 0 1).re + n 2 * (X.1 0 1).im = 0 := by
    have := hperp X hX
    rw [vec3_dotProduct] at this
    simpa [axisVector] using this
  refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)
  change !![p, q; -conj q, conj p] * X.1 = star X.1 * !![p, q; -conj q, conj p]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, star_apply, Fin.sum_univ_two, (second_row X).1, (second_row X).2,
      Complex.ext_iff, p, q] <;>
    constructor <;> field_simp <;>
    first | ring1 | linarith

end QuantisationTheory.HyperellipticKernel

end

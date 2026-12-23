import Canon.Subfactor.ConditionalExpectation
import Canon.Lemmas.VonNeumann.TracePositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Lemmas on conditional expectations between von Neumann algebras

Projections of `Subfactor.IsExpectation`, additivity over finite sums, one-sided module
laws, compatibility with the adjoint, and the composite along a chain `N ≤ M ≤ P`; faithful
tracial states, which every trace is, and the uniqueness of the conditional expectation that
preserves one.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M P : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- A von Neumann algebra is closed under multiplication by complex scalars. -/
theorem smul_mem_vonNeumann (M : VonNeumannAlgebra H) (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    c • x ∈ M := by
  have : x ∈ M.toStarSubalgebra := hx
  exact M.toStarSubalgebra.smul_mem this c

namespace IsExpectation

variable (hE : IsExpectation N M E)
include hE

/-- The target of a conditional expectation is contained in its source. -/
theorem le : N ≤ M := hE.1

/-- A conditional expectation of `M` onto `N` maps `M` into `N`. -/
theorem map_mem {x : H →L[ℂ] H} (hx : x ∈ M) : E x ∈ N := hE.2.1 x hx

/-- The values of a conditional expectation on `M` lie in `M`. -/
theorem map_mem' {x : H →L[ℂ] H} (hx : x ∈ M) : E x ∈ M := hE.1 (hE.2.1 x hx)

/-- A conditional expectation is additive on `M`. -/
theorem map_add {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : E (x + y) = E x + E y :=
  hE.2.2.1 x hx y hy

/-- A conditional expectation is complex homogeneous on `M`. -/
theorem map_smul (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : E (c • x) = c • E x :=
  hE.2.2.2.1 c x hx

/-- A conditional expectation maps positive elements of `M` to positive operators. -/
theorem map_nonneg {x : H →L[ℂ] H} (hx : x ∈ M) (h : 0 ≤ x) : 0 ≤ E x :=
  hE.2.2.2.2.1 x hx h

/-- The bimodule law `E (a x b) = a E(x) b` for `a`, `b` in `N` and `x` in `M`. -/
theorem map_mul_mul {a x b : H →L[ℂ] H} (ha : a ∈ N) (hx : x ∈ M) (hb : b ∈ N) :
    E (a * x * b) = a * E x * b :=
  hE.2.2.2.2.2.1 a ha x hx b hb

/-- A conditional expectation onto `N` fixes the elements of `N`. -/
theorem map_of_mem {a : H →L[ℂ] H} (ha : a ∈ N) : E a = a := hE.2.2.2.2.2.2 a ha

/-- A conditional expectation maps `0` to `0`. -/
theorem map_zero : E 0 = 0 := hE.map_of_mem (zero_mem N)

/-- A conditional expectation is unital. -/
theorem map_one : E 1 = 1 := hE.map_of_mem (one_mem N)

/-- A conditional expectation is idempotent on `M`. -/
theorem map_map {x : H →L[ℂ] H} (hx : x ∈ M) : E (E x) = E x :=
  hE.map_of_mem (hE.map_mem hx)

/-- A conditional expectation commutes with negation on `M`. -/
theorem map_neg {x : H →L[ℂ] H} (hx : x ∈ M) : E (-x) = -E x := by
  have := hE.map_smul (-1) hx
  simpa using this

/-- A conditional expectation commutes with subtraction on `M`. -/
theorem map_sub {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : E (x - y) = E x - E y := by
  rw [sub_eq_add_neg, hE.map_add hx (neg_mem hy), hE.map_neg hy, sub_eq_add_neg]

/-- A conditional expectation commutes with finite sums of elements of `M`. -/
theorem map_sum {ι : Type*} (s : Finset ι) {f : ι → H →L[ℂ] H} (hf : ∀ i ∈ s, f i ∈ M) :
    E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hE.map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hE.map_add (hf a (Finset.mem_insert_self a s))
        (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Left module law `E (a x) = a E(x)` for `a` in `N` and `x` in `M`. -/
theorem map_mul_left {a x : H →L[ℂ] H} (ha : a ∈ N) (hx : x ∈ M) : E (a * x) = a * E x := by
  have := hE.map_mul_mul ha hx (one_mem N)
  simpa using this

/-- Right module law `E (x b) = E(x) b` for `x` in `M` and `b` in `N`. -/
theorem map_mul_right {x b : H →L[ℂ] H} (hx : x ∈ M) (hb : b ∈ N) : E (x * b) = E x * b := by
  have := hE.map_mul_mul (one_mem N) hx hb
  simpa using this

/-- A conditional expectation maps self-adjoint elements to self-adjoint elements. -/
theorem isSelfAdjoint_map {a : H →L[ℂ] H} (ha : a ∈ M) (hsa : IsSelfAdjoint a) :
    IsSelfAdjoint (E a) := by
  have hr : algebraMap ℝ (H →L[ℂ] H) ‖a‖ = ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul ‖a‖ 1).symm
  have hrM : ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) ∈ M := smul_mem_vonNeumann M _ (one_mem M)
  have h1 : 0 ≤ ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) + a := by
    have := hsa.neg_algebraMap_norm_le_self
    rw [hr] at this
    exact neg_le_iff_add_nonneg'.mp this
  have h2 : 0 ≤ ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← hr]
    exact algebraMap_nonneg _ (norm_nonneg a)
  have e1 := IsSelfAdjoint.of_nonneg (hE.map_nonneg (add_mem hrM ha) h1)
  have e2 := IsSelfAdjoint.of_nonneg (hE.map_nonneg hrM h2)
  have : E a =
      E (((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) + a) - E (((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [← hE.map_sub (add_mem hrM ha) hrM, add_sub_cancel_left]
  rw [this]
  exact e1.sub e2

/-- A conditional expectation commutes with the adjoint. -/
theorem map_star {x : H →L[ℂ] H} (hx : x ∈ M) : E (star x) = star (E x) := by
  set a : H →L[ℂ] H := (1 / 2 : ℂ) • (x + star x) with ha
  set b : H →L[ℂ] H := (-Complex.I / 2 : ℂ) • (x - star x) with hb
  have haM : a ∈ M := smul_mem_vonNeumann M _ (add_mem hx (star_mem hx))
  have hbM : b ∈ M := smul_mem_vonNeumann M _ (sub_mem hx (star_mem hx))
  have hsa : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, ha, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hsb : IsSelfAdjoint b := by
    rw [IsSelfAdjoint, hb, star_smul, star_sub, star_star, ← neg_sub x (star x), smul_neg,
      ← neg_smul]
    congr 1
    simp [neg_div]
  have hx1 : x = a + Complex.I • b := by
    rw [ha, hb, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, ← smul_add]
    rw [show x + star x + (x - star x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul]
    norm_num
  have hx2 : star x = a - Complex.I • b := by
    rw [ha, hb, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, ← smul_sub]
    rw [show x + star x - (x - star x) = (2 : ℂ) • star x by rw [two_smul]; abel, smul_smul]
    norm_num
  have hIb : Complex.I • b ∈ M := smul_mem_vonNeumann M _ hbM
  have e1 : E x = E a + Complex.I • E b := by
    conv_lhs => rw [hx1]
    rw [hE.map_add haM hIb, hE.map_smul _ hbM]
  have e2 : E (star x) = E a - Complex.I • E b := by
    rw [hx2, hE.map_sub haM hIb, hE.map_smul _ hbM]
  rw [e2, e1, star_add, star_smul, (hE.isSelfAdjoint_map haM hsa).star_eq,
    (hE.isSelfAdjoint_map hbM hsb).star_eq]
  simp [sub_eq_add_neg]

end IsExpectation

/-- The composite of conditional expectations along `N ≤ M ≤ P` is a conditional expectation of
`P` onto `N`. -/
theorem IsExpectation.comp (hE : IsExpectation N M E)
    (hF : IsExpectation M P F) : IsExpectation N P (E ∘ F) := by
  refine ⟨hE.le.trans hF.le, fun x hx => hE.map_mem (hF.map_mem hx), fun x hx y hy => ?_,
    fun c x hx => ?_, fun x hx h => hE.map_nonneg (hF.map_mem hx) (hF.map_nonneg hx h),
    fun a ha x hx b hb => ?_, fun a ha => ?_⟩
  · rw [Function.comp_apply, hF.map_add hx hy, hE.map_add (hF.map_mem hx) (hF.map_mem hy)]
    rfl
  · rw [Function.comp_apply, hF.map_smul c hx, hE.map_smul c (hF.map_mem hx)]
    rfl
  · rw [Function.comp_apply, hF.map_mul_mul (hE.le ha) hx (hE.le hb),
      hE.map_mul_mul ha (hF.map_mem hx) hb]
    rfl
  · rw [Function.comp_apply, hF.map_of_mem (hE.le ha), hE.map_of_mem ha]

/-- A trace of a von Neumann algebra is a faithful tracial state of it. -/
theorem _root_.VonNeumannAlgebra.IsTrace.isFaithfulTracialState {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) : IsFaithfulTracialState M τ :=
  ⟨fun _ hx _ hy => hτ.map_add hx hy, fun c _ hx => hτ.map_smul c hx, hτ.map_one,
    fun _ hx _ hy => hτ.mul_comm hx hy, fun _ hx h0 => hτ.exists_pos_eq_star_mul_self hx h0⟩

namespace IsFaithfulTracialState

variable {τ : (H →L[ℂ] H) → ℂ} (hτ : IsFaithfulTracialState M τ)
include hτ

/-- A faithful tracial state is additive on `M`. -/
theorem map_add {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : τ (x + y) = τ x + τ y :=
  hτ.1 x hx y hy

/-- A faithful tracial state is complex homogeneous on `M`. -/
theorem map_smul (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : τ (c • x) = c * τ x :=
  hτ.2.1 c x hx

/-- A faithful tracial state is normalised. -/
theorem map_one : τ 1 = 1 := hτ.2.2.1

/-- The trace property. -/
theorem mul_comm {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : τ (x * y) = τ (y * x) :=
  hτ.2.2.2.1 x hx y hy

/-- A faithful tracial state is strictly positive on `star x * x` for nonzero `x` in `M`. -/
theorem star_mul_self_pos {x : H →L[ℂ] H} (hx : x ∈ M) (hx0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ τ (star x * x) = r :=
  hτ.2.2.2.2 x hx hx0

/-- A faithful tracial state vanishes at `0`. -/
theorem map_zero : τ 0 = 0 := by
  have h := hτ.map_smul 0 (zero_mem M)
  rwa [zero_smul, zero_mul] at h

/-- A faithful tracial state is compatible with negation on `M`. -/
theorem map_neg {x : H →L[ℂ] H} (hx : x ∈ M) : τ (-x) = -τ x := by
  have h := hτ.map_smul (-1) hx
  rwa [neg_one_smul, neg_one_mul] at h

/-- A faithful tracial state is compatible with subtraction on `M`. -/
theorem map_sub {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : τ (x - y) = τ x - τ y := by
  rw [sub_eq_add_neg, hτ.map_add hx (neg_mem hy), hτ.map_neg hy, sub_eq_add_neg]

/-- Faithfulness: an element `x` of `M` with `τ (star x * x) = 0` vanishes. -/
theorem eq_zero_of_star_mul_self {x : H →L[ℂ] H} (hx : x ∈ M) (h : τ (star x * x) = 0) :
    x = 0 := by
  by_contra hx0
  obtain ⟨r, hr0, hr⟩ := hτ.star_mul_self_pos hx hx0
  rw [h] at hr
  exact hr0.ne (by exact_mod_cast hr)

/-- Positivity: the value at `star x * x` is a nonnegative real number for `x` in `M`. -/
theorem star_mul_self_nonneg {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ r : ℝ, 0 ≤ r ∧ τ (star x * x) = r := by
  by_cases h0 : x = 0
  · exact ⟨0, le_rfl, by rw [h0, mul_zero, hτ.map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, hxr⟩ := hτ.star_mul_self_pos hx h0
    exact ⟨r, hr.le, hxr⟩

/-- A faithful tracial state of `M` restricts to one of every von Neumann subalgebra. -/
theorem of_le (hNM : N ≤ M) : IsFaithfulTracialState N τ :=
  ⟨fun _ hx _ hy => hτ.map_add (hNM hx) (hNM hy), fun c _ hx => hτ.map_smul c (hNM hx),
    hτ.map_one, fun _ hx _ hy => hτ.mul_comm (hNM hx) (hNM hy),
    fun _ hx hx0 => hτ.star_mul_self_pos (hNM hx) hx0⟩

end IsFaithfulTracialState

/-- The functional of a trace-preserving conditional expectation is a faithful tracial state of
the larger algebra. -/
theorem IsConditionalExpectation.isFaithfulTracialState {τ : (H →L[ℂ] H) → ℂ}
    (h : IsConditionalExpectation N M τ E) : IsFaithfulTracialState M τ := h.1

/-- A trace-preserving conditional expectation is a conditional expectation. -/
theorem IsConditionalExpectation.isExpectation {τ : (H →L[ℂ] H) → ℂ}
    (h : IsConditionalExpectation N M τ E) : IsExpectation N M E := h.2.1

/-- A trace-preserving conditional expectation preserves the trace. -/
theorem IsConditionalExpectation.map_eq {τ : (H →L[ℂ] H) → ℂ}
    (h : IsConditionalExpectation N M τ E) {x : H →L[ℂ] H} (hx : x ∈ M) : τ (E x) = τ x :=
  h.2.2 x hx

/-- A conditional expectation that preserves a trace of the larger algebra is its
trace-preserving conditional expectation. -/
theorem IsExpectation.isConditionalExpectation {τ : (H →L[ℂ] H) → ℂ} (h : IsExpectation N M E)
    (hτ : M.IsTrace τ) (hpres : ∀ x ∈ M, τ (E x) = τ x) : IsConditionalExpectation N M τ E :=
  ⟨hτ.isFaithfulTracialState, h, hpres⟩

/-- **Uniqueness of the trace-preserving conditional expectation.** Two conditional expectations
of `M` onto `N` that preserve the same faithful tracial state agree on `M`. -/
theorem IsConditionalExpectation.eq_of_mem {τ : (H →L[ℂ] H) → ℂ}
    (hE : IsConditionalExpectation N M τ E) (hF : IsConditionalExpectation N M τ F)
    {x : H →L[ℂ] H} (hx : x ∈ M) : E x = F x := by
  have hτ := hE.isFaithfulTracialState
  have hEe := hE.isExpectation
  have hFe := hF.isExpectation
  have hd : E x - F x ∈ N := sub_mem (hEe.map_mem hx) (hFe.map_mem hx)
  have hz : star (E x - F x) ∈ N := star_mem hd
  have key : ∀ G : (H →L[ℂ] H) → (H →L[ℂ] H), IsConditionalExpectation N M τ G →
      τ (star (E x - F x) * G x) = τ (star (E x - F x) * x) := fun G hG => by
    rw [← hG.isExpectation.map_mul_left hz hx, hG.map_eq (mul_mem (hEe.le hz) hx)]
  have h0 : τ (star (E x - F x) * (E x - F x)) = 0 := by
    rw [mul_sub, hτ.map_sub (mul_mem (hEe.le hz) (hEe.map_mem' hx))
      (mul_mem (hEe.le hz) (hFe.map_mem' hx)), key E hE, key F hF, sub_self]
  exact sub_eq_zero.1 (hτ.eq_zero_of_star_mul_self (hEe.le hd) h0)

end Subfactor

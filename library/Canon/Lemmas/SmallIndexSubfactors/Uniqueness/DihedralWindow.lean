import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The relations of two neighbouring windows of the dihedral lattice

At modulus `d = √5` a window of the lattice of `R^(D₅) ⊆ R^(ℤ/2)` is spanned by `1`, a Jones
projection `a` and a self-adjoint `x` with `x² = 1 - a`. Between two neighbouring windows
`(a, x)` and `(b, y)` hold the relations of `IsDihedralWindow`; they imply the exchange relation:
a product `p * q * r` with `p`, `r` in the second window and `q` in the first is a combination of
products with the windows exchanged.

## Main definitions

* `SmallIndexSubfactors.IsDihedralWindow`: the relations.
* `SmallIndexSubfactors.dihedralSpan`: the span of `1`, `a` and `x`.

## Main results

* `SmallIndexSubfactors.IsDihedralWindow.y_mul_x_mul_y`: the mirror relation.
* `SmallIndexSubfactors.IsDihedralWindow.mul_mul_mem`: the exchange relation.
* `SmallIndexSubfactors.mem_dihedralSpan_of_mem_adjoin`: the span is the generated algebra.
-/

open Submodule

namespace SmallIndexSubfactors

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The span of `1`, `a` and `x`. -/
def dihedralSpan (a x : A) : Submodule ℂ A :=
  span ℂ {1, a, x}

/-- The unit is in the span. -/
theorem one_mem_dihedralSpan (a x : A) : (1 : A) ∈ dihedralSpan a x :=
  subset_span (by simp)

/-- The projection is in the span. -/
theorem left_mem_dihedralSpan (a x : A) : a ∈ dihedralSpan a x :=
  subset_span (by simp)

/-- The new element is in the span. -/
theorem right_mem_dihedralSpan (a x : A) : x ∈ dihedralSpan a x :=
  subset_span (by simp)

/-- The relations of two neighbouring windows `(a, x)` and `(b, y)` of the dihedral lattice of
modulus `d`, `d² = 5`. -/
structure IsDihedralWindow (d : ℂ) (a b x y : A) : Prop where
  /-- The modulus squared is five. -/
  modulus_sq : d ^ 2 = 5
  /-- The first Jones projection is idempotent. -/
  a_mul_a : a * a = a
  /-- The second Jones projection is idempotent. -/
  b_mul_b : b * b = b
  /-- The Temperley-Lieb relation. -/
  a_b_a : a * b * a = (5 : ℂ)⁻¹ • a
  /-- The Temperley-Lieb relation. -/
  b_a_b : b * a * b = (5 : ℂ)⁻¹ • b
  /-- The square of the new element of the first window. -/
  x_mul_x : x * x = 1 - a
  /-- The cap on the first window. -/
  a_mul_x : a * x = 0
  /-- The cap on the first window. -/
  x_mul_a : x * a = 0
  /-- The square of the new element of the second window. -/
  y_mul_y : y * y = 1 - b
  /-- The cap on the second window. -/
  b_mul_y : b * y = 0
  /-- The cap on the second window. -/
  y_mul_b : y * b = 0
  /-- One click of rotation. -/
  y_mul_a : y * a = d • (x * b * a)
  /-- One click of rotation. -/
  a_mul_y : a * y = d • (a * b * x)
  /-- One click of rotation back. -/
  x_mul_b : x * b = d • (y * a * b)
  /-- One click of rotation back. -/
  b_mul_x : b * x = d • (b * a * y)
  /-- The relation in the corners of the two new projections of the first window. -/
  x_y_x : x * y * x = -y + (2 * d) • (a * b * x + x * b * a) - d • (b * x + x * b) +
    (2 * d / 5) • x

namespace IsDihedralWindow

variable {d : ℂ} {a b x y : A} (h : IsDihedralWindow d a b x y)
include h

/-- The modulus is not zero. -/
theorem modulus_ne_zero : d ≠ 0 := fun h0 => by
  have := h.modulus_sq
  rw [h0] at this
  norm_num at this

/-- `b * a * y` is a multiple of `b * x`. -/
theorem b_a_y : b * a * y = d⁻¹ • (b * x) := by
  rw [h.b_mul_x, smul_smul, inv_mul_cancel₀ h.modulus_ne_zero, one_smul]

/-- `y * a * b` is a multiple of `x * b`. -/
theorem y_a_b : y * a * b = d⁻¹ • (x * b) := by
  rw [h.x_mul_b, smul_smul, inv_mul_cancel₀ h.modulus_ne_zero, one_smul]

/-- `y * a * y` lies in the ideal of the second Jones projection. -/
theorem y_a_y : y * a * y = x * b * x := by
  rw [h.y_mul_a, smul_mul_assoc, mul_assoc x b a, mul_assoc x, h.b_a_y, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ h.modulus_ne_zero, one_smul, mul_assoc]

/-- The second Jones projection kills `x` from both sides at once. -/
theorem b_x_b : b * x * b = 0 := by
  rw [h.b_mul_x, smul_mul_assoc, mul_assoc, h.y_mul_b, mul_zero, smul_zero]

/-- `b * x * y` lies in the Temperley-Lieb algebra. -/
theorem b_x_y : b * x * y = d • (b * a - (5 : ℂ)⁻¹ • b) := by
  rw [h.b_mul_x, smul_mul_assoc, mul_assoc, h.y_mul_y, mul_sub, mul_one, h.b_a_b]

/-- `y * x * b` lies in the Temperley-Lieb algebra. -/
theorem y_x_b : y * x * b = d • (a * b - (5 : ℂ)⁻¹ • b) := by
  rw [mul_assoc, h.x_mul_b, mul_smul_comm, ← mul_assoc, ← mul_assoc, h.y_mul_y, sub_mul, one_mul,
    sub_mul, h.b_a_b]

/-- **The mirror relation.** -/
theorem y_mul_x_mul_y : y * x * y = -x + (2 : ℂ) • (b * x + x * b) -
    (5 : ℂ) • (a * b * x + x * b * a) + (2 * d / 5) • y := by
  have hsq : d * d = 5 := by rw [← sq, h.modulus_sq]
  have h1 : a * (y * x * y) = -(a * b * x) := by
    rw [← mul_assoc, ← mul_assoc, h.a_mul_y, smul_mul_assoc, smul_mul_assoc, mul_assoc (a * b) x x,
      h.x_mul_x, mul_sub, mul_one, h.a_b_a, sub_mul, mul_assoc a b y, h.b_mul_y, mul_zero,
      smul_mul_assoc, h.a_mul_y, zero_sub, smul_neg, smul_smul, smul_smul, ← neg_smul,
      show -(d * (5 : ℂ)⁻¹ * d) = -1 by linear_combination (-(5 : ℂ)⁻¹) * hsq, neg_one_smul]
  have h2 : (1 - a) * (y * x * y) = x * ((x * y * x) * y) := by
    rw [← h.x_mul_x]
    simp only [mul_assoc]
  have h3 : (x * y * x) * y = -(1 - b) + (2 : ℂ) • (a - a * b) + (2 : ℂ) • (x * b * x) -
      (5 : ℂ) • (b * a - (5 : ℂ)⁻¹ • b) + (2 * d / 5) • (x * y) := by
    have e1 : a * b * x * y = d • ((5 : ℂ)⁻¹ • a - (5 : ℂ)⁻¹ • (a * b)) := by
      rw [mul_assoc a b x, mul_assoc a, h.b_x_y, mul_smul_comm, mul_sub, ← mul_assoc, h.a_b_a,
        mul_smul_comm]
    have e2 : x * b * a * y = d⁻¹ • (x * b * x) := by
      rw [mul_assoc x b a, mul_assoc x, h.b_a_y, mul_smul_comm, ← mul_assoc]
    rw [h.x_y_x]
    simp only [add_mul, sub_mul, neg_mul, smul_mul_assoc, h.y_mul_y, e1, e2, h.b_x_y,
      mul_assoc x b y, h.b_mul_y, mul_zero]
    have hd := h.modulus_ne_zero
    match_scalars <;> field_simp <;>
      first
      | linear_combination hsq
      | linear_combination -hsq
  have h4 : y * x * y = (1 - a) * (y * x * y) + a * (y * x * y) := by
    rw [sub_mul, one_mul, sub_add_cancel]
  rw [h4, h2, h1, h3]
  have e3 : x * (x * b * x) = b * x - a * b * x := by
    rw [← mul_assoc, ← mul_assoc, h.x_mul_x, sub_mul, sub_mul, one_mul]
  have e4 : x * (x * y) = y - d • (a * b * x) := by
    rw [← mul_assoc, h.x_mul_x, sub_mul, one_mul, h.a_mul_y]
  have e5 : x * (a * b) = 0 := by rw [← mul_assoc, h.x_mul_a, zero_mul]
  simp only [mul_add, mul_sub, mul_neg, mul_smul_comm, mul_one, h.x_mul_a, e3, e4, e5,
    mul_assoc x b a]
  match_scalars <;>
    first
    | linear_combination (-(2 : ℂ) / 5) * hsq
    | ring

/-- **The exchange relation.** -/
theorem mul_mul_mem {p q r : A} (hp : p ∈ dihedralSpan b y) (hq : q ∈ dihedralSpan a x)
    (hr : r ∈ dihedralSpan b y) :
    p * q * r ∈ span ℂ
      {z | ∃ c₁ ∈ dihedralSpan a x, ∃ b₁ ∈ dihedralSpan b y, ∃ c₂ ∈ dihedralSpan a x,
        z = c₁ * b₁ * c₂} := by
  set S := span ℂ {z | ∃ c₁ ∈ dihedralSpan a x, ∃ b₁ ∈ dihedralSpan b y,
    ∃ c₂ ∈ dihedralSpan a x, z = c₁ * b₁ * c₂}
  have gen : ∀ c₁ ∈ dihedralSpan a x, ∀ b₁ ∈ dihedralSpan b y, ∀ c₂ ∈ dihedralSpan a x,
      c₁ * b₁ * c₂ ∈ S := fun c₁ h₁ b₁ h₂ c₂ h₃ => subset_span ⟨c₁, h₁, b₁, h₂, c₂, h₃, rfl⟩
  have i1 := one_mem_dihedralSpan a x
  have ia := left_mem_dihedralSpan a x
  have ix := right_mem_dihedralSpan a x
  have j1 := one_mem_dihedralSpan b y
  have jb := left_mem_dihedralSpan b y
  have jy := right_mem_dihedralSpan b y
  have left : ∀ c ∈ dihedralSpan a x, ∀ e ∈ dihedralSpan b y, c * e ∈ S := fun c hc e he => by
    simpa only [mul_one] using gen c hc e he 1 i1
  have right : ∀ c ∈ dihedralSpan a x, ∀ e ∈ dihedralSpan b y, e * c ∈ S := fun c hc e he => by
    simpa only [one_mul] using gen 1 i1 e he c hc
  have single : ∀ e ∈ dihedralSpan b y, e ∈ S := fun e he => by
    simpa only [one_mul] using left 1 i1 e he
  have bxb : b * x * b ∈ S := by rw [h.b_x_b]; exact zero_mem _
  have bxy : b * x * y ∈ S := by
    rw [h.b_x_y]; exact S.smul_mem _ (sub_mem (right a ia b jb) (S.smul_mem _ (single b jb)))
  have yxb : y * x * b ∈ S := by
    rw [h.y_x_b]; exact S.smul_mem _ (sub_mem (left a ia b jb) (S.smul_mem _ (single b jb)))
  have yxy : y * x * y ∈ S := by
    rw [h.y_mul_x_mul_y]
    refine add_mem (sub_mem (add_mem (neg_mem ?_) (S.smul_mem _ (add_mem (right x ix b jb)
      (left x ix b jb)))) (S.smul_mem _ (add_mem (gen a ia b jb x ix) (gen x ix b jb a ia))))
      (S.smul_mem _ (single y jy))
    simpa only [mul_one] using left x ix 1 j1
  have bab : b * a * b ∈ S := by rw [h.b_a_b]; exact S.smul_mem _ (single b jb)
  have bay : b * a * y ∈ S := by rw [h.b_a_y]; exact S.smul_mem _ (right x ix b jb)
  have yab : y * a * b ∈ S := by rw [h.y_a_b]; exact S.smul_mem _ (left x ix b jb)
  have yay : y * a * y ∈ S := by rw [h.y_a_y]; exact gen x ix b jb x ix
  have sq : ∀ e e' : A, (e = b ∨ e = y) → (e' = b ∨ e' = y) → e * e' ∈ dihedralSpan b y := by
    rintro e e' (rfl | rfl) (rfl | rfl)
    · rw [h.b_mul_b]; exact jb
    · rw [h.b_mul_y]; exact zero_mem _
    · rw [h.y_mul_b]; exact zero_mem _
    · rw [h.y_mul_y]; exact sub_mem j1 jb
  induction hq using span_induction with
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [mul_add, add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [mul_smul_comm, smul_mul_assoc]; exact S.smul_mem c hu
  | mem q hq =>
  induction hp using span_induction with
  | zero => rw [zero_mul, zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul, add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc, smul_mul_assoc]; exact S.smul_mem c hu
  | mem p hp =>
  induction hr using span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul c u _ hu => rw [mul_smul_comm]; exact S.smul_mem c hu
  | mem r hr =>
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hr
  have hqm : q ∈ dihedralSpan a x := by rcases hq with rfl | rfl | rfl <;> assumption
  have hrm : r ∈ dihedralSpan b y := by rcases hr with rfl | rfl | rfl <;> assumption
  have hpm : p ∈ dihedralSpan b y := by rcases hp with rfl | rfl | rfl <;> assumption
  rcases hp with rfl | hp
  · rw [one_mul]; exact left q hqm r hrm
  rcases hr with rfl | hr
  · rw [mul_one]; exact right q hqm p hpm
  rcases hq with rfl | hq
  · rw [mul_one]; exact single _ (sq p r hp hr)
  rcases hq with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> assumption

end IsDihedralWindow

/-- The star-algebra generated by a projection `a` and a self-adjoint `x` with `x² = 1 - a` and
`a x = x a = 0` is the span of `1`, `a` and `x`. -/
theorem mem_dihedralSpan_of_mem_adjoin [StarRing A] [StarModule ℂ A] {a x : A}
    (ha : IsStarProjection a) (hx : star x = x) (hxx : x * x = 1 - a) (hax : a * x = 0)
    (hxa : x * a = 0) {z : A} (hz : z ∈ StarAlgebra.adjoin ℂ ({a, x} : Set A)) :
    z ∈ dihedralSpan a x := by
  have i1 := one_mem_dihedralSpan a x
  have ia := left_mem_dihedralSpan a x
  have ix := right_mem_dihedralSpan a x
  induction hz using StarAlgebra.adjoin_induction with
  | mem u hu => rcases hu with rfl | rfl <;> assumption
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c i1
  | add u v _ _ hu hv => exact add_mem hu hv
  | mul u v hum hvm hu hv =>
    clear hum hvm
    induction hu using span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
    | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
    | mem p hp =>
    induction hv using span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add r s _ _ hr hs => rw [mul_add]; exact add_mem hr hs
    | smul c r _ hr => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hr
    | mem r hr =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hr
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, ha.isIdempotentElem.eq, hxx, hax, hxa] <;>
      first | assumption | exact zero_mem _ | exact sub_mem i1 ia
  | star u hum hu =>
    clear hum
    induction hu using span_induction with
    | zero => rw [star_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [star_add]; exact add_mem hp hq
    | smul c p _ hp => rw [star_smul]; exact Submodule.smul_mem _ _ hp
    | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [star_one, ha.isSelfAdjoint.star_eq, hx] <;> assumption

end SmallIndexSubfactors

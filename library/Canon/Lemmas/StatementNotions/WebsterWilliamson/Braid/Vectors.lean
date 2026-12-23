import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Space
import Canon.Lemmas.StatementNotions.WebsterWilliamson.VectorTensor

/-!
# Vectors for the strands before the first letter

The coordinates of a braid word contain a vector for each strand after the last letter. The row of a
letter turns vectors for its two strands after the letter into vectors for these strands before the
letter. So there is a vector for each strand before the first letter, on which the numbers of the
strands before the first letter act.
-/

open scoped lp InnerProductSpace ComplexConjugate
open Soergel

noncomputable section

namespace WebsterWilliamson

section Turn

/-- Copies of Hilbert space in itself. -/
def copy (j : ℕ) (v : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) := tensor v (lp.single 2 j (1 : ℂ))

theorem norm_copy (j : ℕ) (v : ℓ²(ℕ, ℂ)) : ‖copy j v‖ = ‖v‖ := by simp [copy, norm_tensor]

theorem copy_smul (j : ℕ) (c : ℂ) (v : ℓ²(ℕ, ℂ)) : copy j (c • v) = c • copy j v := by
  have h := tensor_smul c 1 v (lp.single 2 j (1 : ℂ))
  rwa [one_smul, mul_one] at h

theorem continuous_copy (j : ℕ) : Continuous (copy j) :=
  continuous_tensor.comp (continuous_id.prodMk continuous_const)

/-- Different copies are orthogonal. -/
theorem inner_copy (u v : ℓ²(ℕ, ℂ)) : ⟪copy 0 u, copy 1 v⟫_ℂ = 0 := by
  refine (inner_tensor ..).trans (mul_eq_zero_of_right _ ?_)
  rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne zero_ne_one, inner_zero_right]

theorem norm_sq_copy_add (a b : ℂ) (u v : ℓ²(ℕ, ℂ)) :
    ‖a • copy 0 u + b • copy 1 v‖ ^ 2 = ‖a‖ ^ 2 * ‖u‖ ^ 2 + ‖b‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (𝕜 := ℂ) (by
    rw [inner_smul_left, inner_smul_right, inner_copy, mul_zero, mul_zero]), norm_smul, norm_smul,
    norm_copy, norm_copy]
  ring

theorem copy_add_ne_zero {a b : ℂ} (h : (a, b) ≠ 0) {u v : ℓ²(ℕ, ℂ)} (hu : u ≠ 0) (hv : v ≠ 0) :
    a • copy 0 u + b • copy 1 v ≠ 0 := fun h' ↦ by
  have h₁ := norm_sq_copy_add a b u v
  rw [h', norm_zero, zero_pow two_ne_zero, eq_comm,
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h₁
  simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero, hu, hv, or_false] at h₁
  exact h (Prod.ext h₁.1 h₁.2)

/-- The vector for the second strand of a letter. -/
def hiVector (r : ℂ × ℂ) (u v : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) := r.1 • copy 0 u + r.2 • copy 1 v

/-- The vector for the first strand of a letter. -/
def loVector (r : ℂ × ℂ) (u v : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) :=
  ((‖hiVector r u v‖ ^ 2)⁻¹ : ℂ) •
    ((conj r.2 * ‖v‖ ^ 2) • copy 0 u + (-(conj r.1 * ‖u‖ ^ 2)) • copy 1 v)

variable {r : ℂ × ℂ} {u v : ℓ²(ℕ, ℂ)}

theorem hiVector_ne_zero (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) : hiVector r u v ≠ 0 :=
  copy_add_ne_zero hr hu hv

theorem loVector_ne_zero (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) : loVector r u v ≠ 0 := by
  refine smul_ne_zero (inv_ne_zero (pow_ne_zero 2 ?_)) (copy_add_ne_zero (fun h ↦ hr ?_) hu hv)
  · simpa using hiVector_ne_zero hr hu hv
  · simpa [Prod.ext_iff, hu, hv, and_comm] using h

theorem hiVector_smul (r : ℂ × ℂ) (u v : ℓ²(ℕ, ℂ)) (a b c : ℂˣ) :
    hiVector (c * r.1 / a, c * r.2 / b) ((a : ℂ) • u) ((b : ℂ) • v) = (c : ℂ) • hiVector r u v := by
  rw [hiVector, hiVector, copy_smul, copy_smul, smul_smul, smul_smul, div_mul_cancel₀ _ a.ne_zero,
    div_mul_cancel₀ _ b.ne_zero, smul_add, smul_smul, smul_smul]

theorem loVector_smul (r : ℂ × ℂ) (u v : ℓ²(ℕ, ℂ)) (a b c : ℂˣ) :
    loVector (c * r.1 / a, c * r.2 / b) ((a : ℂ) • u) ((b : ℂ) • v) =
      (a * b / c : ℂ) • loVector r u v := by
  rw [loVector, hiVector_smul, loVector, norm_smul, copy_smul, copy_smul]
  have ha := a.ne_zero
  have hb := b.ne_zero
  have hc := c.ne_zero
  have ha' : conj (a : ℂ) ≠ 0 := by simp
  have hb' : conj (b : ℂ) ≠ 0 := by simp
  have hc' : conj (c : ℂ) ≠ 0 := by simp
  simp only [smul_add, smul_smul, norm_smul]
  push_cast
  simp only [mul_pow, ← Complex.mul_conj', map_div₀, map_mul]
  congr 2 <;> field_simp

theorem continuous_hiVector {X : Type*} [TopologicalSpace X] {r : X → ℂ × ℂ} {u v : X → ℓ²(ℕ, ℂ)}
    (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x ↦ hiVector (r x) (u x) (v x) := by
  have h₁ := (continuous_copy 0).comp hu
  have h₂ := (continuous_copy 1).comp hv
  exact (hr.fst.smul h₁).add (hr.snd.smul h₂)

theorem continuous_loVector {X : Type*} [TopologicalSpace X] {r : X → ℂ × ℂ} {u v : X → ℓ²(ℕ, ℂ)}
    (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) (hr₀ : ∀ x, r x ≠ 0)
    (hu₀ : ∀ x, u x ≠ 0) (hv₀ : ∀ x, v x ≠ 0) :
    Continuous fun x ↦ loVector (r x) (u x) (v x) := by
  have h₁ := (continuous_copy 0).comp hu
  have h₂ := (continuous_copy 1).comp hv
  have h₃ := continuous_hiVector hr hu hv
  have h₄ (x : X) : ((‖hiVector (r x) (u x) (v x)‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by simpa using hiVector_ne_zero (hr₀ x) (hu₀ x) (hv₀ x))
  refine Continuous.smul ((Complex.continuous_ofReal.comp h₃.norm).pow 2 |>.inv₀ h₄) ?_
  have h₅ : Continuous fun x ↦ (‖u x‖ : ℂ) := Complex.continuous_ofReal.comp hu.norm
  have h₆ : Continuous fun x ↦ (‖v x‖ : ℂ) := Complex.continuous_ofReal.comp hv.norm
  exact (((Complex.continuous_conj.comp hr.snd).mul (h₆.pow 2)).smul h₁).add
    ((((Complex.continuous_conj.comp hr.fst).mul (h₅.pow 2)).neg).smul h₂)

end Turn

variable {n : ℕ}

namespace Coordinates

/-- The vectors of the strands before the first letter. -/
def first : ∀ {w : List (Fin (n - 1) × Bool)}, Coordinates w → Fin n → ℓ²(ℕ, ℂ)
  | [], x, q => (x.2 q).1
  | l :: _, x, q =>
    if q = hi n l.1 then hiVector (x.1 0).1 (first x.tail (lo n l.1)) (first x.tail (hi n l.1))
    else if q = lo n l.1 then
      loVector (x.1 0).1 (first x.tail (lo n l.1)) (first x.tail (hi n l.1))
    else first x.tail q

variable {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

theorem first_hi (x : Coordinates (l :: w)) : x.first (hi n l.1) =
    hiVector (x.1 0).1 (x.tail.first (lo n l.1)) (x.tail.first (hi n l.1)) :=
  if_pos rfl

theorem lo_ne_hi (i : Fin (n - 1)) : lo n i ≠ hi n i := fun h ↦ by
  simpa [lo, hi] using congrArg Fin.val h

theorem first_lo (x : Coordinates (l :: w)) : x.first (lo n l.1) =
    loVector (x.1 0).1 (x.tail.first (lo n l.1)) (x.tail.first (hi n l.1)) :=
  (if_neg (lo_ne_hi l.1)).trans (if_pos rfl)

theorem first_of_ne (x : Coordinates (l :: w)) {q : Fin n} (h : q ≠ lo n l.1) (h' : q ≠ hi n l.1) :
    x.first q = x.tail.first q :=
  (if_neg h').trans (if_neg h)

theorem first_ne_zero (x : Coordinates w) (q : Fin n) : x.first q ≠ 0 := by
  induction w generalizing q with
  | nil => exact (x.2 q).2
  | cons l w ih =>
    by_cases h' : q = hi n l.1
    · rw [h', first_hi]
      exact hiVector_ne_zero (x.1 0).2 (ih _ _) (ih _ _)
    by_cases h : q = lo n l.1
    · rw [h, first_lo]
      exact loVector_ne_zero (x.1 0).2 (ih _ _) (ih _ _)
    · rw [first_of_ne x h h']
      exact ih _ _

theorem continuous_first (q : Fin n) : Continuous fun x : Coordinates w ↦ x.first q := by
  induction w generalizing q with
  | nil => exact continuous_vector q
  | cons l w ih =>
    have ih (q : Fin n) := (ih q).comp (continuous_tail (l := l))
    have h₀ : Continuous fun x : Coordinates (l :: w) ↦ (x.1 0).1 :=
      continuous_row (w := l :: w) (0 : Fin (w.length + 1))
    by_cases h' : q = hi n l.1
    · simp_rw [h', first_hi]
      exact continuous_hiVector h₀ (ih _) (ih _)
    by_cases h : q = lo n l.1
    · simp_rw [h, first_lo]
      exact continuous_loVector h₀ (ih _) (ih _) (fun x ↦ (x.1 0).2)
        (fun x ↦ x.tail.first_ne_zero _) fun x ↦ x.tail.first_ne_zero _
    · simp_rw [first_of_ne _ h h']
      exact ih q

/-- The numbers of the strands before the first letter act on the vectors of these strands. -/
theorem first_smul (t : torus w) (x : Coordinates w) (q : Fin n) :
    (t • x).first q = (t.1 0 q : ℂ) • x.first q := by
  induction w generalizing q with
  | nil => rfl
  | cons l w ih =>
    have h₀ : ((t • x).1 0).1 = (t.1 0 (hi n l.1) * (x.1 0).1.1 / t.1 1 (lo n l.1),
        t.1 0 (hi n l.1) * (x.1 0).1.2 / t.1 1 (hi n l.1)) := rfl
    have h₁ (q : Fin n) : (t • x).tail.first q = (t.1 1 q : ℂ) • x.tail.first q :=
      ih (tailTorus t) x.tail q
    by_cases h' : q = hi n l.1
    · rw [h', first_hi, first_hi, h₀, h₁, h₁, hiVector_smul]
    by_cases h : q = lo n l.1
    · rw [h, first_lo, first_lo, h₀, h₁, h₁, loVector_smul]
      congr 1
      have h₂ := congrArg Units.val (t.2 0).2
      rw [div_eq_iff (Units.ne_zero _)]
      exact h₂.symm
    · rw [first_of_ne _ h h', first_of_ne _ h h', h₁]
      exact congrArg (fun c : ℂˣ ↦ (c : ℂ) • _) ((t.2 0).1 q h h').symm

end Coordinates

end WebsterWilliamson

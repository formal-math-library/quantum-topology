/-
The Jones projection of an algebra between two consecutive levels of a Jones tower: existence,
uniqueness, and its relations with the tower.
-/
import Canon.Lemmas.Subfactor.Intermediate.Expectation

/-!
# The Jones projection of an intermediate algebra

For `T k ⊆ Q ⊆ T (k + 1)` with a basis `a`, `b` of `Q` over `T k`, the element
`f = ∑ i, a i * e (k + 1) * b i` of `T (k + 2)` is the projection of `T (k + 1)` onto `Q`: it is
the only element of `T (k + 2)` with `f * z * e (k + 1) = expect Q z * e (k + 1)` for `z` in
`T (k + 1)` (`Subfactor.Intermediate.IsProjection`).

## Main results

* `Subfactor.Intermediate.IsBasis.isProjection`: existence, by the formula.
* `Subfactor.Intermediate.IsProjection.unique`: uniqueness.
* `Subfactor.Intermediate.IsProjection.isStarProjection`, `mul_mul_eq`, `e_mul`, `mul_e`,
  `commute`, `tr_mul`: a self-adjoint idempotent which implements the expectation, contains
  `e (k + 1)`, commutes with `Q`, and has the Markov property.
-/

namespace Subfactor

namespace Intermediate

open Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- An element that vanishes after multiplication by every `x * e (k + 1)`, `x` in `T (k + 1)`,
is zero. -/
theorem eq_zero_of_forall_mul_e (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {d : B}
    (hd : ∀ x ∈ T (k + 1), d * x * e (k + 1) = 0) : d = 0 := by
  obtain ⟨m, x, y, hx, -, hxy⟩ := h.exists_sum_mul_e_mul_eq k (one_mem (T (k + 2)))
  rw [← mul_one d, ← hxy, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, hd _ (hx i), zero_mul]

/-- `f` is the Jones projection of `Q`, for `T k ⊆ Q ⊆ T (k + 1)`: it lies in `T (k + 2)` and
acts on the products `z * e (k + 1)` as the expectation onto `Q`. -/
structure IsProjection (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (k : ℕ)
    (Q : StarSubalgebra ℂ B) (f : B) : Prop where
  /-- The projection lies two levels up. -/
  mem : f ∈ T (k + 2)
  /-- It implements the expectation. -/
  mul_mul_e : ∀ z ∈ T (k + 1), f * z * e (k + 1) = expect tr Q z * e (k + 1)

variable {k n : ℕ} {Q : StarSubalgebra ℂ B} {a b : Fin n → B} {f : B}

/-- The element `∑ i, a i * e (k + 1) * b i` of a basis is the projection. -/
theorem IsBasis.isProjection (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) :
    IsProjection T e tr k Q (∑ i, a i * e (k + 1) * b i) := by
  have up : ∀ {q : B}, q ∈ Q → q ∈ T (k + 2) := fun hq => h.mono _ (hb.le_right hq)
  refine ⟨sum_mem fun i _ =>
    mul_mem (mul_mem (up (hb.left_mem i)) (h.e_mem k)) (up (hb.right_mem i)), fun z hz => ?_⟩
  rw [hb.expect_eq_sum h hz, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (a i) (cexp T tr k (b i * z)),
    ← e_mul_mul_e_eq_cexp h (mul_mem (hb.le_right (hb.right_mem i)) hz)]
  simp only [mul_assoc]

/-- There is at most one projection. -/
theorem IsProjection.unique (h : IsAlgebraicJonesTower T e tr) {g : B}
    (hf : IsProjection T e tr k Q f) (hg : IsProjection T e tr k Q g) : f = g := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mul_e h k fun x hx => ?_)
  rw [sub_mul, sub_mul, hf.mul_mul_e x hx, hg.mul_mul_e x hx, sub_self]

namespace IsProjection

/-- The projection is the sum over any basis. -/
theorem eq_sum (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) : f = ∑ i, a i * e (k + 1) * b i :=
  hf.unique h (hb.isProjection h)

/-- The projection is self-adjoint. -/
theorem star_eq (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) : star f = f := by
  refine IsProjection.unique h ⟨star_mem hf.mem, fun z hz => ?_⟩ hf
  have hE : expect tr Q z = ∑ i, star (b i) * cexp T tr k (star (a i) * z) := by
    have h1 := congrArg star (hb.expect_eq_sum' h (star_mem hz))
    rw [← hb.expect_star h (star_mem hz), star_star, star_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [star_mul, ← cexp_star h (mul_mem (star_mem hz) (hb.le_right (hb.left_mem i))), star_mul,
      star_star]
  rw [hf.eq_sum h hb, star_sum, hE, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (star (b i)) (cexp T tr k (star (a i) * z)),
    ← e_mul_mul_e_eq_cexp h (mul_mem (star_mem (hb.le_right (hb.left_mem i))) hz), star_mul,
    star_mul, h.star_e k]
  simp only [mul_assoc]

/-- The projection is idempotent. -/
theorem mul_self (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) : f * f = f := by
  refine IsProjection.unique h ⟨mul_mem hf.mem hf.mem, fun z hz => ?_⟩ hf
  rw [mul_assoc f f z, mul_assoc f, hf.mul_mul_e z hz, ← mul_assoc,
    hf.mul_mul_e _ (hb.le_right (expect_mem tr Q z)), hb.expect_of_mem h (expect_mem tr Q z)]

/-- The projection is a self-adjoint idempotent. -/
theorem isStarProjection (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) : IsStarProjection f :=
  ⟨hf.mul_self h hb, hf.star_eq h hb⟩

/-- The projection commutes with `Q`. -/
theorem commute (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) {q : B} (hq : q ∈ Q) : f * q = q * f := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mul_e h k fun x hx => ?_)
  rw [sub_mul, sub_mul, mul_assoc f q x, hf.mul_mul_e _ (mul_mem (hb.le_right hq) hx),
    hb.expect_mul_left h hq hx, mul_assoc q f x, mul_assoc q (f * x), hf.mul_mul_e x hx,
    ← mul_assoc, sub_self]

/-- The projection implements the expectation: `f * x * f = expect Q x * f`. -/
theorem mul_mul_eq (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) {x : B} (hx : x ∈ T (k + 1)) :
    f * x * f = expect tr Q x * f := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mul_e h k fun z hz => ?_)
  have hE := hb.le_right (expect_mem tr Q z)
  have e1 : f * x * f * z * e (k + 1) = f * (x * expect tr Q z) * e (k + 1) := by
    rw [mul_assoc (f * x) f z, mul_assoc (f * x), hf.mul_mul_e z hz]
    simp only [mul_assoc]
  have e2 : expect tr Q x * f * z * e (k + 1) =
      expect tr Q x * expect tr Q z * e (k + 1) := by
    rw [mul_assoc (expect tr Q x) f z, mul_assoc (expect tr Q x), hf.mul_mul_e z hz, ← mul_assoc]
  rw [sub_mul, sub_mul, e1, e2, hf.mul_mul_e _ (mul_mem hx hE),
    hb.expect_mul_right h (expect_mem tr Q z) hx, sub_self]

/-- The projection contains `e (k + 1)`: `f * e (k + 1) = e (k + 1)`. -/
theorem mul_e (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) : f * e (k + 1) = e (k + 1) := by
  simpa [hb.expect_of_mem h (one_mem Q)] using hf.mul_mul_e 1 (one_mem _)

/-- The projection contains `e (k + 1)`: `e (k + 1) * f = e (k + 1)`. -/
theorem e_mul (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) : e (k + 1) * f = e (k + 1) := by
  have h1 := congrArg star (hf.mul_e h hb)
  rwa [star_mul, h.star_e k, hf.star_eq h hb] at h1

/-- The Markov property: `tr (x * f) = ρ * tr x` when `τ • ∑ i, a i * b i = ρ • 1`. -/
theorem tr_mul (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) {ρ : ℂ}
    (hρ : tr (e 1) • ∑ i, a i * b i = ρ • (1 : B)) {x : B} (hx : x ∈ T (k + 1)) :
    tr (x * f) = ρ * tr x := by
  have hA : ∀ {q : B}, q ∈ Q → q ∈ T (k + 1) := fun hq => hb.le_right hq
  have up : ∀ {q : B}, q ∈ T (k + 1) → q ∈ T (k + 2) := fun hq => h.mono _ hq
  have h1 : ∀ i, tr (x * (a i * e (k + 1) * b i)) = tr (e 1) * tr (x * (a i * b i)) := fun i => by
    rw [show x * (a i * e (k + 1) * b i) = x * a i * e (k + 1) * b i by simp only [mul_assoc],
      h.tr_mul_comm (k + 2) _
        (mul_mem (up (mul_mem hx (hA (hb.left_mem i)))) (h.e_mem k)) _ (up (hA (hb.right_mem i))),
      ← mul_assoc, h.markov k _ (mul_mem (hA (hb.right_mem i)) (mul_mem hx (hA (hb.left_mem i)))),
      h.tr_mul_comm (k + 1) _ (hA (hb.right_mem i)) _ (mul_mem hx (hA (hb.left_mem i))), mul_assoc]
  rw [hf.eq_sum h hb, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun i _ => h1 i,
    ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, ← smul_eq_mul, ← map_smul, ← mul_smul_comm, hρ,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul]

/-- The constant `ρ` of the Markov property is positive. -/
theorem exists_rho_pos (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    (hf : IsProjection T e tr k Q f) {ρ : ℂ}
    (hρ : tr (e 1) • ∑ i, a i * b i = ρ • (1 : B)) : ∃ r : ℝ, 0 < r ∧ ρ = r := by
  have hne : f ≠ 0 := fun h0 => h.e_ne_zero k (by rw [← hf.mul_e h hb, h0, zero_mul])
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos (k + 2) f hf.mem hne
  refine ⟨r, hr, ?_⟩
  have h1 := hf.tr_mul h hb hρ (one_mem _)
  rw [one_mul, h.tr_one, mul_one] at h1
  rw [← hr', hf.star_eq h hb, hf.mul_self h hb, h1]

end IsProjection

end Intermediate

end Subfactor

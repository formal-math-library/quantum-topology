import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# The zero set of a combination of characters

Let `K₀` be a field with a degree function `deg : K₀ → ℤ` that is additive on products of
nonzero elements and satisfies `deg (x + y) ≤ max (deg x) (deg y)` on nonzero sums of nonzero
elements (for a field of rational functions: the difference of the degrees of numerator and
denominator), and let `v₀` be a unit with `deg v₀ ≠ 0`.  If a sum of nonzero elements vanishes,
two of them have the same degree.  Applied to the value of a nonzero polynomial `c` at the point
`(v₀ ^ lam l)_l`, whose monomials have the degrees `deg c_α + (α ⬝ lam) deg v₀`, this shows that
the integer vectors `lam` at which the value vanishes lie on finitely many hyperplanes
`(α - α') ⬝ lam = e`, with `α ≠ α'` exponents of `c`
(`QHolonomic.Orthant.exists_finset_forall_eval_eq_zero_imp`).

The last section gives the degree function on a field `K₀` with a homomorphism to a field of
rational functions: the degree of the image.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset

namespace QHolonomic.Orthant

variable {K₀ : Type*} [Field K₀]

section Degree

variable (deg : K₀ → ℤ)

/-- A degree function that is additive on products vanishes at `1`. -/
theorem deg_one_eq_zero (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y) :
    deg 1 = 0 := by
  have h := hmul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

/-- A degree function that is additive on products takes the same value at `x` and `-x`. -/
theorem deg_neg_eq (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y) {x : K₀}
    (hx : x ≠ 0) : deg (-x) = deg x := by
  have h1 : (-1 : K₀) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h := hmul (-1) (-1) h1 h1
  rw [neg_one_mul, neg_neg, deg_one_eq_zero deg hmul] at h
  rw [← neg_one_mul, hmul _ _ h1 hx]
  omega

/-- A degree function that is additive on products sends the integer power `v ^ n` of a unit to
`n * deg v`. -/
theorem deg_zpow_eq (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y) (v : K₀ˣ)
    (n : ℤ) : deg ((v ^ n : K₀ˣ) : K₀) = n * deg (v : K₀) := by
  have hnat : ∀ m : ℕ, deg ((v ^ m : K₀ˣ) : K₀) = m * deg (v : K₀) := by
    intro m
    induction m with
    | zero => simpa using deg_one_eq_zero deg hmul
    | succ m ih =>
      rw [pow_succ, Units.val_mul, hmul _ _ (Units.ne_zero _) (Units.ne_zero _), ih]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, hnat]
  · have h := hmul ((v ^ m : K₀ˣ) : K₀) (((v ^ m)⁻¹ : K₀ˣ) : K₀) (Units.ne_zero _)
      (Units.ne_zero _)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, deg_one_eq_zero deg hmul, hnat] at h
    rw [zpow_neg, zpow_natCast]
    linarith

/-- The degree of a nonzero sum of elements that are zero or of degree less than `D` is less
than `D`. -/
theorem deg_sum_lt (hadd : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → deg (x + y) ≤ max (deg x) (deg y))
    {α : Type*} (s : Finset α) (t : α → K₀) (D : ℤ) (ht : ∀ a ∈ s, t a ≠ 0 → deg (t a) < D)
    (hne : ∑ a ∈ s, t a ≠ 0) : deg (∑ a ∈ s, t a) < D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    have ht' : ∀ b ∈ s, t b ≠ 0 → deg (t b) < D := fun b hb =>
      ht b (Finset.mem_insert_of_mem hb)
    by_cases h1 : t a = 0
    · rw [h1, zero_add] at hne ⊢
      exact ih ht' hne
    · by_cases h2 : ∑ b ∈ s, t b = 0
      · rw [h2, add_zero]
        exact ht a (Finset.mem_insert_self a s) h1
      · exact (hadd _ _ h1 h2 hne).trans_lt
          (max_lt (ht a (Finset.mem_insert_self a s) h1) (ih ht' h2))

/-- If a sum of nonzero elements over a nonempty finite set vanishes, two of its terms have the
same degree. -/
theorem exists_ne_deg_eq_of_sum_eq_zero
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y)
    (hadd : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → deg (x + y) ≤ max (deg x) (deg y))
    {α : Type*} (s : Finset α) (hs : s.Nonempty) (t : α → K₀) (ht : ∀ a ∈ s, t a ≠ 0)
    (h0 : ∑ a ∈ s, t a = 0) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ deg (t a) = deg (t b) := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s (fun a => deg (t a)) hs
  by_contra hcon
  have hlt : ∀ b ∈ s.erase a, t b ≠ 0 → deg (t b) < deg (t a) := by
    intro b hb _
    have hb' := Finset.mem_of_mem_erase hb
    refine lt_of_le_of_ne (hmax b hb') fun h => hcon ⟨a, ha, b, hb', ?_, h.symm⟩
    exact (Finset.ne_of_mem_erase hb).symm
  have hsum : ∑ b ∈ s.erase a, t b = -t a := by
    rw [eq_neg_iff_add_eq_zero, add_comm, Finset.add_sum_erase s t ha, h0]
  have h1 := deg_sum_lt deg hadd (s.erase a) t (deg (t a)) hlt
    (by rw [hsum]; exact neg_ne_zero.2 (ht a ha))
  rw [hsum, deg_neg_eq deg hmul (ht a ha)] at h1
  exact lt_irrefl _ h1

end Degree

/-- A product of integer powers of a unit is the power with the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {κ : Type*} (s : Finset κ) (g : G)
    (e : κ → ℤ) : ∏ l ∈ s, g ^ e l = g ^ ∑ l ∈ s, e l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- The value of the monomial with exponent vector `α` at the point with coordinates
`v₀ ^ lam l` is the power of `v₀` with exponent `α ⬝ lam`. -/
theorem prod_val_zpow_pow {κ : Type*} [Fintype κ] (v₀ : K₀ˣ) (lam : κ → ℤ) (α : κ →₀ ℕ) :
    ∏ l, ((v₀ ^ lam l : K₀ˣ) : K₀) ^ α l =
      ((v₀ ^ ∑ l, (α l : ℤ) * lam l : K₀ˣ) : K₀) := by
  rw [← prod_zpow_eq_zpow_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm]

/-- **Zero set lemma.**  The integer points `lam` where a nonzero polynomial `c`, evaluated at
the powers `v₀ ^ lam l`, vanishes lie on finitely many hyperplanes `(α - α') ⬝ lam = e`, with
`α ≠ α'` exponent vectors of `c`.  Here `deg` is a degree function, additive on products of
nonzero elements and with `deg (x + y) ≤ max (deg x) (deg y)`, such that `deg v₀ ≠ 0`. -/
theorem exists_finset_forall_eval_eq_zero_imp {κ : Type*} [Fintype κ] (deg : K₀ → ℤ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y)
    (hadd : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → deg (x + y) ≤ max (deg x) (deg y))
    (v₀ : K₀ˣ) (hv : deg (v₀ : K₀) ≠ 0) (c : MvPolynomial κ K₀) (hc : c ≠ 0) :
    ∃ Z : Finset ((κ → ℤ) × ℤ),
      (∀ z ∈ Z, ∃ α ∈ c.support, ∃ α' ∈ c.support, α ≠ α' ∧
        z.1 = fun l => (α l : ℤ) - (α' l : ℤ)) ∧
      ∀ lam : κ → ℤ, MvPolynomial.eval (fun l => ((v₀ ^ lam l : K₀ˣ) : K₀)) c = 0 →
        ∃ z ∈ Z, ∑ l, z.1 l * lam l = z.2 := by
  classical
  refine ⟨((c.support ×ˢ c.support).filter fun p => p.1 ≠ p.2).image fun p =>
    (fun l => (p.1 l : ℤ) - (p.2 l : ℤ),
      (deg (c.coeff p.2) - deg (c.coeff p.1)) / deg (v₀ : K₀)), fun z hz => ?_, fun lam h0 => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, rfl⟩
  · rw [MvPolynomial.eval_eq'] at h0
    simp only [prod_val_zpow_pow] at h0
    have hne : ∀ α ∈ c.support,
        c.coeff α * ((v₀ ^ ∑ l, (α l : ℤ) * lam l : K₀ˣ) : K₀) ≠ 0 := fun α hα =>
      mul_ne_zero (MvPolynomial.mem_support_iff.1 hα) (Units.ne_zero _)
    have hdeg : ∀ α ∈ c.support,
        deg (c.coeff α * ((v₀ ^ ∑ l, (α l : ℤ) * lam l : K₀ˣ) : K₀)) =
          deg (c.coeff α) + (∑ l, (α l : ℤ) * lam l) * deg (v₀ : K₀) := fun α hα => by
      rw [hmul _ _ (MvPolynomial.mem_support_iff.1 hα) (Units.ne_zero _),
        deg_zpow_eq deg hmul]
    obtain ⟨α, hα, α', hα', hαα', heq⟩ := exists_ne_deg_eq_of_sum_eq_zero deg hmul hadd
      c.support (Finset.nonempty_iff_ne_empty.2 fun h => hc (MvPolynomial.support_eq_empty.1 h))
      _ hne h0
    rw [hdeg α hα, hdeg α' hα'] at heq
    refine ⟨_, Finset.mem_image.2 ⟨(α, α'), ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hα, hα'⟩, hαα'⟩
    · have h1 : deg (c.coeff α') - deg (c.coeff α) =
          (∑ l, ((α l : ℤ) - (α' l : ℤ)) * lam l) * deg (v₀ : K₀) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        linarith
      change ∑ l, ((α l : ℤ) - (α' l : ℤ)) * lam l =
        (deg (c.coeff α') - deg (c.coeff α)) / deg (v₀ : K₀)
      rw [h1, Int.mul_ediv_cancel _ hv]

section RatFunc

variable {F : Type*} [Field F] [Algebra K₀ (RatFunc F)]

/-- The degree of the image in a field of rational functions is additive on products of nonzero
elements. -/
theorem intDegree_algebraMap_mul (x y : K₀) (hx : x ≠ 0) (hy : y ≠ 0) :
    (algebraMap K₀ (RatFunc F) (x * y)).intDegree =
      (algebraMap K₀ (RatFunc F) x).intDegree + (algebraMap K₀ (RatFunc F) y).intDegree := by
  rw [map_mul, RatFunc.intDegree_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]

/-- The degree of the image in a field of rational functions of a nonzero sum of nonzero
elements is at most the larger of the degrees of the images of its terms. -/
theorem intDegree_algebraMap_add_le (x y : K₀) (_hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    (algebraMap K₀ (RatFunc F) (x + y)).intDegree ≤
      max (algebraMap K₀ (RatFunc F) x).intDegree (algebraMap K₀ (RatFunc F) y).intDegree := by
  rw [map_add]
  exact RatFunc.intDegree_add_le ((map_ne_zero _).2 hy)
    (by rw [← map_add]; exact (map_ne_zero _).2 hxy)

omit [Field K₀] in
/-- The degree of the power `X ^ n` of the variable of a field of rational functions is `n`. -/
theorem intDegree_X_pow (n : ℕ) : ((RatFunc.X : RatFunc F) ^ n).intDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih,
      RatFunc.intDegree_X]
    push_cast
    rfl

end RatFunc

end QHolonomic.Orthant

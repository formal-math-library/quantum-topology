import Canon.Lemmas.LieAlgebra.Classification.RootMoments
import Canon.Published3.RootSystem.QuarticTraceIdentity

/-!
# The quartic trace identity and the moments of the roots

The official quartic trace identity says of a family of linear forms that the sum of their fourth
powers is a multiple of the square of the sum of their squares.  The proofs about the exceptional
Lie algebras check an identity of the moment tensors of a list of positive roots.  For all indices
together it is the official identity of the roots, by polarisation.

## Main definitions and results

* `Published3.Links.QuarticTrace.rootForms`: the linear forms of the roots of a list and of their
  negatives.
* `Published3.Links.QuarticTrace.hasFourthMoment_iff`: the two identities are equivalent.
-/

open CartanMatrix

namespace Published3.Links.QuarticTrace

variable {n : ℕ} (K : Type*) [Field K] (R : List (Fin n → ℤ))

/-- The linear form with given integer coefficients. -/
noncomputable def rootForm (c : Fin n → ℤ) : Module.Dual K (Fin n → K) :=
  ∑ j, (c j : K) • LinearMap.proj j

/-- The linear forms of the roots of a list, and those of their negatives. -/
noncomputable def rootForms : Fin R.length ⊕ Fin R.length → Module.Dual K (Fin n → K) :=
  Sum.elim (fun t => rootForm K R[t]) fun t => -rootForm K R[t]

/-- The value of a linear form. -/
theorem rootForm_apply (c : Fin n → ℤ) (x : Fin n → K) : rootForm K c x = coordForm c x := by
  simp [rootForm, coordForm]

/-- The sum of the values of an even function at the roots is twice the sum over the list. -/
theorem sum_rootForms_pow (x : Fin n → K) {m : ℕ} (hm : Even m) :
    ∑ i, rootForms K R i x ^ m = 2 * (R.map fun c => coordForm c x ^ m).sum := by
  rw [Fintype.sum_sum_type]
  simp only [rootForms, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, hm.neg_pow, rootForm_apply]
  rw [← two_mul, ← Fin.sum_univ_fun_getElem]
  rfl

/-- The integer value of a linear form at a sum. -/
theorem coordForm_add (c x y : Fin n → ℤ) :
    coordForm c (x + y) = coordForm c x + coordForm c y := by
  simp [coordForm, mul_add, Finset.sum_add_distrib]

/-- The value of a linear form at a unit vector is a coefficient. -/
theorem coordForm_single (c : Fin n → ℤ) (i : Fin n) : coordForm c (Pi.single i (1 : ℤ)) = c i := by
  simp [coordForm, Pi.single_apply]

/-- The fourth difference of a function at zero, in four directions. -/
def difference (f : (Fin n → ℤ) → ℤ) (a b c d : Fin n → ℤ) : ℤ :=
  f (a + b + c + d) - (f (a + b + c) + f (a + b + d) + f (a + c + d) + f (b + c + d)) +
    (f (a + b) + f (a + c) + f (a + d) + f (b + c) + f (b + d) + f (c + d)) -
    (f a + f b + f c + f d)

/-- Proportional functions have proportional fourth differences. -/
theorem mul_difference {f g : (Fin n → ℤ) → ℤ} {r s : ℤ} (h : ∀ x, r * f x = s * g x)
    (a b c d : Fin n → ℤ) : r * difference f a b c d = s * difference g a b c d := by
  unfold difference
  linear_combination h (a + b + c + d) -
    (h (a + b + c) + h (a + b + d) + h (a + c + d) + h (b + c + d)) +
    (h (a + b) + h (a + c) + h (a + d) + h (b + c) + h (b + d) + h (c + d)) -
    (h a + h b + h c + h d)

/-- The fourth difference of the sum of the fourth powers. -/
theorem difference_sum_pow_four (i j k l : Fin n) :
    difference (fun x => (R.map fun c => coordForm c x ^ 4).sum) (Pi.single i 1) (Pi.single j 1)
      (Pi.single k 1) (Pi.single l 1) = 24 * fourthMoment R i j k l := by
  simp only [difference, fourthMoment, coordForm_add, coordForm_single]
  induction R with
  | nil => simp
  | cons c R ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

/-- The sum of the squares at a sum. -/
theorem sum_sq_add (x y : Fin n → ℤ) :
    (R.map fun c => coordForm c (x + y) ^ 2).sum = (R.map fun c => coordForm c x ^ 2).sum +
      (R.map fun c => coordForm c y ^ 2).sum +
        2 * (R.map fun c => coordForm c x * coordForm c y).sum := by
  simp only [coordForm_add]
  induction R with
  | nil => simp
  | cons c R ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

/-- The sum of the products is additive. -/
theorem sum_mul_add (x y z : Fin n → ℤ) :
    (R.map fun c => coordForm c (x + y) * coordForm c z).sum =
      (R.map fun c => coordForm c x * coordForm c z).sum +
        (R.map fun c => coordForm c y * coordForm c z).sum := by
  simp only [coordForm_add, add_mul, List.sum_map_add]

/-- The fourth difference of the square of the sum of the squares. -/
theorem difference_sum_sq (i j k l : Fin n) :
    difference (fun x => (R.map fun c => coordForm c x ^ 2).sum ^ 2) (Pi.single i 1)
      (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
        8 * (secondMoment R i j * secondMoment R k l + secondMoment R i k * secondMoment R j l +
          secondMoment R i l * secondMoment R j k) := by
  simp only [difference, sum_sq_add, sum_mul_add]
  simp only [coordForm_single, secondMoment]
  ring

/-- **The identity of the moments of a list of positive roots, for all indices, is the official
quartic trace identity** of the roots, with the constant `p / q`. -/
theorem hasFourthMoment_iff [CharZero K] {p q : ℤ} (hq : q ≠ 0) :
    (∀ i j k l, HasFourthMoment R p q i j k l) ↔
      HasQuarticTraceIdentity (rootForms K R) (p / q : K) := by
  have hq' : (q : K) ≠ 0 := Int.cast_ne_zero.2 hq
  have hR (x : Fin n → K) : ∑ i, rootForms K R i x ^ 4 =
      p / q * (∑ i, rootForms K R i x ^ 2) ^ 2 ↔ (q : K) * (R.map fun c => coordForm c x ^ 4).sum =
        2 * p * (R.map fun c => coordForm c x ^ 2).sum ^ 2 := by
    rw [sum_rootForms_pow K R x (by decide), sum_rootForms_pow K R x (by decide)]
    field_simp
  constructor
  · intro h x
    refine (hR x).2 ?_
    have h4 := sum_map_coordForm_eq h x x x x
    have e4 (c : Fin n → ℤ) : coordForm c x * coordForm c x * (coordForm c x * coordForm c x) =
        coordForm c x ^ 4 := by ring
    simp only [e4] at h4
    simp only [← pow_two] at h4
    linear_combination h4 / 3
  · intro h i j k l
    have key (x : Fin n → ℤ) : q * (R.map fun c => coordForm c x ^ 4).sum =
        2 * p * (R.map fun c => coordForm c x ^ 2).sum ^ 2 := by
      have h' := (hR fun j => (x j : K)).1 (h _)
      have hc (m : ℕ) : (((R.map fun c => coordForm c x ^ m).sum : ℤ) : K) =
          (R.map fun c => coordForm c (fun j => (x j : K)) ^ m).sum := by
        simp [coordForm, Function.comp_def]
      rw [← hc, ← hc] at h'
      exact_mod_cast h'
    have hd := mul_difference key (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
    rw [difference_sum_pow_four, difference_sum_sq] at hd
    refine mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide) ?_
    linear_combination hd

end Published3.Links.QuarticTrace

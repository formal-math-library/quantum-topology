import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.TorusLinkHomology.Expansion

/-!
# The Hogancamp–Mellit family for the torus links on two strands

The values `p(00, 0ⁿ)` of the family of Hogancamp and Mellit, whose expansions are the graded
ranks of the triply graded homology of the torus links `T(2, n)`, satisfy a recursion in steps
of two:

`p(00, 0ⁿ⁺²) = (1 + a) / (1 - q) * (1 + a t⁻¹) + q t⁻¹ p(00, 0ⁿ)`,

with `p(00, ∅) = ((1 + a) / (1 - q))²` and `p(00, 0) = (1 + a) / (1 - q)`.

* `HogancampMellit.poly_pair_false_add_two`: the recursion.
* `HogancampMellit.expansionCoeff_poly_pair_false_add_two`: the recursion on the coefficients
  of the expansions in the grading variables `Q`, `A`, `T`.
-/

noncomputable section

namespace HogancampMellit

/-- `p(0, 0ᶜ) = (1 + a) / (1 - q)` for every `c`. -/
theorem poly_singleton_false_zeros (c : ℕ) :
    poly [false] (List.replicate c false) = (1 + a) / (1 - q) := by
  cases c with
  | zero => simp [poly_nil_right]
  | succ c => exact poly_singleton_false_replicate c

/-- `p(11, 10ᶜ10ⁱ) = (t + a)(1 + a)`. -/
theorem poly_pair_true_zeros (c i : ℕ) :
    poly [true, true] (true :: (List.replicate c false ++ true :: List.replicate i false)) =
      (t + a) * (1 + a) := by
  induction i with
  | zero =>
    have h := poly_append_true_true [true] (true :: List.replicate c false)
    rw [poly_singleton_true_cons_replicate] at h
    refine h.trans ?_
    simp
  | succ i ih =>
    have h := poly_append_true_false [true]
      (true :: (List.replicate c false ++ true :: List.replicate i false))
    have hw : true :: (List.replicate c false ++ true :: List.replicate (i + 1) false) =
        (true :: (List.replicate c false ++ true :: List.replicate i false)) ++ [false] := by
      simp [List.replicate_succ']
    rw [hw]
    exact h.trans ih

/-- `p(10, 0ᶜ1) = 1 + a`. -/
theorem poly_true_false_zeros_zero (c : ℕ) :
    poly [true, false] (List.replicate c false ++ [true]) = 1 + a :=
  (poly_append_false_true [true] (List.replicate c false)).trans
    (poly_singleton_true_cons_replicate c)

/-- `p(01, 0ᶜ1) = (1 + a) (1 + a) / (1 - q)`. -/
theorem poly_false_true_zeros_zero (c : ℕ) :
    poly [false, true] (List.replicate c false ++ [true]) = (1 + a) * ((1 + a) / (1 - q)) := by
  have h := poly_append_true_true [false] (List.replicate c false)
  rw [poly_singleton_false_zeros] at h
  refine h.trans ?_
  simp

/-- `p(10, 0ᶜ10ⁱ⁺¹) = t⁻¹ (t + a)(1 + a) + q t⁻¹ p(01, 0ᶜ⁺¹10ⁱ)`. -/
theorem poly_true_false_zeros_succ (c i : ℕ) :
    poly [true, false] (List.replicate c false ++ true :: List.replicate (i + 1) false) =
      t⁻¹ * ((t + a) * (1 + a)) +
        q * t⁻¹ * poly [false, true]
          (List.replicate (c + 1) false ++ true :: List.replicate i false) := by
  have h := poly_append_false_false_of_ne [true]
    (List.replicate c false ++ true :: List.replicate i false) (by decide)
  rw [poly_pair_true_zeros] at h
  have hw : List.replicate c false ++ true :: List.replicate (i + 1) false =
      (List.replicate c false ++ true :: List.replicate i false) ++ [false] := by
    simp [List.replicate_succ']
  have hw' : false :: (List.replicate c false ++ true :: List.replicate i false) =
      List.replicate (c + 1) false ++ true :: List.replicate i false := by
    simp [List.replicate_succ]
  rw [hw, ← hw']
  refine h.trans ?_
  simp

/-- `p(01, 0ᶜ10ⁱ⁺¹) = p(10, 0ᶜ10ⁱ)`. -/
theorem poly_false_true_zeros_succ (c i : ℕ) :
    poly [false, true] (List.replicate c false ++ true :: List.replicate (i + 1) false) =
      poly [true, false] (List.replicate c false ++ true :: List.replicate i false) := by
  have h := poly_append_true_false [false]
    (List.replicate c false ++ true :: List.replicate i false)
  have hw : List.replicate c false ++ true :: List.replicate (i + 1) false =
      (List.replicate c false ++ true :: List.replicate i false) ++ [false] := by
    simp [List.replicate_succ']
  rw [hw]
  exact h

/-- `p(10, 0ᶜ10ⁱ⁺²) = t⁻¹ (t + a)(1 + a) + q t⁻¹ p(10, 0ᶜ⁺¹10ⁱ)`. -/
theorem poly_true_false_zeros_add_two (c i : ℕ) :
    poly [true, false] (List.replicate c false ++ true :: List.replicate (i + 2) false) =
      t⁻¹ * ((t + a) * (1 + a)) +
        q * t⁻¹ * poly [true, false]
          (List.replicate (c + 1) false ++ true :: List.replicate i false) := by
  rw [poly_true_false_zeros_succ, poly_false_true_zeros_succ]

/-- The value `p(10, 0ᶜ10ⁱ)` does not depend on `c`. -/
theorem poly_true_false_zeros (c i : ℕ) :
    poly [true, false] (List.replicate c false ++ true :: List.replicate i false) =
      poly [true, false] (true :: List.replicate i false) := by
  induction i using Nat.twoStepInduction generalizing c with
  | zero =>
    exact (poly_true_false_zeros_zero c).trans (poly_true_false_zeros_zero 0).symm
  | one =>
    have h0 := poly_true_false_zeros_succ 0 0
    have h1 := poly_true_false_zeros_succ c 0
    have e0 : poly [false, true] (List.replicate (0 + 1) false ++ true :: List.replicate 0 false) =
        (1 + a) * ((1 + a) / (1 - q)) := poly_false_true_zeros_zero (0 + 1)
    have e1 : poly [false, true] (List.replicate (c + 1) false ++ true :: List.replicate 0 false) =
        (1 + a) * ((1 + a) / (1 - q)) := poly_false_true_zeros_zero (c + 1)
    rw [e0] at h0
    rw [e1] at h1
    exact h1.trans h0.symm
  | more i ih _ =>
    have h0 := poly_true_false_zeros_add_two 0 i
    rw [poly_true_false_zeros_add_two, ih (c + 1)]
    refine Eq.trans ?_ h0.symm
    rw [ih (0 + 1)]

/-- `p(00, 0ⁿ⁺¹) = (1 - q)⁻¹ p(10, 10ⁿ)`. -/
theorem poly_pair_false_succ (n : ℕ) :
    poly [false, false] (List.replicate (n + 1) false) =
      (1 - q)⁻¹ * poly [true, false] (true :: List.replicate n false) :=
  poly_replicate_succ 1 n

/-- `p(00, ∅) = ((1 + a) / (1 - q))²`, the value for the unlink of two components. -/
theorem poly_pair_false_nil :
    poly [false, false] (List.replicate 0 false) = ((1 + a) / (1 - q)) ^ 2 := by
  simp [poly_nil_right]

/-- `p(00, 0) = (1 + a) / (1 - q)`, the value for the unknot. -/
theorem poly_pair_false_singleton :
    poly [false, false] (List.replicate 1 false) = (1 + a) / (1 - q) := by
  have h : poly [true, false] (true :: List.replicate 0 false) = 1 + a :=
    poly_true_false_zeros_zero 0
  rw [poly_pair_false_succ, h, div_eq_mul_inv, mul_comm]

/-- **The recursion for the torus links on two strands**:
`p(00, 0ⁿ⁺²) = (1 + a) / (1 - q) * (1 + a t⁻¹) + q t⁻¹ p(00, 0ⁿ)`. -/
theorem poly_pair_false_add_two (n : ℕ) :
    poly [false, false] (List.replicate (n + 2) false) =
      (1 + a) / (1 - q) * (1 + a * t⁻¹) +
        q * t⁻¹ * poly [false, false] (List.replicate n false) := by
  have hq := one_sub_q_ne_zero
  have ht := t_ne_zero
  cases n with
  | zero =>
    have h1 := poly_true_false_zeros_succ 0 0
    have e0 : poly [false, true] (List.replicate (0 + 1) false ++ true :: List.replicate 0 false) =
        (1 + a) * ((1 + a) / (1 - q)) := poly_false_true_zeros_zero (0 + 1)
    rw [e0] at h1
    have h2 : poly [false, false] (List.replicate 0 false) = ((1 + a) / (1 - q)) ^ 2 := by
      simp [poly_nil_right]
    rw [poly_pair_false_succ, h2]
    refine (congrArg (fun x => (1 - q)⁻¹ * x) h1).trans ?_
    field_simp
  | succ n =>
    have h1 := poly_true_false_zeros_add_two 0 n
    rw [poly_true_false_zeros (0 + 1) n] at h1
    rw [poly_pair_false_succ, poly_pair_false_succ]
    refine (congrArg (fun x => (1 - q)⁻¹ * x) h1).trans ?_
    field_simp

/-- The recursion for the torus links on two strands, on the coefficients of the expansions in
the grading variables: the coefficient of `Q ^ i * A ^ j * T ^ k` in `p(00, 0ⁿ⁺²)` is the sum of
that of the unknot, of that of the unknot shifted by `A T⁻²`, and of that of `p(00, 0ⁿ)` shifted
by `Q⁴ T⁻²`. -/
theorem expansionCoeff_poly_pair_false_add_two (n : ℕ) (i j k : ℤ) :
    expansionCoeff (poly [false, false] (List.replicate (n + 2) false)) i j k =
      expansionCoeff ((1 + a) / (1 - q)) i j k +
        expansionCoeff ((1 + a) / (1 - q)) i (j - 1) (k + 2) +
        expansionCoeff (poly [false, false] (List.replicate n false)) (i - 4) j (k + 2) := by
  have h : poly [false, false] (List.replicate (n + 2) false) =
      (1 + a) / (1 - q) + a * (t⁻¹ * ((1 + a) / (1 - q))) +
        q * (t⁻¹ * poly [false, false] (List.replicate n false)) := by
    rw [poly_pair_false_add_two]
    ring
  rw [h, expansionCoeff_add, expansionCoeff_add, expansionCoeff_a_mul, expansionCoeff_inv_t_mul,
    expansionCoeff_q_mul, expansionCoeff_inv_t_mul, add_sub_cancel_right,
    show i - 2 - 2 = i - 4 by ring]

end HogancampMellit

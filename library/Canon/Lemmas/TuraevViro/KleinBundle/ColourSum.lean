/-
The sum over the colours of the edges of a spine that is a Klein bottle.
-/
import Canon.Lemmas.Checks.TuraevViro.Pentagon

/-!
# A sum over five colours

The state sum of the interval bundle over the Klein bottle runs over the colours `h`, `d`, `w` of
the sides and the diagonal of the square and the colours `a`, `b` of two edges that leave it.  The
identity of Biedenharn and Elliott replaces the tetrahedra on the two sides of a triangle by three
tetrahedra at a new edge, and orthogonality evaluates the sums over `h`, `d` and `w`.

## Main results

* `TuraevViro.KleinBundle.sum_tetra_mul_tetra`: orthogonality for different colours.
* `TuraevViro.KleinBundle.sum_square`: the sum over `h`, `d` and `w`.
-/

namespace TuraevViro.KleinBundle

open QuantumGroup Finset Checks.TuraevViroMoves

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

section Weights

variable (hq : QIntNeZero (K := K) (A ^ 2) r) (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K))

include hq hr0

/-- The `6j`-symbols with different first colours are orthogonal. -/
theorem sum_tetra_mul_tetra {c c' a b a' b' : ℕ} (h : c ≠ c') :
    ∑ x ∈ range (r - 1), loop A x * (tetra A r c a b x b' a' * tetra A r c' a b x b' a' *
      (tri A r a a' x * tri A r b b' x)) = 0 := by
  have h0 : tri A r c c' 0 = (0 : K) := if_neg fun H => h <| by
    have := H.2.2.2.2.1
    have := H.2.2.2.2.2.1
    omega
  have e := isPentagon hq hr0 a' c c' 0 a b b b' b'
  rw [h0, mul_zero] at e
  rw [← e]
  refine sum_congr rfl fun x _ => ?_
  rw [summand, (by rw [tetra_swap12, tetra_swap23] :
    tetra A r 0 b b x b' b' = tetra A r b b' x b' b 0)]
  by_cases hx : Admissible r b b' x
  · linear_combination -(loop A x * tetra A r c a b x b' a' * tetra A r c' a b x b' a' *
      tri A r a a' x * tri A r b b' x) * tri_mul_tetra_zero hq hx
  · rw [show tri A r b b' x = (0 : K) from if_neg hx]
    ring

/-- The two tetrahedra on a triangle of the square, as a sum over the colour of a new edge. -/
theorem tetra_mul_tetra_mul_tri (h d w a b : ℕ) :
    tetra A r h d w b b a * tetra A r h d w a a b * tri A r h d w =
      ∑ x ∈ range (r - 1), loop A x * tri A r x a b ^ 3 *
        (tetra A r x a b h a b * tetra A r x a b d a b * tetra A r x b a w a b) := by
  rw [← isPentagon hq hr0 b h d w a b b a a]
  refine sum_congr rfl fun x _ => ?_
  rw [summand, (by rw [tetra_swap12, tetra_swap03] : tetra A r h a b x a b = tetra A r x a b h a b),
    (by rw [tetra_swap12, tetra_swap03] : tetra A r d a b x a b = tetra A r x a b d a b),
    (by rw [tetra_swap12, tetra_swap03, tetra_swap01] :
      tetra A r w b b x a a = tetra A r x b a w a b), ← tri_rotate x a b, tri_swap b a x,
    ← tri_rotate x a b]
  ring

/-- The sum over the colours of the sides and the diagonal of the square. -/
theorem sum_square (a b : ℕ) :
    ∑ p ∈ range (r - 1) ×ˢ range (r - 1) ×ˢ range (r - 1),
      loop A p.1 * loop A p.2.1 * loop A p.2.2 *
        (tetra A r p.1 p.2.1 p.2.2 b b a * tetra A r p.1 p.2.1 p.2.2 a a b *
          tri A r p.1 p.2.1 p.2.2) ^ 2 *
        (tri A r a b p.1 ^ 2 * tri A r a b p.2.1 ^ 2 * (tri A r b b p.2.2 * tri A r a a p.2.2)) =
      ∑ x ∈ range (r - 1), if Admissible r x a b then (loop A x)⁻¹ else (0 : K) := by
  let F (x y : ℕ) : K := loop A x * loop A y * tri A r x a b ^ 3 * tri A r y a b ^ 3
  let u (x y h : ℕ) : K := loop A h * (tetra A r x a b h a b * tetra A r y a b h a b *
    (tri A r a b h * tri A r b a h))
  let v (x y w : ℕ) : K := loop A w * (tetra A r x b a w a b * tetra A r y b a w a b *
    (tri A r b b w * tri A r a a w))
  trans ∑ x ∈ range (r - 1), ∑ y ∈ range (r - 1), F x y *
    ((∑ h ∈ range (r - 1), u x y h) * (∑ d ∈ range (r - 1), u x y d) *
      ∑ w ∈ range (r - 1), v x y w)
  · have e (p : ℕ × ℕ × ℕ) : loop A p.1 * loop A p.2.1 * loop A p.2.2 *
        (tetra A r p.1 p.2.1 p.2.2 b b a * tetra A r p.1 p.2.1 p.2.2 a a b *
          tri A r p.1 p.2.1 p.2.2) ^ 2 *
        (tri A r a b p.1 ^ 2 * tri A r a b p.2.1 ^ 2 * (tri A r b b p.2.2 * tri A r a a p.2.2)) =
      ∑ x ∈ range (r - 1), ∑ y ∈ range (r - 1),
        F x y * (u x y p.1 * u x y p.2.1 * v x y p.2.2) := by
      rw [tetra_mul_tetra_mul_tri hq hr0, sq, sum_mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [F, u, v]
      rw [tri_swap b a p.1, tri_swap b a p.2.1]
      ring
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [sum_product, ← mul_sum, ← sum_mul]
  · refine sum_congr rfl fun x hx => ?_
    rw [sum_eq_single x]
    · by_cases h : Admissible r x a b
      · have hu := sum_tetra_sq hq hr0 h h.swap_right
        have hv := sum_tetra_sq hq hr0 h.swap_right h.swap_right
        have ht : tri A r x b a = tri A r x a b := by rw [tri_swap, tri_rotate]
        rw [ht] at hu hv
        rw [if_pos h]
        refine eq_inv_of_mul_eq_one_left ?_
        simp only [F, u, v, ← sq]
        set U := ∑ y ∈ range (r - 1), loop A y *
          (tetra A r x a b y a b ^ 2 * (tri A r a b y * tri A r b a y))
        set V := ∑ y ∈ range (r - 1), loop A y *
          (tetra A r x b a y a b ^ 2 * (tri A r b b y * tri A r a a y))
        linear_combination (loop A x * tri A r x a b ^ 2 * U * (loop A x * tri A r x a b ^ 2 * V) +
          loop A x * tri A r x a b ^ 2 * V) * hu + hv
      · rw [if_neg h]
        dsimp only [F]
        rw [show tri A r x a b = (0 : K) from if_neg h]
        ring
    · intro y _ hy
      rw [show ∑ h ∈ range (r - 1), u x y h = 0 from sum_tetra_mul_tetra hq hr0 hy.symm]
      ring
    · exact fun h => absurd hx h

/-- The sum over an even colour next to two even colours. -/
theorem sum_even_colour {x a : ℕ} (hx : x + 2 ≤ r) (ha : a + 2 ≤ r) :
    ∑ b ∈ range (r - 1), (if Even a ∧ Even b then
      loop A a * loop A b * (if Admissible r x a b then (loop A x)⁻¹ else 0) else 0) =
        if Even x ∧ Even a then loop A a ^ 2 else (0 : K) := by
  by_cases h : Even x ∧ Even a
  · have h0 := loop_ne_zero (K := K) hq hx
    rw [if_pos h]
    trans loop A a * (loop A x)⁻¹ * ∑ b ∈ range (r - 1), if Admissible r x a b then loop A b else 0
    · rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : Admissible r x a b
      · have hb' : Even b := (Nat.even_add.1 hb.2.2.2.2.2.2.1).1 (h.1.add h.2)
        rw [if_pos ⟨h.2, hb'⟩, if_pos hb, if_pos hb]
        ring
      · simp [hb]
    · rw [sum_loop hq hr0 hx ha]
      field_simp
  · rw [if_neg h]
    refine sum_eq_zero fun b _ => ?_
    by_cases hab : Even a ∧ Even b
    · rw [if_pos hab, if_neg fun hb => h ⟨?_, hab.1⟩, mul_zero]
      have h1 := hb.2.2.2.2.2.2.1
      rw [add_assoc, Nat.even_add] at h1
      exact h1.2 (hab.1.add hab.2)
    · rw [if_neg hab]

/-- The sum over the colours of the two edges that leave the square. -/
theorem sum_cone {n : ℕ} (hr : r = 2 * n + 1) :
    ∑ a ∈ range (r - 1), ∑ b ∈ range (r - 1), (if Even a ∧ Even b then loop A a * loop A b *
      ∑ x ∈ range (r - 1), (if Admissible r x a b then (loop A x)⁻¹ else 0) else 0) =
        n * ∑ d ∈ range n, loop A (2 * d) ^ 2 := by
  have even_sum (f : ℕ → K) :
      ∑ x ∈ range (r - 1), (if Even x then f x else 0) = ∑ d ∈ range n, f (2 * d) := by
    rw [hr, Nat.add_sub_cancel]
    clear hr
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, if_pos (even_two_mul n), if_neg (by simp), add_zero]
  trans ∑ a ∈ range (r - 1), ∑ x ∈ range (r - 1), if Even x ∧ Even a then loop A a ^ 2 else 0
  · refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.1 ha
    trans ∑ x ∈ range (r - 1), ∑ b ∈ range (r - 1), (if Even a ∧ Even b then
      loop A a * loop A b * (if Admissible r x a b then (loop A x)⁻¹ else 0) else 0)
    · rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [mul_sum]
      · rw [sum_const_zero]
    · refine sum_congr rfl fun x hx => ?_
      have hx := mem_range.1 hx
      exact sum_even_colour hq hr0 (by omega) (by omega)
  · rw [sum_comm]
    trans ∑ x ∈ range (r - 1), if Even x then ∑ d ∈ range n, loop A (2 * d) ^ 2 else 0
    · refine sum_congr rfl fun x _ => ?_
      rw [← even_sum fun a => loop A a ^ 2]
      split_ifs with h <;> simp [h]
    · rw [even_sum, sum_const, card_range, nsmul_eq_mul]

end Weights

/-- The sum of the squares of the odd quantum integers at a root of unity of odd order. -/
theorem sum_odd_qInt_sq {v : Kˣ} {n : ℕ} (hn : 1 ≤ n) (hv : IsPrimitiveRoot v (2 * n + 1)) :
    ((v : K) - (v⁻¹ : Kˣ)) ^ 2 * ∑ d ∈ range n, qInt v (((2 * d : ℕ) : ℤ) + 1) ^ 2 =
      -((2 * n + 1 : ℕ) : K) := by
  have hw : IsPrimitiveRoot ((v : K) ^ 2) (2 * n + 1) :=
    (hv.map_of_injective (f := Units.coeHom K) Units.val_injective).pow_of_coprime 2
      (Nat.coprime_two_left.2 (odd_two_mul_add_one n))
  have e : ∀ d ∈ range n, ((v : K) - (v⁻¹ : Kˣ)) ^ 2 * qInt v (((2 * d : ℕ) : ℤ) + 1) ^ 2 =
      ((v : K) ^ 2) ^ (2 * d + 1) + ((v : K) ^ 2) ^ (2 * (n - 1 - d) + 1 + 1) - 2 := by
    intro d hd
    have hd := mem_range.1 hd
    have h := sub_inv_mul_qInt v ((2 * d + 1 : ℕ) : ℤ)
    have h1 : v ^ (2 * d + 1) * v ^ (2 * (n - 1 - d) + 1 + 1) = 1 := by
      rw [← pow_add, show 2 * d + 1 + (2 * (n - 1 - d) + 1 + 1) = 2 * n + 1 by omega,
        hv.pow_eq_one]
    rw [zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_right h1, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Nat.cast_succ] at h
    have h2 : (v : K) ^ (2 * d + 1) * (v : K) ^ (2 * (n - 1 - d) + 1 + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, h1,
        Units.val_one]
    rw [← mul_pow, h, ← pow_mul, ← pow_mul]
    linear_combination -2 * h2
  have hg := hw.geom_sum_eq_zero (by omega)
  have split (f : ℕ → K) (m : ℕ) : ∑ x ∈ range (2 * m), f x =
      ∑ d ∈ range m, f (2 * d) + ∑ d ∈ range m, f (2 * (m - 1 - d) + 1) := by
    rw [sum_range_reflect fun d => f (2 * d + 1)]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      ring
  rw [sum_range_succ', split fun x => ((v : K) ^ 2) ^ (x + 1)] at hg
  rw [mul_sum, sum_congr rfl e, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  linear_combination hg

/-- The factor of a vertex. -/
theorem sum_even_loop_sq {n : ℕ} (hn : 1 ≤ n) (hA : IsPrimitiveRoot (A ^ 2) (2 * n + 1)) :
    (((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 * ∑ d ∈ range n, loop A (2 * d) ^ 2 =
      -((2 * n + 1 : ℕ) : K) := by
  rw [← sum_odd_qInt_sq hn hA]
  simp only [loop, (even_two_mul _).neg_one_pow, one_mul]

end TuraevViro.KleinBundle

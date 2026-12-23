/-
The span of the Jones polynomial against the numbers of circles of the two extreme states.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Reduced
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.LinkPoly.JonesBreadth
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.StateSum.Extreme

/-!
# The span of the Jones polynomial

With `A ^ (-2)` substituted for `t ^ (1 / 2)`, the Jones polynomial times `δ = -A ^ 2 - A ^ (-2)`
is the Kauffman bracket times a unit, and the powers of `A` in the bracket of a diagram with `n`
crossings lie between `-n - 2 s_B` and `n + 2 s_A`, with both ends attained for an adequate
diagram.  So twice the breadth of the Jones polynomial, plus `4`, is at most `2 n + 2 s_A + 2 s_B`,
with equality for an adequate diagram.

## Main results

* `LinkPoly.breadth_jones_add_two_le`: the breadth plus `2` is at most `n + s_A + s_B`.
* `LinkPoly.breadth_jones_add_two_eq_of_isAdequate`: equality for an adequate diagram.
-/

namespace LaurentPolynomial

/-- If all exponents of `f` lie in `[a, b]`, its breadth is at most `b - a`. -/
theorem breadth_le_of_supportedIn {f : ℤ[T;T⁻¹]} {a b : ℤ} {s : ℕ}
    (h : StateSum.SupportedIn f a b) (hs : breadth f = (s : WithBot ℕ)) : (s : ℤ) ≤ b - a := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp [breadth] at hs
  obtain ⟨r, t, hrt, hr, ht, -, hb⟩ := exists_extremes_breadth hf
  rw [hb] at hs
  have hs' : (t - r).toNat = s := by exact_mod_cast hs
  have h1 := h r hr
  have h2 := h t ht
  omega

/-- Substituting `T ^ (-2)` for the variable keeps a coefficient. -/
theorem coeff_eval₂_T_neg_two (f : ℤ[T;T⁻¹]) (n : ℤ) :
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f).coeff (-2 * n) = f.coeff n ∧
      (¬ 2 ∣ n → (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f).coeff n = 0) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    constructor
    · rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, hp.1, hq.1]
    · intro h
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.2 h, hq.2 h, add_zero]
  | C_mul_T k a =>
    have e : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (C a * T k : ℤ[T;T⁻¹]) =
        C a * T (-2 * k) := by
      rw [eval₂_C_mul_T]
      have hpow : (((isUnit_T (R := ℤ) (-2)).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2 * k) := by
        induction k using Int.induction_on with
        | zero => simp
        | succ i ih =>
          rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
          congr 1
          ring
        | pred i ih =>
          rw [zpow_sub_one, Units.val_mul, ih]
          have : (((isUnit_T (R := ℤ) (-2)).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := by
            rw [Units.inv_eq_of_mul_eq_one_right]
            rw [IsUnit.unit_spec, ← T_add]
            simp
          rw [this, ← T_add]
          congr 1
          ring
      rw [hpow, eq_intCast, ← eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) a]
    rw [e, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    constructor
    · by_cases hk : k = n
      · simp [hk]
      · rw [if_neg hk, if_neg fun h : -2 * k = -2 * n => hk (by omega)]
    · intro h
      rw [if_neg fun hk : -2 * k = n => h ⟨-k, by omega⟩]

/-- Substituting `T ^ (-2)` for the variable doubles the breadth. -/
theorem breadth_eval₂_T_neg_two {f : ℤ[T;T⁻¹]} {s : ℕ} (hs : breadth f = (s : WithBot ℕ)) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f ≠ 0 ∧
      breadth (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f) =
        ((2 * s : ℕ) : WithBot ℕ) := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp [breadth] at hs
  obtain ⟨r, t, hrt, hr, ht, h, hb⟩ := exists_extremes_breadth hf
  rw [hb] at hs
  have hs' : (t - r).toNat = s := by exact_mod_cast hs
  set g := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f
  have hgr : g.coeff (-2 * r) ≠ 0 := by rwa [(coeff_eval₂_T_neg_two f r).1]
  have hgt : g.coeff (-2 * t) ≠ 0 := by rwa [(coeff_eval₂_T_neg_two f t).1]
  refine ⟨fun h0 => hgr (by rw [h0]; rfl), ?_⟩
  rw [breadth_eq_of_extremes hgt hgr fun n hn => ?_]
  · congr 1
    omega
  · by_cases hn2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn2
      have hm : g.coeff (-2 * -m) ≠ 0 := by simpa using hn
      rw [(coeff_eval₂_T_neg_two f (-m)).1] at hm
      have := h (-m) hm
      omega
    · exact absurd ((coeff_eval₂_T_neg_two f n).2 hn2) hn

end LaurentPolynomial

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The loop value `-A ^ 2 - A ^ (-2)` is not zero and has breadth `4`. -/
theorem breadth_loopValue :
    (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 ∧
      breadth (-T 2 - T (-2) : ℤ[T;T⁻¹]) = ((4 : ℕ) : WithBot ℕ) := by
  have h2 : (-T 2 - T (-2) : ℤ[T;T⁻¹]).coeff 2 ≠ 0 := by
    simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, T_apply]
  have h2' : (-T 2 - T (-2) : ℤ[T;T⁻¹]).coeff (-2) ≠ 0 := by
    simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, T_apply]
  refine ⟨fun h0 => h2 (by rw [h0]; rfl), ?_⟩
  rw [breadth_eq_of_extremes h2' h2 fun n hn => ?_]
  · rfl
  · by_contra hcon
    refine hn ?_
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, Finsupp.coe_sub,
      Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, T_apply]
    rw [if_neg (by omega), if_neg (by omega)]
    simp

/-- Twice the breadth of the Jones polynomial plus `4` is the breadth of the Kauffman bracket. -/
theorem breadth_kauffmanBracket_eq (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) {s : ℕ}
    (hs : (jones D o).breadth = (s : WithBot ℕ)) :
    (kauffmanBracket D).breadth = ((2 * s + 4 : ℕ) : WithBot ℕ) := by
  have key := delta_mul_eval₂_jonesSum D o h
  obtain ⟨hne, hb⟩ := breadth_eval₂_T_neg_two hs
  have hu : IsUnit ((-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) : ℤ[T;T⁻¹]) :=
    (isUnit_one.neg.pow _).mul (isUnit_T _)
  rw [← breadth_congr_of_associated (associated_unit_mul_left _ _ hu), ← key]
  show breadth ((-T 2 - T (-2)) *
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o)) = _
  rw [breadth_mul breadth_loopValue.1 hne, breadth_loopValue.2, hb, ← Nat.cast_add, add_comm]

/-- **The bound on the span.**  The breadth of the Jones polynomial of a diagram with `n`
crossings is at most `n + s_A + s_B - 2`. -/
theorem breadth_jones_add_two_le (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) {s : ℕ}
    (hs : (jones D o).breadth = (s : WithBot ℕ)) :
    s + 2 ≤ D.numCrossings + D.numCircles (fun _ => false) + D.numCircles (fun _ => true) := by
  have hb := breadth_kauffmanBracket_eq D o h hs
  rw [kauffmanBracket_eq_stateSum] at hb
  have := breadth_le_of_supportedIn (StateSum.stateSum_supportedIn D.lipschitz_numCircles) hb
  simp only [stateOf_empty, stateOf_univ, Fintype.card_fin] at this
  omega

/-- **Equality for adequate diagrams.**  The breadth of the Jones polynomial of an adequate
diagram with `n` crossings is `n + s_A + s_B - 2`. -/
theorem breadth_jones_add_two_eq_of_isAdequate (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (ha : D.IsAdequate) {s : ℕ}
    (hs : (jones D o).breadth = (s : WithBot ℕ)) :
    s + 2 = D.numCrossings + D.numCircles (fun _ => false) + D.numCircles (fun _ => true) := by
  have hA : ∀ x : D.Crossing, D.numCircles (stateOf D {x}) < D.numCircles (stateOf D ∅) := by
    intro x
    have e : stateOf D {x} = Function.update (fun _ => false) x true := by
      funext c
      by_cases hc : c = x <;> simp [stateOf, hc]
    have := (D.isAAdequate_iff_numCircles.1 ha.1) x
    rw [e, stateOf_empty]
    omega
  have hB : ∀ x : D.Crossing, D.numCircles (stateOf D (Finset.univ.erase x)) <
      D.numCircles (stateOf D Finset.univ) := by
    intro x
    have e : stateOf D (Finset.univ.erase x) = Function.update (fun _ => true) x false := by
      funext c
      by_cases hc : c = x <;> simp [stateOf, hc]
    have := (D.isBAdequate_iff_numCircles.1 ha.2) x
    rw [e, stateOf_univ]
    omega
  obtain ⟨h1, h2, h3⟩ := StateSum.extremes_stateSum D.lipschitz_numCircles hA hB
  have hb := breadth_kauffmanBracket_eq D o h hs
  rw [kauffmanBracket_eq_stateSum, breadth_eq_of_extremes h1 h2 h3] at hb
  have hb' := Nat.cast_inj.1 hb
  simp only [stateOf_empty, stateOf_univ, Fintype.card_fin] at hb'
  omega

/-- A non-zero Jones polynomial has a natural number as its breadth. -/
theorem exists_breadth_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    ∃ s : ℕ, (jones D o).breadth = (s : WithBot ℕ) := by
  obtain ⟨r, t, -, -, -, -, hb⟩ := exists_extremes_breadth (jones_ne_zero_of_nonempty D o h)
  exact ⟨_, hb⟩

end LinkPoly

namespace Diagram.PD

/-- A connected diagram has a crossing or a loop. -/
theorem IsConnected.crossing_or_loop {D : PD} (h : D.IsConnected) :
    0 < D.numCrossings ∨ 0 < D.loops := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inr (by omega)
  · obtain ⟨c⟩ := h.nonempty
    exact Or.inl (by have := c.isLt; omega)

end Diagram.PD

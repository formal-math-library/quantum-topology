import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.IsingPoint
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnderPairing

/-!
# Cables with evenly many parallels at a primitive sixteenth root

Where `a ^ 8 = -1` a circle squares to two, and a crossing weighs a potential modulo two by a
power of `i`. A block of four crossings of two pairs of parallels weighs it by the sign of the
product of the changes along the two pairs, so the bracket of a cable with evenly many parallels
on each component is the quadratic Gauss sum modulo two of the linking matrix.

## Main results

* `Canon.LinkDiagram.bracketEval_cable_two_mul_of_pow_eight`
* `Canon.LinkDiagram.bracketEval_cable_two_mul_eq_two_pow`
* `Canon.LinkDiagram.bracketEval_cable_two`
-/

noncomputable section

open Finset Module

namespace Canon

/-- Where `a ^ 8 = -1` the square of a circle is `2`. -/
theorem bracketEval_circleValue_sq_of_pow_eight {a : ℂˣ} (ha : (a : ℂ) ^ 8 = -1) :
    bracketEval a circleValue ^ 2 = 2 := by
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  rw [bracketEval_circleValue]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  linear_combination ha

/-- The Fourier expansion of the character of a product modulo two. -/
theorem stdAddChar_two_mul {s : ZMod 2} (hs : s = 1) (a b : ZMod 2) :
    ZMod.stdAddChar (a * b) = ((2 : ℕ) : ℂ)⁻¹ * ∑ w : ZMod 2 × ZMod 2,
      ZMod.stdAddChar (s * w.1 * w.2 + w.1 * a + w.2 * b) := by
  subst hs
  have h0 : ZMod.stdAddChar (0 : ZMod 2) = (1 : ℂ) := AddChar.map_zero_eq_one _
  have h1 : ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
    have h := AddChar.sum_mulShift (1 : ZMod 2) (ZMod.isPrimitive_stdAddChar 2)
    simp only [show (univ : Finset (ZMod 2)) = {0, 1} from rfl] at h
    simp [h0] at h
    linear_combination h
  rw [Fintype.sum_prod_type, show (univ : Finset (ZMod 2)) = {0, 1} from rfl]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  all_goals
    simp [h0, h1, show (1 : ZMod 2) + 1 = 0 from rfl, show (0 : ZMod 2) ≠ 1 by decide]
  all_goals norm_num

namespace LinkDiagram

open UnorientedDiagram

variable {D : LinkDiagram} (h : D.Component → ℕ) {a : ℂˣ}

/-- The unit at a crossing of the cable, by the difference of potentials and the shading. -/
def isingWeight (a : ℂˣ) (sh : Bool) (t : ZMod 2) : ℂ :=
  (a : ℂ) * Shading.joinWeight (bracketEval a circleValue) 0 sh t +
    (a : ℂ)⁻¹ * Shading.joinWeight (bracketEval a circleValue) 1 sh t

/-- The four weights at a crossing. -/
theorem isingWeight_values :
    isingWeight a true 0 = -(a : ℂ) ^ 3 ∧ isingWeight a true 1 = (a : ℂ)⁻¹ ∧
      isingWeight a false 0 = -((a : ℂ)⁻¹) ^ 3 ∧ isingWeight a false 1 = (a : ℂ) := by
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have hd : bracketEval a circleValue = -(a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹ := by
    rw [bracketEval_circleValue]; simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [isingWeight, Shading.joinWeight, hd, hne] <;> field_simp <;> ring

/-- The weights of the four crossings of a block multiply to a sign. -/
theorem prod_isingWeight_block (ha : (a : ℂ) ^ 8 = -1) (A B C E : ZMod 2) :
    isingWeight a false (A + B) * isingWeight a true (B + E) *
        (isingWeight a true (A + C) * isingWeight a false (C + E)) =
      if (A + E) * (B + C) = 0 then 1 else -1 := by
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  obtain ⟨h1, h2, h3, h4⟩ := isingWeight_values (a := a)
  obtain rfl | rfl : A = 0 ∨ A = 1 := by revert A; decide
  all_goals obtain rfl | rfl : B = 0 ∨ B = 1 := by revert B; decide
  all_goals obtain rfl | rfl : C = 0 ∨ C = 1 := by revert C; decide
  all_goals obtain rfl | rfl : E = 0 ∨ E = 1 := by revert E; decide
  all_goals
    simp [h1, h2, h3, h4, show (1 : ZMod 2) + 1 = 0 from rfl,
      show (1 : ZMod 2) ≠ 0 by decide]
  all_goals field_simp
  all_goals grind

/-- The weights of a potential of the even cable. -/
theorem prod_isingWeight_bandPotential (ha : (a : ℂ) ^ 8 = -1) (hD : D.IsPlanar)
    (hh : ∀ i, 0 < h i) (z : D.CableVisit h → ZMod 2) :
    ∏ x, isingWeight a ((evenShading h).shaded (x, 0))
        ((bandPotentialEquiv h hD hh z).1 (x, 0) - (bandPotentialEquiv h hD hh z).1 (x, 2)) =
      ∏ e : D.CableCrossing h, ZMod.stdAddChar
        (visitStep h z (D.cableVisitEquiv h (e, false)) *
          visitStep h z (D.cableVisitEquiv h (e, true))) := by
  let f : Fin D.numCrossings × ℕ × ℕ → ℂ := fun P =>
    isingWeight a (decide (Odd (P.2.1 + P.2.2))) (gridStep h z P)
  rw [prod_congr rfl fun x _ => show _ = f (D.cornerPoint (evenCopies h) (x, 0)) from ?_,
    prod_cable_evenCopies h f]
  · refine prod_congr rfl fun e _ => ?_
    obtain ⟨hlo, hhi⟩ := visitStep_eq_bandValue h z e
    have hsign : (D.sign e.1 : ZMod 2) = 1 := by unfold sign; split_ifs <;> rfl
    have h0 : ∀ X Y : ℕ, ¬ Odd (X + Y) → bandValue h z (e.1, X, Y) = 0 := fun X Y hXY =>
      bandValue_eq_zero h z hXY
    have he : ∀ X Y m n : ℕ, Odd (2 * m + X + (2 * n + Y)) ↔ Odd (X + Y) := fun X Y m n => by
      simp only [Nat.odd_iff]; omega
    rw [hlo, hhi, hsign, one_mul]
    simp only [prod_range_succ, prod_range_zero, one_mul, f, gridStep, he]
    norm_num [add_assoc, show ∀ u : ZMod 2, -u = u by decide,
      show ∀ u v : ZMod 2, u - v = u + v by decide]
    set m : ℕ := (e.2.1 : ℕ)
    set n : ℕ := (D.crossingOrder e.1 false e.2.2 : ℕ)
    rw [h0 (2 * m) (2 * n), h0 (2 * m + 2) (2 * n), h0 (2 * m + 1) (2 * n + 1),
      h0 (2 * m) (2 * n + 2), h0 (2 * m + 2) (2 * n + 2)] <;>
      try (simp only [Nat.odd_iff]; omega)
    simp only [zero_add, add_zero]
    rw [prod_isingWeight_block ha]
    generalize bandValue h z (e.1, 2 * m + 1, 2 * n) = A
    generalize bandValue h z (e.1, 2 * m, 2 * n + 1) = B
    generalize bandValue h z (e.1, 2 * m + 2, 2 * n + 1) = C
    generalize bandValue h z (e.1, 2 * m + 1, 2 * n + 2) = E
    rw [show (E + A) * (C + B) = (A + E) * (B + C) by ring]
    obtain hu | hu : (A + E) * (B + C) = 0 ∨ (A + E) * (B + C) = 1 := by
      generalize (A + E) * (B + C) = u; revert u; decide
    · rw [if_pos hu, hu, AddChar.map_zero_eq_one]
    · rw [if_neg (by rw [hu]; decide), hu]
      have hz := AddChar.sum_mulShift (1 : ZMod 2) (ZMod.isPrimitive_stdAddChar 2)
      simp only [show (univ : Finset (ZMod 2)) = {0, 1} from rfl] at hz
      simp at hz
      linear_combination -hz
  · obtain ⟨⟨c, k, b⟩, rfl⟩ := (D.cableNumbering (evenCopies h)).surjective x
    simp only [f, gridStep, shaded_parityShading]
    change isingWeight a (decide _)
      (bandValue h z _ + bandValue h z _ - (bandValue h z _ + bandValue h z _)) = _
    rw [UnorientedDiagram.turn, UnorientedDiagram.turn]
    simp only [show ((0 : Fin 4) + 1) = 1 from rfl, show ((2 : Fin 4) + 1) = 3 from rfl]
    erw [cornerPoint_numbering, cornerPoint_numbering, cornerPoint_numbering, cornerPoint_numbering]
    simp

/-- Where `a ^ 8 = -1` the bracket of a cable with evenly many parallels on every component is the
sum of the signs of the crossings between the marked pairs. -/
theorem bracketEval_cable_two_mul_of_pow_eight (ha : (a : ℂ) ^ 8 = -1) (hD : D.IsPlanar)
    (hh : ∀ i, 0 < h i) :
    bracketEval a (D.cable fun i => 2 * h i).kauffmanBracket =
      ∑ y : (Σ i, Fin (h i)) → ZMod 2, ZMod.stdAddChar (∑ c, (D.sign c : ZMod 2) *
        (∑ k, y ⟨D.componentAt (c, false), k⟩) * ∑ k, y ⟨D.componentAt (c, true), k⟩) := by
  classical
  set N := Fintype.card (D.CableCrossing h)
  set Z := Fintype.card {q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1}
  have hP : (D.cable (evenCopies h)).IsPlanar := isPlanar_cable hD (two_mul_apply_pos h hh)
  have hV : Fintype.card (D.CableVisit h) = 2 * N := by
    rw [← Fintype.card_congr (D.cableVisitEquiv h), Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hpot : finrank (ZMod 2) ((evenShading h).potentials (ZMod 2)) = 2 * N := by
    refine Nat.pow_right_injective (le_refl 2) ?_
    have := Nat.card_congr (bandPotentialEquiv (F := ZMod 2) h hD hh)
    rw [Nat.card_fun, Nat.card_zmod, Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := (evenShading h).potentials (ZMod 2)), Nat.card_zmod, Nat.card_eq_fintype_card,
      hV] at this
    exact this.symm
  have hfree : (D.cable (evenCopies h)).numFreeCircles = 2 * Z := numFreeCircles_evenCopies h hh
  have hδ := bracketEval_circleValue_sq_of_pow_eight ha
  have key := (evenShading h).pow_mul_bracketEval_eq_sum hδ hP
  rw [hpot, hfree, pow_mul, pow_mul, hδ, ← (bandPotentialEquiv h hD hh).sum_comp] at key
  have hsum := sum_prod_visitStep (p := 2) h hh (fun _ x y => ZMod.stdAddChar (x * y))
    fun c x y => stdAddChar_two_mul (by unfold sign; split_ifs <;> rfl) x y
  simp only [Nat.cast_ofNat] at hsum
  refine mul_left_cancel₀ (pow_ne_zero N (two_ne_zero (α := ℂ))) (key.trans ?_)
  refine Eq.trans ?_ hsum
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← prod_isingWeight_bandPotential h ha hD hh z]
  rfl

omit h in
/-- The quadratic form modulo two of a linking matrix with even diagonal vanishes. -/
theorem sum_sign_mul_mul_eq_zero (hD : D.IsPlanar) (hev : ∀ x, Even (D.underMatrix x x))
    (Y : D.Component → ZMod 2) :
    ∑ c, (D.sign c : ZMod 2) * Y (D.componentAt (c, false)) * Y (D.componentAt (c, true)) = 0 := by
  classical
  have he : ∀ c, (D.sign c : ZMod 2) * Y (D.componentAt (c, false)) * Y (D.componentAt (c, true)) =
      ∑ p : D.Component × D.Component, ((if D.componentAt (c, false) = p.1 ∧
        D.componentAt (c, true) = p.2 then D.sign c else 0 : ℤ) : ZMod 2) * Y p.1 * Y p.2 :=
    fun c => by
      rw [Fintype.sum_eq_single (D.componentAt (c, false), D.componentAt (c, true)) fun p hp => ?_]
      · simp
      · rw [if_neg fun h => hp (Prod.ext h.1.symm h.2.symm)]; simp
  simp only [he]
  rw [sum_comm]
  simp only [← sum_mul, ← Int.cast_sum]
  refine sum_ninvolution (fun p => (p.2, p.1)) ?_ ?_ (fun _ => mem_univ _) fun _ => rfl
  · intro p
    change (D.underMatrix p.1 p.2 : ZMod 2) * Y p.1 * Y p.2 +
      (D.underMatrix p.2 p.1 : ZMod 2) * Y p.2 * Y p.1 = 0
    rw [(underMatrix_isSymm hD).apply p.1 p.2, mul_right_comm]
    exact CharTwo.add_self_eq_zero _
  · intro p hp hpp
    rw [Prod.ext_iff] at hpp
    refine hp ?_
    change (D.underMatrix p.1 p.2 : ZMod 2) * Y p.1 * Y p.2 = 0
    rw [← hpp.1, ((ZMod.intCast_eq_zero_iff_even).2 (hev p.2)), zero_mul, zero_mul]

/-- Where `a ^ 8 = -1` each of the `∑ i, h i` pairs of parallels of a diagram whose linking
matrix has an even diagonal doubles the bracket. -/
theorem bracketEval_cable_two_mul_eq_two_pow (ha : (a : ℂ) ^ 8 = -1) (hD : D.IsPlanar)
    (hh : ∀ i, 0 < h i) (hev : ∀ x, Even (D.underMatrix x x)) :
    bracketEval a (D.cable fun i => 2 * h i).kauffmanBracket = 2 ^ ∑ i, h i := by
  rw [bracketEval_cable_two_mul_of_pow_eight h ha hD hh]
  refine (sum_congr rfl fun y _ => ?_ : _ = ∑ _y : (Σ i, Fin (h i)) → ZMod 2, (1 : ℂ)).trans ?_
  · rw [sum_sign_mul_mul_eq_zero hD hev fun i => ∑ k, y ⟨i, k⟩, AddChar.map_zero_eq_one]
  · simp

omit h in
/-- Where `a ^ 8 = -1` the bracket of the doubled diagram is `2 ^ n` for a linking matrix with
even diagonal, `n` the number of components. -/
theorem bracketEval_cable_two (ha : (a : ℂ) ^ 8 = -1) (hD : D.IsPlanar)
    (hev : ∀ x, Even (D.underMatrix x x)) :
    bracketEval a (D.cable fun _ => 2).kauffmanBracket = 2 ^ Fintype.card D.Component := by
  simpa using bracketEval_cable_two_mul_eq_two_pow (fun _ => 1) ha hD (fun _ => one_pos) hev

end LinkDiagram

end Canon

end

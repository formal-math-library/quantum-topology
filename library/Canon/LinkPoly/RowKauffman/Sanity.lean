/-
Tests of the Kauffman polynomial of row diagrams.
-/
import Canon.LinkPoly.RowKauffman
import Canon.Diagram.Sliced.Sanity
import Canon.Knot.KauffmanPolynomial.Sanity
import Canon.Lemmas.LinkPoly.RowKauffmanWitness

/-!
# Tests of the Kauffman polynomial of row diagrams

* Closed row diagrams: the circle, the curls, the Hopf link and the trefoil drawn with one piece
  in each row; words that are not closed row diagrams; every row is a crossing, a maximum or a
  minimum between vertical strands, and the first row is a single maximum.
* Kauffman's invariant of regular isotopy on row diagrams: the value `1` on the circle, the
  factors `a` and `a⁻¹` of the curls, a maximum and a minimum that cancel, the relation at a
  crossing of the curl and of the Hopf link with the four words written out in rows, the second
  Reidemeister move, and the values on two circles and on the Hopf link.
* The polynomial: the value `1` on the circle and on both curls, the two orientations of the
  Hopf link, where the writhe enters, and the right-handed trefoil, whose value is the Kauffman
  polynomial of the right-handed trefoil knot.
* Existence and uniqueness: the functions exist exactly when `a + a⁻¹` is a multiple
  `z (δ + 1)` of `z`, in particular over the Laurent polynomials in `a` and `z`, and for regular
  `z` their values on the closed row diagrams with a component are determined.
* On the code of a row diagram the polynomial is the Kauffman polynomial of oriented codes
  (`LinkPoly.IsKauffmanF`).
* Things that are not the polynomial: Kauffman's invariant of regular isotopy itself, without
  the power of `a`, and the zero function.
* The value on a word with a row of vertical strands only, which is not a closed row diagram, is
  not constrained.
-/

namespace LinkPoly

namespace RowKauffmanSanity

open Diagram Diagram.Sliced RowKauffmanWitness LaurentPolynomial

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-! ### Closed row diagrams -/

/-- The circle, two nested circles, the circle with a curl of either sign or with two more
bends, the Hopf link as the closure of a braid on two strands with the two diagrams that arise
at its first crossing, and the word without rows are closed row diagrams. -/
theorem isClosedRowDiagram_examples :
    IsClosedRowDiagram circle ∧ IsClosedRowDiagram nested ∧ IsClosedRowDiagram curlPos ∧
      IsClosedRowDiagram curlNeg ∧ IsClosedRowDiagram capCup ∧ IsClosedRowDiagram zigzag ∧
      IsClosedRowDiagram hopf ∧ IsClosedRowDiagram hopfMinus ∧ IsClosedRowDiagram hopfInf ∧
      IsClosedRowDiagram [] := by
  decide

/-- The closures of the braids `σ₁³` on two strands and `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` on three strands,
diagrams of the trefoil and of the figure-eight knot, are closed row diagrams. -/
theorem isClosedRowDiagram_trefoil :
    IsClosedRowDiagram Sliced.Example.trefoil ∧ IsClosedRowDiagram Sliced.Example.figureEight := by
  decide

/-- Words that are not closed row diagrams: a sliced link diagram with two maxima in its first
row and two minima in its last row; a single maximum, whose ends are left open at the bottom; a
minimum above a maximum, with open ends at the top and at the bottom; and a circle with a row of
vertical strands only. -/
theorem not_isClosedRowDiagram :
    IsSliced [[.max, .max], [.id, .crossPos, .id], [.min, .min]] 0 0 ∧
      ¬ IsClosedRowDiagram [[.max, .max], [.id, .crossPos, .id], [.min, .min]] ∧
      ¬ IsClosedRowDiagram [[.max]] ∧ ¬ IsClosedRowDiagram [[.min], [.max]] ∧
      ¬ IsClosedRowDiagram [[.max], [.id, .id], [.min]] := by
  decide

/-- A row has exactly one piece other than a vertical strand exactly when it is one crossing,
maximum or minimum with vertical strands on its left and on its right. -/
theorem countP_ne_id_eq_one_iff (s : List Elementary) :
    s.countP (fun e => e ≠ Elementary.id) = 1 ↔
      ∃ (l r : ℕ) (e : Elementary), e ≠ Elementary.id ∧
        s = List.replicate l Elementary.id ++ e :: List.replicate r Elementary.id := by
  induction s with
  | nil =>
    constructor
    · intro h
      simp at h
    · rintro ⟨l, r, e, -, h⟩
      simp at h
  | cons x s ih =>
    by_cases hx : x = Elementary.id
    · subst hx
      rw [List.countP_cons_of_neg (by simp), ih]
      constructor
      · rintro ⟨l, r, e, he, rfl⟩
        exact ⟨l + 1, r, e, he, by rw [List.replicate_succ, List.cons_append]⟩
      · rintro ⟨l, r, e, he, h⟩
        cases l with
        | zero =>
          rw [List.replicate_zero, List.nil_append, List.cons.injEq] at h
          exact absurd h.1.symm he
        | succ l =>
          rw [List.replicate_succ, List.cons_append, List.cons.injEq] at h
          exact ⟨l, r, e, he, h.2⟩
    · rw [List.countP_cons_of_pos (by simpa using hx)]
      constructor
      · intro h
        have h0 : s.countP (fun e => e ≠ Elementary.id) = 0 := by omega
        rw [List.countP_eq_zero] at h0
        refine ⟨0, s.length, x, hx, ?_⟩
        rw [List.replicate_zero, List.nil_append, List.cons.injEq]
        exact ⟨rfl, List.eq_replicate_of_mem fun y hy => by simpa using h0 y hy⟩
      · rintro ⟨l, r, e, he, h⟩
        cases l with
        | zero =>
          rw [List.replicate_zero, List.nil_append, List.cons.injEq] at h
          rw [h.2, List.countP_replicate]
          simp
        | succ l =>
          rw [List.replicate_succ, List.cons_append, List.cons.injEq] at h
          exact absurd h.1 hx

/-- The rows of a closed row diagram in the form of the source: a word is a closed row diagram
exactly when it is a sliced link diagram each of whose rows consists of one crossing, maximum or
minimum and of vertical strands on its left and on its right. -/
theorem isClosedRowDiagram_iff (w : List (List Elementary)) :
    IsClosedRowDiagram w ↔ IsSliced w 0 0 ∧ ∀ s ∈ w, ∃ (l r : ℕ) (e : Elementary),
      e ≠ Elementary.id ∧
        s = List.replicate l Elementary.id ++ e :: List.replicate r Elementary.id :=
  and_congr_right fun _ => forall₂_congr fun s _ => countP_ne_id_eq_one_iff s

/-- The first row of a closed row diagram is a single maximum: no strand ends at its top. -/
theorem head_eq_of_isClosedRowDiagram {s : List Elementary} {w : List (List Elementary)}
    (h : IsClosedRowDiagram (s :: w)) : s = [Elementary.max] := by
  obtain ⟨l, r, e, he, rfl⟩ := (countP_ne_id_eq_one_iff s).1 (h.2 s List.mem_cons_self)
  have h0 : simpleEnds (List.replicate l Elementary.id ++ e :: List.replicate r Elementary.id)
      true = 0 := h.1.1
  have hid : Elementary.id.ends true = 1 := rfl
  simp only [simpleEnds, List.map_append, List.map_cons, List.map_replicate, List.sum_append,
    List.sum_cons, List.sum_replicate, hid, smul_eq_mul, mul_one] at h0
  obtain rfl : l = 0 := by omega
  obtain rfl : r = 0 := by omega
  have he0 : e.ends true = 0 := by omega
  cases e
  · exact absurd rfl he
  · exact absurd he0 (by decide)
  · exact absurd he0 (by decide)
  · rfl
  · exact absurd he0 (by decide)

/-! ### Kauffman's invariant of regular isotopy on row diagrams -/

/-- The values of Kauffman's invariant of regular isotopy on the row diagrams of
`LinkPoly.RowKauffmanWitness`. -/
theorem lambda_values {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ circle = 1 ∧ Λ curlPos = a ∧ Λ curlNeg = ((a⁻¹ : Rˣ) : R) ∧ Λ capCup = 1 ∧ Λ zigzag = 1 ∧
      Λ curlPos + Λ curlNeg = z * (Λ nested + Λ capCup) ∧
      Λ hopf + Λ hopfMinus = z * (Λ curlPos + Λ hopfInf) ∧
      Λ hopfMinus = Λ nested ∧ Λ hopfInf = ((a⁻¹ : Rˣ) : R) := by
  obtain ⟨Λ₀, h₀, hΛ⟩ := h
  rw [hΛ circle (by decide), hΛ curlPos (by decide), hΛ curlNeg (by decide),
    hΛ capCup (by decide), hΛ zigzag (by decide), hΛ nested (by decide), hΛ hopf (by decide),
    hΛ hopfMinus (by decide), hΛ hopfInf (by decide)]
  exact RowKauffmanWitness.lambda_values h₀

/-- Normalisation: the invariant is `1` on the circle made of a maximum row above a minimum
row. -/
theorem lambda_circle {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ [[.max], [.min]] = 1 :=
  (lambda_values h).1

/-- Curls: the circle with a curl whose crossing is `crossPos` has the value `a`, and with
`crossNeg` the value `a⁻¹`. -/
theorem lambda_curl {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] = a ∧
      Λ [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.id, .min, .id], [.min]] =
        ((a⁻¹ : Rˣ) : R) :=
  ⟨(lambda_values h).2.1, (lambda_values h).2.2.1⟩

/-- A minimum and a maximum that cancel do not change the value: the circle with a minimum row
above a maximum row in the middle, and the circle with a maximum next to a minimum, have the
value `1` of the circle. -/
theorem lambda_cancel {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ [[.max], [.id, .max, .id], [.min, .id, .id], [.max, .id, .id], [.id, .min, .id], [.min]] =
        1 ∧
      Λ [[.max], [.id, .id, .max], [.id, .min, .id], [.min]] = 1 :=
  ⟨(lambda_values h).2.2.2.1, (lambda_values h).2.2.2.2.1⟩

/-- The four words of the relation, in the form of the source: between the rows `u` above and
the rows `v` below, the row with a crossing `crossPos` (`D₊`), the same row with `crossNeg`
(`D₋`), no row (`D₀`), and a minimum row above a maximum row at the place of the crossing
(`D∞`).  The words `curlPos`, `curlNeg`, `nested`, `capCup` are of this form, and so are `hopf`,
`hopfMinus`, `curlPos`, `hopfInf`. -/
theorem skein_rows :
    (∃ (u v : List (List Elementary)) (l r : List Elementary),
      curlPos = u ++ (l ++ .crossPos :: r) :: v ∧ curlNeg = u ++ (l ++ .crossNeg :: r) :: v ∧
        nested = u ++ v ∧ capCup = u ++ (l ++ .min :: r) :: (l ++ .max :: r) :: v) ∧
      ∃ (u v : List (List Elementary)) (l r : List Elementary),
        hopf = u ++ (l ++ .crossPos :: r) :: v ∧ hopfMinus = u ++ (l ++ .crossNeg :: r) :: v ∧
          curlPos = u ++ v ∧ hopfInf = u ++ (l ++ .min :: r) :: (l ++ .max :: r) :: v :=
  ⟨⟨[[.max], [.id, .max, .id]], [[.id, .min, .id], [.min]], [], [.id, .id], rfl, rfl, rfl, rfl⟩,
    [[.max], [.id, .max, .id]], [[.crossPos, .id, .id], [.id, .min, .id], [.min]], [],
    [.id, .id], rfl, rfl, rfl, rfl⟩

/-- The relation `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))` at the crossing of the curl and at the
first crossing of the Hopf link diagram, for the words of `skein_rows`. -/
theorem lambda_skein {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ curlPos + Λ curlNeg = z * (Λ nested + Λ capCup) ∧
      Λ hopf + Λ hopfMinus = z * (Λ curlPos + Λ hopfInf) :=
  ⟨(lambda_values h).2.2.2.2.2.1, (lambda_values h).2.2.2.2.2.2.1⟩

/-- The second Reidemeister move: two strands that cross twice, with opposite crossings, can be
pulled apart. -/
theorem lambda_reidemeisterTwo {Λ : List (List Elementary) → R}
    (h : IsRowKauffmanLambda a z Λ) :
    Λ [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.crossPos, .id, .id], [.id, .min, .id],
        [.min]] =
      Λ [[.max], [.id, .max, .id], [.id, .min, .id], [.min]] :=
  (lambda_values h).2.2.2.2.2.2.2.1

/-- The value on two circles is `(a + a⁻¹) / z - 1`; the equation is multiplied through by
`z`. -/
theorem lambda_nested {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    z * Λ nested = (a : R) + ((a⁻¹ : Rˣ) : R) - z := by
  obtain ⟨-, h1, h2, h3, -, h5, -⟩ := lambda_values h
  rw [h1, h2, h3] at h5
  linear_combination -h5

/-- The value on the Hopf link diagram: `Λ(Hopf) + Λ(two circles) = z (a + a⁻¹)`. -/
theorem lambda_hopf {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ hopf + Λ nested = z * ((a : R) + ((a⁻¹ : Rˣ) : R)) := by
  obtain ⟨-, h1, -, -, -, -, h6, h7, h8⟩ := lambda_values h
  rw [h1, h7, h8] at h6
  exact h6

/-- The value on the closure of three crossings `crossPos` of two strands, a diagram of the
right-handed trefoil: `(a + a⁻¹) z ^ 2 + (1 + a⁻¹ ^ 2) z - a⁻¹ - 2 a`. -/
theorem lambda_trefoil {Λ : List (List Elementary) → R} (h : IsRowKauffmanLambda a z Λ) :
    Λ Sliced.Example.trefoil = ((a : R) + ((a⁻¹ : Rˣ) : R)) * z ^ 2 +
      (1 + ((a⁻¹ : Rˣ) : R) ^ 2) * z - ((a⁻¹ : Rˣ) : R) - 2 * (a : R) := by
  obtain ⟨Λ₀, h₀, hΛ⟩ := h
  rw [hΛ _ isClosedRowDiagram_trefoil.1, Sliced.toPD_trefoil]
  exact KauffmanSanity.lambda_trefoilRight h₀

/-- A function on codes with the rules of Kauffman's invariant of regular isotopy gives, on the
codes of the words, Kauffman's invariant of regular isotopy of row diagrams. -/
theorem isRowKauffmanLambda_comp_toPD {Λ₀ : PD → R} (h₀ : IsKauffmanLambda a z Λ₀) :
    IsRowKauffmanLambda a z fun D => Λ₀ (toPD D) :=
  ⟨Λ₀, h₀, fun _ _ => rfl⟩

/-- Existence: Kauffman's invariant of regular isotopy of row diagrams exists exactly when
`a + a⁻¹ = z (δ + 1)` for some `δ`; such a `δ` is its value on two circles. -/
theorem exists_isRowKauffmanLambda_iff (a : Rˣ) (z : R) :
    (∃ Λ, IsRowKauffmanLambda a z Λ) ↔ ∃ δ, z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R) := by
  constructor
  · rintro ⟨Λ, h⟩
    exact ⟨Λ nested, by linear_combination lambda_nested h⟩
  · rintro ⟨δ, hδ⟩
    obtain ⟨Λ₀, h₀⟩ := exists_isKauffmanLambda a z δ hδ
    exact ⟨_, isRowKauffmanLambda_comp_toPD h₀⟩

/-- Uniqueness: for regular `z`, two functions with the rules of Kauffman's invariant of regular
isotopy of row diagrams agree on every closed row diagram that has a component. -/
theorem lambda_eq_of_isLeftRegular (hz : IsLeftRegular z) {Λ Λ' : List (List Elementary) → R}
    (h : IsRowKauffmanLambda a z Λ) (h' : IsRowKauffmanLambda a z Λ')
    {D : List (List Elementary)} (hD : IsClosedRowDiagram D)
    (hne : 0 < (toPD D).numCrossings + (toPD D).loops) : Λ D = Λ' D := by
  obtain ⟨Λ₀, h₀, hΛ⟩ := h
  obtain ⟨Λ₁, h₁, hΛ'⟩ := h'
  rw [hΛ D hD, hΛ' D hD]
  exact h₀.eq_of_isPlanar hz h₁ _ (toPD D).isPlanar hne

/-! ### The polynomial -/

/-- The polynomial of the circle is `1`, for both of its orientations. -/
theorem kauffman_circle {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) :
    F ([[.max], [.min]], [[], [true, false], []]) = 1 ∧
      F ([[.max], [.min]], [[], [false, true], []]) = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  have hw : writhe [[.max], [.min]] [[], [true, false], []] = 0 ∧
      writhe [[.max], [.min]] [[], [false, true], []] = 0 := by decide
  constructor
  · rw [hF [[.max], [.min]] [[], [true, false], []] (by decide) (by decide), hw.1,
      lambda_circle hΛ, neg_zero, zpow_zero, Units.val_one, one_mul]
  · rw [hF [[.max], [.min]] [[], [false, true], []] (by decide) (by decide), hw.2,
      lambda_circle hΛ, neg_zero, zpow_zero, Units.val_one, one_mul]

/-- The polynomial of the circle with a curl is `1`, for the curl of either sign: the power of
`a` cancels the factor of the curl.  So the polynomial, unlike `Λ`, does not change under the
first Reidemeister move. -/
theorem kauffman_curl {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) :
    F (curlPos, curlUp) = 1 ∧ F (curlNeg, curlUp) = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨-, o1, o2, -, -, -, w1, w2, -⟩ := writhe_values
  constructor
  · rw [hF curlPos curlUp (by decide) o1, w1, (lambda_values hΛ).2.1, ← Units.val_mul,
      zpow_neg_one, inv_mul_cancel, Units.val_one]
  · rw [hF curlNeg curlUp (by decide) o2, w2, (lambda_values hΛ).2.2.1, ← Units.val_mul,
      neg_neg, zpow_one, mul_inv_cancel, Units.val_one]

/-- The polynomial of the Hopf link depends on the orientation through the writhe: it is
`a⁻¹ ^ 2 * ((a + a⁻¹) (z - z⁻¹) + 1)` when all strands of the braid point upwards and
`a ^ 2 * ((a + a⁻¹) (z - z⁻¹) + 1)` when one component is reversed; the equations are multiplied
through by `z`. -/
theorem kauffman_hopf {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) :
    z * F (hopf, hopfUp) = ((a⁻¹ : Rˣ) : R) ^ 2 *
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * (z ^ 2 - 1) + z) ∧
      z * F (hopf, hopfMixed) = (a : R) ^ 2 *
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * (z ^ 2 - 1) + z) := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨-, -, -, o3, o4, -, -, -, w3, w4⟩ := writhe_values
  have h2 : ((a ^ (-(2 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have h2' : ((a ^ (-(-2 : ℤ)) : Rˣ) : R) = (a : R) ^ 2 := by
    rw [neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val]
  have k1 := lambda_hopf hΛ
  have k2 := lambda_nested hΛ
  constructor
  · rw [hF hopf hopfUp (by decide) o3, w3, h2]
    linear_combination ((a⁻¹ : Rˣ) : R) ^ 2 * (z * k1 - k2)
  · rw [hF hopf hopfMixed (by decide) o4, w4, h2']
    linear_combination (a : R) ^ 2 * (z * k1 - k2)

/-- The polynomial of the right-handed trefoil, drawn as the closure of three crossings
`crossPos` of two strands pointing upwards:
`(-2 a⁻² - a⁻⁴) + (a⁻³ + a⁻⁵) z + (a⁻² + a⁻⁴) z ^ 2`. -/
theorem kauffman_trefoil {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) :
    F (Sliced.Example.trefoil, Sliced.Example.trefoilUp) =
      (-2 * ((a⁻¹ : Rˣ) : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 4) +
        (((a⁻¹ : Rˣ) : R) ^ 3 + ((a⁻¹ : Rˣ) : R) ^ 5) * z +
        (((a⁻¹ : Rˣ) : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 4) * z ^ 2 := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have h3 : ((a ^ (-(3 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hF _ _ isClosedRowDiagram_trefoil.1 (by decide),
    Sliced.writhe_examples.2.2.2.2.1, lambda_trefoil hΛ, h3]
  linear_combination (((a⁻¹ : Rˣ) : R) ^ 2 * z ^ 2 - 2 * ((a⁻¹ : Rˣ) : R) ^ 2) * hab

/-- Over the Laurent polynomials in `a` and `z`, the polynomial of the row diagram of the
right-handed trefoil is the Kauffman polynomial of the right-handed trefoil knot. -/
theorem kauffman_trefoil_eq_kauffmanPolynomial
    {F : List (List Elementary) × List (List Bool) → ℤ[T;T⁻¹][T;T⁻¹]}
    (h : IsRowKauffmanPolynomial kauffmanA (T 1) F) :
    F (Sliced.Example.trefoil, Sliced.Example.trefoilUp) =
      Knot.rightTrefoil.kauffmanPolynomial := by
  obtain ⟨Λ, ⟨Λ₀, h₀, hΛ⟩, hF⟩ := h
  rw [hF _ _ isClosedRowDiagram_trefoil.1 (by decide),
    hΛ _ isClosedRowDiagram_trefoil.1, Sliced.toPD_trefoil,
    Sliced.writhe_examples.2.2.2.2.1,
    Knot.Link.KauffmanPolynomialSanity.kauffmanPolynomial_eq Knot.rightTrefoil one_ne_zero Λ₀ h₀
      Example.trefoilRight Example.trefoilRightOrientation
      PD.PresentsSanity.isDiagramOf_rightTrefoil.1,
    KauffmanBracketSanity.writhe_trefoilRight]

/-- On the code of a closed row diagram the polynomial is the Kauffman polynomial of oriented
codes: for regular `z`, a closed row diagram `D` with a component and with an orientation `o`,
and an orientation `o'` of the code of `D` with the same writhe, the value at `(D, o)` is the
value at the code with `o'` of every function with the rules of `LinkPoly.IsKauffmanF`. -/
theorem kauffman_eq_isKauffmanF (hz : IsLeftRegular z)
    {F : List (List Elementary) × List (List Bool) → R} (h : IsRowKauffmanPolynomial a z F)
    {F₀ : (Σ D : PD, D.Orientation) → R} (h₀ : IsKauffmanF a z F₀)
    {D : List (List Elementary)} {o : List (List Bool)} (hD : IsClosedRowDiagram D)
    (ho : IsOrientation D o) (o' : (toPD D).Orientation) (hw : (toPD D).writhe o' = writhe D o)
    (hne : 0 < (toPD D).numCrossings + (toPD D).loops) : F (D, o) = F₀ ⟨toPD D, o'⟩ := by
  obtain ⟨Λ, ⟨Λ₁, h₁, hΛ⟩, hF⟩ := h
  obtain ⟨Λ₀, hΛ₀, hF₀⟩ := isKauffmanF_iff.1 h₀
  rw [hF D o hD ho, hΛ D hD, hF₀, hw, h₁.eq_of_isPlanar hz hΛ₀ _ (toPD D).isPlanar hne]

/-- The row diagram of the right-handed trefoil and the standard code of the right-handed
trefoil have the same polynomial: the value of the polynomial of row diagrams on the one is the
value of the Kauffman polynomial of oriented codes on the other, whichever way it is
oriented. -/
theorem kauffman_trefoil_eq_isKauffmanF {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) {F₀ : (Σ D : PD, D.Orientation) → R}
    (h₀ : IsKauffmanF a z F₀) (o : Example.trefoilRight.Orientation) :
    F (Sliced.Example.trefoil, Sliced.Example.trefoilUp) = F₀ ⟨Example.trefoilRight, o⟩ := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨Λ₀, hΛ₀, hF₀⟩ := isKauffmanF_iff.1 h₀
  rw [hF _ _ isClosedRowDiagram_trefoil.1 (by decide),
    Sliced.writhe_examples.2.2.2.2.1, lambda_trefoil hΛ, hF₀,
    KauffmanBracketSanity.writhe_trefoilRight, KauffmanSanity.lambda_trefoilRight hΛ₀]

/-- Existence: the polynomial of row diagrams exists exactly when `a + a⁻¹ = z (δ + 1)` for
some `δ`. -/
theorem exists_isRowKauffmanPolynomial_iff (a : Rˣ) (z : R) :
    (∃ F, IsRowKauffmanPolynomial a z F) ↔ ∃ δ, z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R) := by
  constructor
  · rintro ⟨F, Λ, hΛ, -⟩
    exact (exists_isRowKauffmanLambda_iff a z).1 ⟨Λ, hΛ⟩
  · intro hδ
    obtain ⟨Λ, hΛ⟩ := (exists_isRowKauffmanLambda_iff a z).2 hδ
    exact ⟨fun p => ((a ^ (-writhe p.1 p.2) : Rˣ) : R) * Λ p.1, Λ, hΛ, fun _ _ _ _ => rfl⟩

/-- Uniqueness: for regular `z`, two functions that are both the polynomial of row diagrams
agree on every oriented closed row diagram that has a component. -/
theorem kauffman_eq_of_isLeftRegular (hz : IsLeftRegular z)
    {F F' : List (List Elementary) × List (List Bool) → R} (h : IsRowKauffmanPolynomial a z F)
    (h' : IsRowKauffmanPolynomial a z F') {D : List (List Elementary)} {o : List (List Bool)}
    (hD : IsClosedRowDiagram D) (ho : IsOrientation D o)
    (hne : 0 < (toPD D).numCrossings + (toPD D).loops) : F (D, o) = F' (D, o) := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨Λ', hΛ', hF'⟩ := h'
  rw [hF D o hD ho, hF' D o hD ho, lambda_eq_of_isLeftRegular hz hΛ hΛ' hD hne]

/-- The polynomial of the source: over the Laurent polynomials in `a` and `z` with integer
coefficients the polynomial of row diagrams exists, and its values on the oriented closed row
diagrams with a component are determined. -/
theorem exists_isRowKauffmanPolynomial_kauffmanA :
    ∃ F : List (List Elementary) × List (List Bool) → ℤ[T;T⁻¹][T;T⁻¹],
      IsRowKauffmanPolynomial kauffmanA (T 1) F ∧
        ∀ F', IsRowKauffmanPolynomial kauffmanA (T 1) F' →
          ∀ (D : List (List Elementary)) (o : List (List Bool)), IsClosedRowDiagram D →
            IsOrientation D o → 0 < (toPD D).numCrossings + (toPD D).loops →
              F' (D, o) = F (D, o) := by
  obtain ⟨Λ₀, h₀⟩ := exists_isKauffmanLambda_kauffmanA
  have hF : IsRowKauffmanPolynomial kauffmanA (T 1) fun p =>
      ((kauffmanA ^ (-writhe p.1 p.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
        Λ₀ (toPD p.1) :=
    ⟨_, isRowKauffmanLambda_comp_toPD h₀, fun _ _ _ _ => rfl⟩
  exact ⟨_, hF, fun F' hF' D o hD ho hne => kauffman_eq_of_isLeftRegular
    Knot.Link.KauffmanPolynomialSanity.isLeftRegular_z hF' hF hD ho hne⟩

/-- Kauffman's invariant of regular isotopy itself, without the power of `a`, is not the
polynomial unless `a = 1`: on the circle with a curl it is `a`, not `1`. -/
theorem not_isRowKauffmanPolynomial_lambda {Λ : List (List Elementary) → R}
    (h : IsRowKauffmanLambda a z Λ) (ha : (a : R) ≠ 1) :
    ¬ IsRowKauffmanPolynomial a z fun p => Λ p.1 := by
  intro hF
  have h1 : Λ curlPos = 1 := (kauffman_curl hF).1
  rw [(lambda_values h).2.1] at h1
  exact ha h1

/-- The zero function is not the polynomial: the circle has the value `1`. -/
theorem not_isRowKauffmanPolynomial_zero [Nontrivial R] :
    ¬ IsRowKauffmanPolynomial a z (fun _ => 0 : List (List Elementary) × List (List Bool) → R) :=
  fun h => zero_ne_one (kauffman_circle h).1

/-- The polynomial is a function of closed row diagrams, with one crossing, maximum or minimum
in every row: the circle drawn with a row of two vertical strands between its maximum and its
minimum is not one of them, and a function that is the polynomial is still the polynomial when
its value on this word is changed. -/
theorem isRowKauffmanPolynomial_update {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) (c : R) :
    IsRowKauffmanPolynomial a z (Function.update F
      ([[.max], [.id, .id], [.min]], [[], [true, false], [true, false], []]) c) := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  refine ⟨Λ, hΛ, fun D o hD ho => ?_⟩
  rw [Function.update_of_ne, hF D o hD ho]
  intro heq
  have hD' : D = [[.max], [.id, .id], [.min]] := congrArg Prod.fst heq
  rw [hD'] at hD
  exact absurd hD (by decide)

/-! ### The rules of the source, for the polynomial -/

/-- The relation `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))` of the source, for the polynomial: with
`Λ(D) = a ^ w(D) * F(D)` it reads
`a ^ w(D₊) * F(D₊) + a ^ w(D₋) * F(D₋) = z (a ^ w(D₀) * F(D₀) + a ^ w(D∞) * F(D∞))`.  At the
crossing of the curl the four words of `skein_rows` have the writhes `1`, `-1`, `0`, `0`, and at
the first crossing of the Hopf link diagram, with all strands of the crossings pointing upwards,
they have the writhes `2`, `0`, `1`, `-1`. -/
theorem isRowKauffmanPolynomial_skein {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) :
    (a : R) * F (curlPos, curlUp) + ((a⁻¹ : Rˣ) : R) * F (curlNeg, curlUp) =
        z * (F (nested, [[], [true, false], [true, true, false, false], [true, false], []]) +
          F (capCup, [[], [true, false], [true, false, true, false], [true, false],
            [true, false, true, false], [true, false], []])) ∧
      (a : R) ^ 2 * F (hopf, hopfUp) + F (hopfMinus, hopfUp) =
        z * ((a : R) * F (curlPos, curlUp) + ((a⁻¹ : Rˣ) : R) *
          F (hopfInf, [[], [true, false], [true, false, true, false], [true, false],
            [false, true, true, false], [true, false, true, false], [true, false], []])) := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨-, o1, o2, o3, -, -, w1, w2, w3, -⟩ := writhe_values
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have h1 : ((a ^ (-(1 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) := by rw [zpow_neg_one]
  have h1' : ((a ^ (-(-1 : ℤ)) : Rˣ) : R) = (a : R) := by rw [neg_neg, zpow_one]
  have h2 : ((a ^ (-(2 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have h0 : ((a ^ (-(0 : ℤ)) : Rˣ) : R) = 1 := by rw [neg_zero, zpow_zero, Units.val_one]
  obtain ⟨k1, k2⟩ := lambda_skein hΛ
  constructor
  · rw [hF curlPos curlUp (by decide) o1, w1, hF curlNeg curlUp (by decide) o2, w2,
      hF nested _ (by decide) (by decide), show writhe nested _ = 0 by decide,
      hF capCup _ (by decide) (by decide), show writhe capCup _ = 0 by decide, h1, h1', h0]
    linear_combination k1 + (Λ curlPos + Λ curlNeg) * hab
  · rw [hF hopf hopfUp (by decide) o3, w3, hF hopfMinus hopfUp (by decide) (by decide),
      show writhe hopfMinus hopfUp = 0 by decide, hF curlPos curlUp (by decide) o1, w1,
      hF hopfInf _ (by decide) (by decide), show writhe hopfInf _ = -1 by decide, h1, h1', h2, h0]
    linear_combination k2 + (((a : R) * ((a⁻¹ : Rˣ) : R) + 1) * Λ hopf -
      z * (Λ curlPos + Λ hopfInf)) * hab

/-- The moves of the source that do not change the value, for the polynomial: the second
Reidemeister move, which takes the two crossings of opposite kinds of two strands pointing
upwards to two circles, and the cancellation of a minimum and a maximum, which takes the circle
with a minimum row above a maximum row, and the circle with a maximum next to a minimum, to the
circle.  None of these changes the writhe. -/
theorem isRowKauffmanPolynomial_moves {F : List (List Elementary) × List (List Bool) → R}
    (h : IsRowKauffmanPolynomial a z F) :
    F (hopfMinus, hopfUp) =
        F (nested, [[], [true, false], [true, true, false, false], [true, false], []]) ∧
      F (capCup, [[], [true, false], [true, false, true, false], [true, false],
        [true, false, true, false], [true, false], []]) = F (circle, circleUp) ∧
      F (zigzag, [[], [true, false], [true, false, true, false], [true, false], []]) =
        F (circle, circleUp) := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨hU, -, -, hcc, hzz, -, -, h7, -⟩ := lambda_values hΛ
  refine ⟨?_, ?_, ?_⟩
  · rw [hF hopfMinus hopfUp (by decide) (by decide), show writhe hopfMinus hopfUp = 0 by decide,
      hF nested _ (by decide) (by decide), show writhe nested _ = 0 by decide, h7]
  · rw [hF capCup _ (by decide) (by decide), show writhe capCup _ = 0 by decide,
      hF circle circleUp (by decide) (by decide), show writhe circle circleUp = 0 by decide,
      hcc, hU]
  · rw [hF zigzag _ (by decide) (by decide), show writhe zigzag _ = 0 by decide,
      hF circle circleUp (by decide) (by decide), show writhe circle circleUp = 0 by decide,
      hzz, hU]

/-- The sign of a crossing is read from the orientation, not from the kind of the crossing: in
the word `hopfInf`, a circle with one crossing `crossPos`, the two strands of the crossing run in
opposite directions for either orientation of the circle, so the crossing has sign `-1`, the
writhe is `-1`, the curl is a negative one with `Λ = a⁻¹`, and the polynomial is `1`, the value
of the circle. -/
theorem isRowKauffmanPolynomial_curl_opposite
    {F : List (List Elementary) × List (List Bool) → R} (h : IsRowKauffmanPolynomial a z F) :
    F (hopfInf, [[], [true, false], [true, false, true, false], [true, false],
        [false, true, true, false], [true, false, true, false], [true, false], []]) = 1 ∧
      F (hopfInf, [[], [false, true], [false, true, false, true], [false, true],
        [true, false, false, true], [false, true, false, true], [false, true], []]) = 1 := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  have h9 := (lambda_values hΛ).2.2.2.2.2.2.2.2
  constructor
  · rw [hF hopfInf _ (by decide) (by decide), show writhe hopfInf _ = -1 by decide, h9,
      ← Units.val_mul, neg_neg, zpow_one, mul_inv_cancel, Units.val_one]
  · rw [hF hopfInf _ (by decide) (by decide), show writhe hopfInf _ = -1 by decide, h9,
      ← Units.val_mul, neg_neg, zpow_one, mul_inv_cancel, Units.val_one]

end RowKauffmanSanity

end LinkPoly

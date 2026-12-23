/-
The Turaev–Viro state sums with the unitary quantum 6j-symbols.
-/
import Canon.Lemmas.TuraevViro.Complement
import Canon.Lemmas.TuraevViro.StateSum
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah
import Canon.TuraevViro.Invariant
import Canon.TuraevViro.InvariantSO3

/-!
# The Turaev–Viro state sums with quantum 6j-symbols that contain square roots

Turaev and Viro weight the tetrahedra of a triangulation by quantum `6j`-symbols with a square root
`Δ` for each face.  The state sums of the library are in the form of Kauffman and Lins.  The two
agree: each face belongs to two sides, so that its root enters with its square.

## Main results

* `TuraevViro.GluedTetrahedra.invariant_eq_sum_spinSixJSymbol`: over all colours.
* `TuraevViro.GluedTetrahedra.invariantSO3_eq_sum_spinSixJSymbol`: over the even colours.
-/

open QuantumGroup

namespace TuraevViro

/-- The bare `6j`-symbol in the two notations. -/
theorem sixJ_eq_sixJSymbol (A : ℂˣ) (i j k l m n : ℕ) :
    sixJ A i j k l m n = sixJSymbol (A ^ 2) i j k l m n := by
  simp only [sixJ, sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, min_assoc,
    mul_assoc]
  rfl

/-- A cyclic permutation does not change a multiset of three elements. -/
theorem multiset_triple_rotate {α : Type*} (x y z : α) :
    ({x, y, z} : Multiset α) = {z, x, y} := by
  rw [multiset_triple_swap x y z]
  simp only [Multiset.insert_eq_cons]
  rw [← Multiset.cons_zero, Multiset.cons_swap x z]

/-- Reversing the order does not change a multiset of three elements. -/
theorem multiset_triple_reverse {α : Type*} (x y z : α) :
    ({x, y, z} : Multiset α) = {z, y, x} := by
  rw [multiset_triple_rotate x y z, multiset_triple_swap z x y]

/-- The square root that belongs to three colours, as a function of their multiset. -/
noncomputable def triRoot (A : ℂˣ) (m : Multiset ℕ) : ℂ :=
  (triX A m / QuantumGroup.qFactorial (A ^ 2) (m.sum / 2 + 1)) ^ (1 / 2 : ℂ)

/-- The triangle coefficient of the halves of an admissible triple is a function of the multiset of
the three colours. -/
theorem spinTriangleCoefficient_eq (A : ℂˣ) {r i j k : ℕ} (h : Admissible r i j k) :
    spinTriangleCoefficient (A ^ 2) (i / 2) (j / 2) (k / 2) = triRoot A {i, j, k} := by
  obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
  have h0 : ⌊(i / 2 + j / 2 - k / 2 : ℚ)⌋₊ = s - k := by
    rw [show (i / 2 + j / 2 - k / 2 : ℚ) = (s - k : ℕ) by
      rw [Nat.cast_sub (by omega)]
      linarith [show (i + j + k : ℚ) = s + s by exact_mod_cast hs], Nat.floor_natCast]
  have h0' : ⌊(i / 2 + k / 2 - j / 2 : ℚ)⌋₊ = s - j := by
    rw [show (i / 2 + k / 2 - j / 2 : ℚ) = (s - j : ℕ) by
      rw [Nat.cast_sub (by omega)]
      linarith [show (i + j + k : ℚ) = s + s by exact_mod_cast hs], Nat.floor_natCast]
  have h0'' : ⌊(j / 2 + k / 2 - i / 2 : ℚ)⌋₊ = s - i := by
    rw [show (j / 2 + k / 2 - i / 2 : ℚ) = (s - i : ℕ) by
      rw [Nat.cast_sub (by omega)]
      linarith [show (i + j + k : ℚ) = s + s by exact_mod_cast hs], Nat.floor_natCast]
  have hsum : ⌊(i / 2 + j / 2 + k / 2 : ℚ)⌋₊ = s := by
    rw [show (i / 2 + j / 2 + k / 2 : ℚ) = (s : ℕ) by
      linarith [show (i + j + k : ℚ) = s + s by exact_mod_cast hs], Nat.floor_natCast]
  have hm : ({i, j, k} : Multiset ℕ).sum / 2 = s := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  rw [spinTriangleCoefficient, triRoot, triX, hm, h0, h0', h0'', hsum]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton]
  congr 2
  change QuantumGroup.qFactorial (A ^ 2) (s - k) * QuantumGroup.qFactorial (A ^ 2) (s - j) *
    QuantumGroup.qFactorial (A ^ 2) (s - i) = _
  ring

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The weight of an admissible colouring with the symbols that contain square roots. -/
theorem kauffmanLinsWeight_eq_spin {A : ℂˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2) :
    T.kauffmanLinsWeight A c =
      (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
        ∏ t : T.Tet, spinSixJSymbol (A ^ 2) (T.colour c t 0 1 (by decide) / 2)
          (T.colour c t 0 2 (by decide) / 2) (T.colour c t 1 2 (by decide) / 2)
          (T.colour c t 2 3 (by decide) / 2) (T.colour c t 1 3 (by decide) / 2)
          (T.colour c t 0 3 (by decide) / 2) := by
  have key (t : T.Tet) : spinSixJSymbol (A ^ 2) (T.colour c t 0 1 (by decide) / 2)
          (T.colour c t 0 2 (by decide) / 2) (T.colour c t 1 2 (by decide) / 2)
          (T.colour c t 2 3 (by decide) / 2) (T.colour c t 1 3 (by decide) / 2)
          (T.colour c t 0 3 (by decide) / 2) =
      (∏ a : Fin 4, triRoot A (T.sideMultiset c (t, a))) *
        (∏ s : TetEdge, (Complex.I ^ c (T.edge t s))⁻¹) * T.tetWeight A c t := by
    have h0 : Admissible r (T.colour c t 1 2 (by decide)) (T.colour c t 1 3 (by decide))
      (T.colour c t 2 3 (by decide)) := hc (t, 0)
    have h1 : Admissible r (T.colour c t 0 2 (by decide)) (T.colour c t 0 3 (by decide))
      (T.colour c t 2 3 (by decide)) := hc (t, 1)
    have h2 : Admissible r (T.colour c t 0 1 (by decide)) (T.colour c t 0 3 (by decide))
      (T.colour c t 1 3 (by decide)) := hc (t, 2)
    have h3 : Admissible r (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
      (T.colour c t 1 2 (by decide)) := hc (t, 3)
    have hf (n : ℕ) : ⌊(2 * (n / 2) : ℚ)⌋₊ = n := by
      rw [mul_div_cancel₀ _ two_ne_zero, Nat.floor_natCast]
    have hs (a b d e f g : ℕ) : ⌊(2 * (a / 2 + b / 2 + d / 2 + e / 2 + f / 2 + g / 2) : ℚ)⌋ =
        ((a + b + d + e + f + g : ℕ) : ℤ) := by
      rw [show (2 * (a / 2 + b / 2 + d / 2 + e / 2 + f / 2 + g / 2) : ℚ) =
        (((a + b + d + e + f + g : ℕ) : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
    rw [spinSixJSymbol, hf, hf, hf, hf, hf, hf, hs, spinTriangleCoefficient_eq A h3,
      spinTriangleCoefficient_eq A h2.swap_right, spinTriangleCoefficient_eq A h1.rotate.rotate,
      spinTriangleCoefficient_eq A h0.rotate.rotate.swap_right, tetWeight, sixJ_eq_sixJSymbol,
      Fin.prod_univ_four, prod_tetEdge]
    have m0 : T.sideMultiset c (t, 0) = {T.colour c t 2 3 (by decide), T.colour c t 1 3 (by decide),
        T.colour c t 1 2 (by decide)} := by
      rw [sideMultiset, ← sideColours_multiset, sideColours_zero]
      exact multiset_triple_reverse _ _ _
    have m1 : T.sideMultiset c (t, 1) = {T.colour c t 2 3 (by decide), T.colour c t 0 2 (by decide),
        T.colour c t 0 3 (by decide)} := by
      rw [sideMultiset, ← sideColours_multiset, sideColours_one]
      exact multiset_triple_rotate _ _ _
    have m2 : T.sideMultiset c (t, 2) = {T.colour c t 0 1 (by decide), T.colour c t 1 3 (by decide),
        T.colour c t 0 3 (by decide)} := by
      rw [sideMultiset, ← sideColours_multiset, sideColours_two]
      exact multiset_triple_swap _ _ _
    have m3 : T.sideMultiset c (t, 3) = {T.colour c t 0 1 (by decide), T.colour c t 0 2 (by decide),
        T.colour c t 1 2 (by decide)} := by
      rw [sideMultiset, ← sideColours_multiset, sideColours_three]
    rw [m0, m1, m2, m3, zpow_neg, zpow_natCast]
    simp only [pow_add, mul_inv, ← colour_eq]
    ring
  have hf (f : T.Face) : T.faceWeight A c f = triRoot A (T.sideMultiset c (T.side (f, false))) ^ 2 *
      ((T.sideEdgeClasses (T.side (f, false))).map fun e => (Complex.I ^ c e)⁻¹).prod := by
    have hm := T.sideColours_multiset c (T.side (f, false))
    obtain ⟨-, -, -, -, -, -, ⟨s, hs⟩, -⟩ := hc (T.side (f, false))
    have h2 : ((T.sideEdgeClasses (T.side (f, false))).map fun e => (Complex.I ^ c e)⁻¹) =
        ((T.sideEdgeClasses (T.side (f, false))).map c).map fun n => (Complex.I ^ n)⁻¹ := by
      rw [Multiset.map_map]
      rfl
    rw [faceWeight, faceSymbol_eq, triRoot, one_div, sideMultiset, h2, ← hm]
    have h3 := Complex.cpow_nat_inv_pow (triX A {(T.sideColours c (T.side (f, false))).1,
      (T.sideColours c (T.side (f, false))).2.1, (T.sideColours c (T.side (f, false))).2.2} /
        QuantumGroup.qFactorial (A ^ 2) (({(T.sideColours c (T.side (f, false))).1,
          (T.sideColours c (T.side (f, false))).2.1,
          (T.sideColours c (T.side (f, false))).2.2} : Multiset ℕ).sum / 2 + 1)) two_ne_zero
    rw [Nat.cast_ofNat] at h3
    rw [h3]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      ← mul_inv, ← pow_add, ← add_assoc, hs]
    rw [← two_mul, pow_mul, Complex.I_sq, Nat.mul_div_cancel_left _ two_pos, ← inv_pow, inv_neg_one]
    ring
  rw [T.kauffmanLinsWeight_eq hA hc, mul_assoc]
  congr 1
  rw [Finset.prod_congr rfl fun t _ => key t, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    T.prod_side_eq_sq (fun x => triRoot A (T.sideMultiset c x)) fun f => by
      rw [T.sideMultiset_glue],
    T.prod_tetEdge_eq_prod_face fun e => (Complex.I ^ c e)⁻¹, Finset.prod_congr rfl fun f _ => hf f,
    Finset.prod_mul_distrib, Finset.prod_pow]

/-- **The Turaev–Viro invariant with quantum `6j`-symbols that contain square roots.**  Where
`[1], …, [r - 1]` do not vanish, the invariant of a triangulation is `η_r^(2|V|)` times the sum over
the admissible colourings `c` of the products of the weights `(-1)^(c e) [c e + 1]` of the edges and
of the quantum `6j`-symbols `|a b e; d c f|` of the tetrahedra: a power of `√-1` and the square
roots `Δ` of the four faces, times Racah's sum. -/
theorem invariant_eq_sum_spinSixJSymbol (r : ℕ) (A : ℂˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : ℂ)) :
    T.invariant r A =
      ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
        ∑ c ∈ T.admissibleColourings r,
          (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
            ∏ t : T.Tet, spinSixJSymbol (A ^ 2) (T.colour c t 0 1 (by decide) / 2)
              (T.colour c t 0 2 (by decide) / 2) (T.colour c t 1 2 (by decide) / 2)
              (T.colour c t 2 3 (by decide) / 2) (T.colour c t 1 3 (by decide) / 2)
              (T.colour c t 0 3 (by decide) / 2) := by
  rw [invariant]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [admissibleColourings] at hc
  exact T.kauffmanLinsWeight_eq_spin hA (Finset.mem_filter.mp hc).2

/-- The `SO(3)` invariant with quantum `6j`-symbols that contain square roots: the same sum over the
even colours. -/
theorem invariantSO3_eq_sum_spinSixJSymbol (r : ℕ) (A : ℂˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : ℂ)) :
    T.invariantSO3 r A =
      ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
        ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
          (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
            ∏ t : T.Tet, spinSixJSymbol (A ^ 2) (T.colour c t 0 1 (by decide) / 2)
              (T.colour c t 0 2 (by decide) / 2) (T.colour c t 1 2 (by decide) / 2)
              (T.colour c t 2 3 (by decide) / 2) (T.colour c t 1 3 (by decide) / 2)
              (T.colour c t 0 3 (by decide) / 2) := by
  rw [invariantSO3]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_of_mem_filter c hc
  rw [admissibleColourings] at hc
  exact T.kauffmanLinsWeight_eq_spin hA (Finset.mem_filter.mp hc).2

end GluedTetrahedra

end TuraevViro

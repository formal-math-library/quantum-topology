/-
The Melvin–Morton expansion of the coloured Jones polynomials of a braid word whose closure
is a knot.
-/
import Canon.Lemmas.MelvinMorton.Expansion
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.Burau.StateSum
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion

/-!
# The expansion for braid words whose closure is a knot

The expansion of the Verma-type state sum is joined with the state-sum forms of the coloured Jones
polynomial and of the Alexander polynomial of a closed braid.

## Main results

* `MelvinMorton.exists_coeff_normalized_of_isClosure`: the expansion for a closed braid.
-/

open scoped Manifold

namespace MelvinMorton

/-- The fourth power of `e^{h/4}` is `e^h`. -/
theorem expUnit_quarter_pow_four :
    PowerSeries.expUnitB (1 / 4) ^ 4 = PowerSeries.expUnitB 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (PowerSeries.rescale (1 / 4 : ℚ) (PowerSeries.exp ℚ)) ^ 4
    = PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ)
  have h : ∀ a b : ℚ, PowerSeries.rescale a (PowerSeries.exp ℚ)
      * PowerSeries.rescale b (PowerSeries.exp ℚ)
      = PowerSeries.rescale (a + b) (PowerSeries.exp ℚ) :=
    PowerSeries.exp_mul_exp_eq_exp_add
  rw [pow_succ, pow_succ, pow_succ, pow_one, h, h, h]
  norm_num

/-- The substitution `T = e^{h/4}` sends the unit `Q = T⁴` to `e^h`. -/
theorem map_expExpansion_quarter_Q :
    Units.map (LaurentPolynomial.expExpansion (1 / 4) : LaurentPolynomial ℤ →* PowerSeries ℚ)
      (ColoredJones.v ^ 2) = PowerSeries.expUnitB 1 := by
  apply Units.ext
  change LaurentPolynomial.expExpansion (1 / 4)
    ((ColoredJones.v ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = _
  rw [ColoredJones.val_Q, LaurentPolynomial.expExpansion, LaurentPolynomial.eval₂_T,
    ← expUnit_quarter_pow_four]
  rfl

/-- The expansion at `q = e^h` of the coloured Jones polynomial of a braid word whose closure
is a knot is the normalised state sum of the reversed word at `Q = e^h`, `t = Q ^ N`. -/
theorem expExpansion_normalized_of_isClosure (N : ℕ) (hN : 1 ≤ N) {m : ℕ}
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ hm : 0 < m, (wordPerm (w.reverse.map ColoredJones.toCrossing)).IsCycleOn Set.univ ∧
      LaurentPolynomial.expExpansion (1 / 4) (ColoredJones.normalized N m w) =
        normalisedStateSum (PowerSeries.expUnitB 1 ^ N) (PowerSeries.expUnitB 1)
          (w.reverse.map ColoredJones.toCrossing) (⟨0, hm⟩ : Fin m) (N - 1) := by
  obtain ⟨hm, hcyc, hJ⟩ := ColoredJones.normalized_eq_of_isClosure N hN w K h
  refine ⟨hm, hcyc, ?_⟩
  rw [hJ, map_normalisedStateSum, map_pow, map_expExpansion_quarter_Q]

/-- **The Melvin–Morton expansion for a braid word whose closure is a knot.**  There are
rational numbers `b n j` such that for every `N ≥ 1` the expansion at `q = e^h` of the
coloured Jones polynomial `J_N` of the word is `∑ₙ ∑_{j ≤ n} b n j N^j hⁿ`, and the series
`∑ₙ b n n xⁿ` is the inverse of the expansion at `t = e^x` of the Alexander polynomial of the
braid. -/
theorem exists_coeff_normalized_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ b : ℕ → ℕ → ℚ,
      (∀ N : ℕ, 1 ≤ N →
        LaurentPolynomial.expExpansion (1 / 4) (ColoredJones.normalized N m w) =
          PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j) ∧
      PowerSeries.mk (fun n => b n n) *
          LaurentPolynomial.expExpansion 1
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) = 1 := by
  obtain ⟨hm, hcyc, -⟩ := expExpansion_normalized_of_isClosure 1 le_rfl w K h
  obtain ⟨b, hb1, hb2⟩ := exists_expansion_normalisedStateSum
    (w.reverse.map ColoredJones.toCrossing) hcyc (⟨0, hm⟩ : Fin m)
  refine ⟨b, ?_, ?_⟩
  · intro N hN
    obtain ⟨_, -, hJ⟩ := expExpansion_normalized_of_isClosure N hN w K h
    rw [hJ]
    ext n
    rw [hb1 N hN n, PowerSeries.coeff_mk]
  · rw [Burau.expExpansion_alexander 1 hm w]
    rw [ColoredJones.exponentSum_map_toCrossing, ColoredJones.wordExponent_reverse,
      Fintype.card_fin] at hb2
    exact hb2

end MelvinMorton

namespace ColoredJones

/-- For the trivial representation, `N = 1`, every braid word has the coloured Jones
polynomial `1`. -/
theorem normalized_colour_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    normalized 1 m w = 1 := by
  have hl : ∀ x : Fin (m - 1) × Bool,
      YangBaxter.letterMatrix (rPlus 1) (rMinus 1) m x = 1 := by
    intro x
    ext b a
    have hab : b = a := Subsingleton.elim _ _
    subst hab
    obtain ⟨i, s⟩ := x
    cases s <;>
      simp [YangBaxter.letterMatrix, rPlus, rMinus, bPlus, bMinus, fPlus, fMinus, braceFactorial]
  have hw : braidMatrix 1 m w = 1 := by
    rw [braidMatrix, YangBaxter.wordMatrix]
    induction w with
    | nil => simp
    | cons x w ih => rw [List.map_cons, List.prod_cons, hl, ih, one_mul]
  refine normalized_eq_of_qInt_mul_eq one_ne_zero ?_
  rw [unnormalized, framed, hw]
  simp [QuantumGroup.qInt]

end ColoredJones

import Canon.MelvinMorton.Statements
import Canon.Braid.Alexander.Proofs
import Canon.Braid.Markov.Proofs
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Burau.ConwayMarkov
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.MelvinMorton.HighestOrderPartMk
import Canon.Lemmas.MelvinMorton.KnotAnalytic
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Canon.Lemmas.MelvinMorton.RationalExpansion
import Canon.Lemmas.MelvinMorton.Unnormalized

/-!
# The Melvin–Morton–Rozansky expansion: proofs

The statements of `Canon.MelvinMorton.Statements` are assembled from the lemmas of
`Canon.Lemmas.MelvinMorton`, `Canon.Lemmas.ColoredJones`, `Canon.Lemmas.Burau` and
`Canon.Lemmas.Matrix.MacMahon`, which treat a braid word whose closure is a knot, and from the
theorems of Alexander and Markov, which pass from braid words to knots.  A knot of the 3-sphere
is isotopic to the image of a knot of `ℝ³`, which is unique up to isotopy.

* `MelvinMorton.exists_word_isClosure`, `MelvinMorton.markovEquiv_of_isClosure`,
  `MelvinMorton.alexander_eq_of_isClosure`: a knot is a closure of the braid of a word, and the
  braids of two such words are Markov equivalent and have the same Alexander polynomial.
* `MelvinMorton.exists_word_isClosure_toSphere`, `MelvinMorton.isClosure_of_toSphere_isotopic`:
  a knot of the 3-sphere is presented by a braid word, and the knots of `ℝ³` through which braid
  words present it have the same braids.
* `MelvinMorton.exists_coeff_normalized_eq_sum_proved`: the Melvin–Morton–Rozansky conjecture.
* `MelvinMorton.exists_coeff_unnormalized_div_eq_sum_proved`: the Melvin–Morton conjecture.
* `MelvinMorton.exists_tendstoUniformlyOn_normalized_proved`: the analytic
  Melvin–Morton–Rozansky theorem.
* `MelvinMorton.existsUnique_isIntegralExpansion_coeff_mul_pow_proved`: Rozansky's rationality
  theorem.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-- Every knot in `ℝ³` is a closure of the braid of some word on some number of strands:
Alexander's theorem, with a word for the braid. -/
theorem exists_word_isClosure
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K := by
  obtain ⟨n, β, w, L', -, hcb, hiso⟩ := Braid.exists_isClosure_proved K
  exact ⟨n, w, w, L', rfl, hcb, hiso⟩

/-- The braids of two words of which one knot is a closure are Markov equivalent: Markov's
theorem for the knot and itself. -/
theorem markovEquiv_of_isClosure
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m m' : ℕ}
    {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) K) :
    Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩ :=
  (Braid.equivalent_closures_iff_markovEquiv_proved
    (ColoredJones.isCycleOn_of_isClosure w K h).1 (ColoredJones.isCycleOn_of_isClosure w' K h').1
    _ _ K K h h').mp ⟨rfl, Knot.Link.Equivalent.refl K⟩

/-- The braids of two words of which one knot is a closure have the same Alexander
polynomial. -/
theorem alexander_eq_of_isClosure
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m m' : ℕ}
    {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) K) :
    Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) =
      Burau.alexander (Braid.BraidGroup.mk m' (FreeGroup.mk w')) :=
  Braid.MarkovEquiv.eq_of_invariant (fun _ β => Burau.alexander β)
    (fun _ α γ => by simpa using Burau.alexander_mul_mul_inv α⁻¹ γ)
    (fun _ γ => Burau.alexander_stab γ) (fun _ γ => Burau.alexander_stab_inv γ)
    (markovEquiv_of_isClosure h h')

/-- Every knot in the 3-sphere is presented by a braid word: a knot of `ℝ³` that is a closure
of the braid of some word has an image in the 3-sphere that is isotopic to it. This is
Alexander's theorem for a knot of `ℝ³` whose image is isotopic to the given knot. -/
theorem exists_word_isClosure_toSphere
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧ K₀.toSphere.IsotopicB K := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, h⟩ := exists_word_isClosure K₀
  exact ⟨m, w, K₀, h, hK₀.symm⟩

/-- Two knots of `ℝ³` whose images in the 3-sphere are isotopic to one knot are closures of the
same braids: they are isotopic in `ℝ³`. -/
theorem isClosure_of_toSphere_isotopic
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ K₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ} {β : Braid.BraidGroup m}
    (h : Braid.IsClosure β K₀) (hK₀ : K₀.toSphere.IsotopicB K) (hK₁ : K₁.toSphere.IsotopicB K) :
    Braid.IsClosure β K₁ :=
  h.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere (hK₀.trans hK₁.symm))

/-- The Melvin–Morton–Rozansky conjecture, proved.

Route: Rozansky's proof through the R-matrix, in a formal version, and not the proof of
Bar-Natan and Garoufalidis through weight systems. For a braid word whose closure is a knot the
coloured Jones polynomial `J_N` is the state sum of the braid with its first strand cut open,
in the basis of the Verma module in which the entries of the R-matrix are polynomials in
`t = q^N` and `q`, summed over the labels below `N`
(`ColoredJones.normalized_eq_of_isClosure`). With `t = e^{ν h}` and `q = e^h` the weights are
power series in `h` whose coefficient of `hⁿ` has degree at most `n` in `ν`, and the state sum
converges `h`-adically when the bound on the labels is removed
(`MelvinMorton.normalisedStateSum_sub_mem_pow`); this gives the polynomials in `N`
(`MelvinMorton.exists_coeff_eq_sum_and_mk_mul_eq_one`,
`MelvinMorton.exists_expansion_normalisedStateSum`,
`MelvinMorton.exists_coeff_normalized_of_isClosure`). The top coefficients come from `q = 1`,
where the weights are those of the Burau matrices acting on polynomials
(`MelvinMorton.stateSum_one_mul_det_sub_one_mem`), so that MacMahon's master theorem
(`Matrix.sum_symCoeff_mul_det_sub_one_mem_of_tail`) sums them to the inverse of the determinant
of `1 - B` without its first row and column, which is the Alexander polynomial up to a power of
`t` (`Burau.expExpansion_alexander`). Departures: the state sum is treated `h`-adically instead
of analytically, and MacMahon's theorem is proved algebraically. The last clause follows from
the first: the coefficients `b n j` are determined by the coloured Jones polynomials
(`MelvinMorton.eq_of_expansion_eq`) and a Laurent polynomial is determined by its expansion at
`t = e^x` (`LaurentPolynomial.expExpansion_injective`). The statement's substitution
`LaurentPolynomial.expSubstB` followed by the rescaling of `h` by `1 / 4` is the expansion
`LaurentPolynomial.expExpansion (1 / 4)` at `T = e^{h/4}` of the lemmas
(`LaurentPolynomial.rescale_expExpansion_one`).
The knot of the 3-sphere is isotopic to the image of a knot of `ℝ³`
(`Knot.Link.exists_isotopic_toSphere`), which is a closure of the braid of a word by Alexander's
theorem (`Braid.exists_isClosure_proved`, `MelvinMorton.exists_word_isClosure`,
`MelvinMorton.exists_word_isClosure_toSphere`); knots of `ℝ³` with isotopic images in the
3-sphere are isotopic in `ℝ³` (`Knot.Link.isotopic_of_isotopic_toSphere`,
`MelvinMorton.isClosure_of_toSphere_isotopic`), so that all words that present the knot have
closures that are one knot of `ℝ³`, and two words of one knot have Markov equivalent braids by
Markov's theorem (`Braid.equivalent_closures_iff_markovEquiv_proved`,
`MelvinMorton.markovEquiv_of_isClosure`), so that the coloured Jones polynomials
(`ColoredJones.normalized_eq_of_markovEquiv`) and the Alexander polynomial
(`MelvinMorton.alexander_eq_of_isClosure`, from `Burau.alexander_stab` and
`Burau.alexander_mul_mul_inv`) of all such words agree: the numbers found for one word serve
for all. -/
theorem exists_coeff_normalized_eq_sum_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧ K₀.toSphere.IsotopicB K) ∧
    (∃ b : ℕ → ℕ → ℚ, ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ → K₀.toSphere.IsotopicB K →
      (∀ N : ℕ, 1 ≤ N →
        PowerSeries.rescale (1 / 4 : ℚ)
            (LaurentPolynomial.expSubstB (ColoredJones.normalized N m w)) =
          PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j) ∧
      PowerSeries.mk (fun n => b n n) *
          LaurentPolynomial.expSubstB
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) = 1) ∧
    ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ → K₀.toSphere.IsotopicB K →
      ∀ (K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m' : ℕ)
        (w' : List (Fin (m' - 1) × Bool))
        (K₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) K₀' →
        K₀'.toSphere.IsotopicB K' →
        (∀ N : ℕ, 1 ≤ N → ColoredJones.normalized N m' w' = ColoredJones.normalized N m w) →
        Burau.alexander (Braid.BraidGroup.mk m' (FreeGroup.mk w')) =
          Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  simp only [LaurentPolynomial.expSubstB, LaurentPolynomial.rescale_expExpansion_one]
  obtain ⟨m₀, w₀, K₁, h₀, hK₁⟩ := exists_word_isClosure_toSphere K
  refine ⟨⟨m₀, w₀, K₁, h₀, hK₁⟩, ?_, fun m w K₀ h _ K' m' w' K₀' h' _ hJ => ?_⟩
  · obtain ⟨b, hb, hD⟩ := exists_coeff_normalized_of_isClosure w₀ K₁ h₀
    refine ⟨b, fun m w K₀ h hK₀ => ?_⟩
    have h₁ := isClosure_of_toSphere_isotopic h hK₀ hK₁
    refine ⟨fun N hN => ?_, ?_⟩
    · rw [ColoredJones.normalized_eq_of_markovEquiv N w w₀ (markovEquiv_of_isClosure h₁ h₀)]
      exact hb N hN
    · rw [alexander_eq_of_isClosure h₁ h₀]
      exact hD
  · obtain ⟨b, hb, hD⟩ := exists_coeff_normalized_of_isClosure w K₀ h
    obtain ⟨b', hb', hD'⟩ := exists_coeff_normalized_of_isClosure w' K₀' h'
    exact LaurentPolynomial.expExpansion_injective one_ne_zero
      (eq_of_expansion_eq hb hD hb' hD' fun N hN => by rw [hJ N hN])

/-- The Melvin–Morton conjecture, proved.

Route: not the proof of Bar-Natan and Garoufalidis through weight systems, but a reduction to
the expansion of the normalised coloured Jones polynomial at `T = e^{h/4}`, which is proved
through Rozansky's R-matrix state sum (`MelvinMorton.exists_coeff_normalized_of_isClosure`, the
lemma behind the Melvin–Morton–Rozansky conjecture above). The polynomial with value `[k]` on
the unknot is `[k]` times the normalised one, and
`[k] = k · (e^{kh/2} - e^{-kh/2}) / (k h) · h / (e^{h/2} - e^{-h/2})` at `T = e^{h/4}`
(`MelvinMorton.expExpansion_qInt`). Hence the coefficient of `hⁿ`, divided by `k`, is again a
polynomial of degree at most `n` in `k`, and the series of the top coefficients is multiplied
by `(e^{h/2} - e^{-h/2}) / h` (`MelvinMorton.exists_coeff_qInt_mul_div_eq_sum`). The Conway
polynomial, which is defined by Conway's two properties, gives the Alexander polynomial of the
Burau representation back at `z = t^{1/2} - t^{-1/2}`
(`Burau.aeval_conwayPolynomial_of_even`, which applies since the number `m - 1 - e` is even for
a knot, `ColoredJones.even_of_isCycleOn`): by its symmetry this Alexander polynomial is a
polynomial in `z`, which has the two properties and is constant on the classes of Markov
equivalence (`Burau.exists_conwayFamily`), and a function on braids with these properties is
unique (`Braid.eq_of_skein_of_markovEquiv`, by induction on the number of strands). Hence the
Alexander–Conway series is `h / (e^{h/2} - e^{-h/2})` times `Δ_K(e^h)`
(`MelvinMorton.alexanderConwaySeries_eq_of_isClosure`). The two factors cancel
(`MelvinMorton.expHalfSubDivX_mul_hDivExpHalfSub`) and leave the product of the series of top
coefficients of the normalised polynomial with `Δ_K(e^h)`, which is `1`. The book's `q = e^h`
is `T = e^{-h/4}`: the expansion there is the one at `T = e^{h/4}` with `h` replaced by `-h`
(`LaurentPolynomial.rescale_expExpansion`), so that the coefficients change by `(-1)ⁿ`, and the
Alexander–Conway series of a knot is even
(`MelvinMorton.rescale_neg_one_alexanderConwaySeries_of_isClosure`); the assembly is
`MelvinMorton.exists_coeff_unnormalized_of_isClosure`. The series of the top coefficients is
the highest order part of the coloured Jones polynomial of the word
(`MelvinMorton.highestOrderPart_eq_mk`). The statement's substitution
`LaurentPolynomial.expSubstB` followed by the rescaling of `h` by `-1 / 4` is the expansion
`LaurentPolynomial.expExpansion (-1 / 4)` at `T = e^{-h/4}` of the lemmas
(`LaurentPolynomial.rescale_expExpansion_one`).
The knot is a closure of the braid of a word by Alexander's theorem
(`Braid.exists_isClosure_proved`, `MelvinMorton.exists_word_isClosure`), and two words of one
knot have Markov equivalent braids by Markov's theorem
(`Braid.equivalent_closures_iff_markovEquiv_proved`, `MelvinMorton.markovEquiv_of_isClosure`),
so that the coloured Jones polynomials of all such words agree
(`ColoredJones.unnormalized_eq_of_markovEquiv`): the numbers found for one word serve for all.
Such a word has at least one strand, the permutation of its braid being one cycle through all
strands (`ColoredJones.isCycleOn_of_isClosure`).

Departures: Bar-Natan and Garoufalidis compare only the symbols of the two series, which is enough
for canonical invariants, by the Kontsevich integral.  The symbols are multiplicative weight systems
and are computed on primitive elements: they vanish there except on wheels.  None of this is used,
nor the weight system of `sl(2)`, from which the book reads off that the coefficients are
polynomials in `k`: here these polynomials come from the state sum. -/
theorem exists_coeff_unnormalized_div_eq_sum_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      m ≠ 0 ∧ Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) ∧
    ∃ b : ℕ → ℕ → ℚ, ∀ (m : ℕ) [NeZero m] (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K →
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
        PowerSeries.coeff n
            (PowerSeries.rescale (-1 / 4 : ℚ)
              (LaurentPolynomial.expSubstB (ColoredJones.unnormalized k m w))) / k =
          ∑ j ∈ Finset.range (n + 1), b n j * (k : ℚ) ^ j) ∧
      highestOrderPart m w = PowerSeries.mk (fun n => b n n) ∧
      highestOrderPart m w *
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
  simp only [LaurentPolynomial.expSubstB, LaurentPolynomial.rescale_expExpansion_one]
  obtain ⟨m₀, w₀, h₀⟩ := exists_word_isClosure K
  have : NeZero m₀ := ⟨(ColoredJones.isCycleOn_of_isClosure w₀ K h₀).1.ne'⟩
  obtain ⟨b, hb, -⟩ := exists_coeff_unnormalized_of_isClosure w₀ K h₀
  refine ⟨⟨m₀, w₀, NeZero.ne m₀, h₀⟩, b, fun m _ w h => ?_⟩
  obtain ⟨b₁, hb₁, hMM⟩ := exists_coeff_unnormalized_of_isClosure w K h
  have hbw : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      PowerSeries.coeff n
          (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
        ∑ j ∈ Finset.range (n + 1), b n j * (k : ℚ) ^ j := by
    intro k hk n
    rw [ColoredJones.unnormalized_eq_of_markovEquiv k w w₀ (markovEquiv_of_isClosure h h₀)]
    exact hb k hk n
  exact ⟨hbw, highestOrderPart_eq_mk hbw, by rw [highestOrderPart_eq_mk hb₁, hMM]⟩

/- In the statements file the normed ring structure of `ℂ` is found through `NormedField`; the
imports of this file add an equal path through the commutative C⋆-algebras of Mathlib, which would
be found first. The two instances below are given high priority for the next theorem, that of `ℝ`
last so that it is still found before the general one: the type of the theorem is then the type of
the statement term for term, and not only up to unfolding of instances. -/
attribute [local instance high] NormedField.toNormedCommRing Real.normedCommRing in
/-- The analytic Melvin–Morton–Rozansky theorem, proved.

Route: not the proof of Garoufalidis and Lê, but the state sum of Rozansky's R-matrix proof, treated
analytically.  For `N ≥ 1` the value `J_N(e^{θ/N})` is the state sum of the braid at `t = e^θ`,
`q = e^{θ/N}` over the labels below `N` (`ColoredJones.normalized_eq_of_isClosure`,
`MelvinMorton.eval₂_normalized_of_isClosure`). For `|θ| ≤ ε ≤ 1` and labels below `N` every
weight of the R-matrix is bounded by a weight of a linear substitution with nonnegative
coefficients, and the paths that leave the range of labels contribute nothing
(`MelvinMorton.Crossing.norm_weight_le_of_pos`, `MelvinMorton.Crossing.norm_weight_le_of_neg`,
`MelvinMorton.norm_amp_le`), so that each term of the state sum is bounded by a diagonal
coefficient of a nonnegative matrix (`MelvinMorton.norm_pow_mul_amp_le`). At `ε = 0` this
matrix is the permutation matrix of the cycle of the knot with one row removed, which contracts
a positive vector; hence for small `ε` the terms are bounded by a summable sequence that does
not depend on `N` and `θ` (`MelvinMorton.exists_cutLinMatrix_contraction`,
`Matrix.symCoeff_le_pow`, `MelvinMorton.norm_stateTerm_le`). Each term is continuous in
`(1 / N, θ)` and so converges uniformly on the disc to its value at `q = 1`
(`MelvinMorton.tendstoUniformlyOn_stateTerm`), and Tannery's theorem, uniformly in `θ`
(`tendstoUniformlyOn_tsum_of_dominated`), gives the uniform convergence of the sums
(`MelvinMorton.exists_tendstoUniformlyOn_normalisedStateSum`). The limit is summed by
MacMahon's master theorem for absolutely summable coefficients
(`Matrix.tsum_symCoeff_eq_inv_det`, with `Matrix.det_one_sub_ne_zero_of_summable` for the
nonvanishing), and the determinant of `1 - B`, for `B` the Burau matrix without one row, is the
Alexander polynomial up to a power of `t` (`Burau.eval₂_alexander`,
`Burau.det_one_sub_cutMatrix`, `MelvinMorton.eval₂_alexander_eq_det`); the assembly is
`MelvinMorton.exists_tendstoUniformlyOn_normalized_of_isClosure`.
The knot of the 3-sphere is isotopic to the image of a knot of `ℝ³`
(`Knot.Link.exists_isotopic_toSphere`), which is a closure of the braid of a word by Alexander's
theorem (`Braid.exists_isClosure_proved`, `MelvinMorton.exists_word_isClosure`,
`MelvinMorton.exists_word_isClosure_toSphere`); knots of `ℝ³` with isotopic images in the
3-sphere are isotopic in `ℝ³` (`Knot.Link.isotopic_of_isotopic_toSphere`,
`MelvinMorton.isClosure_of_toSphere_isotopic`), so that all words that present the knot have
closures that are one knot of `ℝ³`, and two words of one knot have Markov equivalent braids by
Markov's theorem (`Braid.equivalent_closures_iff_markovEquiv_proved`,
`MelvinMorton.markovEquiv_of_isClosure`), so that the coloured Jones polynomials
(`ColoredJones.normalized_eq_of_markovEquiv`) and the Alexander polynomial
(`MelvinMorton.alexander_eq_of_isClosure`) of all such words agree: the radius found for one
word serves for all.

Departures: Garoufalidis and Lê start from the convergence of the Taylor coefficients, the theorem
of Bar-Natan and Garoufalidis, and make it uniform by a bound near `0` and the theorem of Vitali and
Montel on normal families.  The bound comes from Habiro's cyclotomic expansion, with the growth of
its coefficients.  None of this is used: the limit is the sum of the limits of the terms, and in
place of the uniform bound there is the summable one of `MelvinMorton.norm_stateTerm_le`. -/
theorem exists_tendstoUniformlyOn_normalized_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧ K₀.toSphere.IsotopicB K) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ → K₀.toSphere.IsotopicB K →
      (∀ θ : ℂ, ‖θ‖ < ε →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ≠ 0) ∧
      (∀ θ : ℂ, ‖θ‖ < ε →
        Filter.Tendsto
          (fun N : ℕ =>
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (θ / (4 * (N + 1 : ℕ))))
                (Complex.exp_ne_zero (θ / (4 * (N + 1 : ℕ)))))
              (ColoredJones.normalized (N + 1) m w))
          Filter.atTop
          (nhds
            (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
              (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)) ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (θ : ℂ) =>
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (θ / (4 * (N + 1 : ℕ))))
              (Complex.exp_ne_zero (θ / (4 * (N + 1 : ℕ)))))
            (ColoredJones.normalized (N + 1) m w))
        (fun θ : ℂ =>
          (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)
        Filter.atTop (Metric.ball 0 ε) := by
  obtain ⟨m₀, w₀, K₁, h₀, hK₁⟩ := exists_word_isClosure_toSphere K
  obtain ⟨ε, hε, h1, h2, h3⟩ := exists_tendstoUniformlyOn_normalized_of_isClosure w₀ K₁ h₀
  refine ⟨⟨m₀, w₀, K₁, h₀, hK₁⟩, ε, hε, fun m w K₀ h hK₀ => ?_⟩
  have h₁ := isClosure_of_toSphere_isotopic h hK₀ hK₁
  have hJ : ∀ N : ℕ, ColoredJones.normalized N m w = ColoredJones.normalized N m₀ w₀ := fun N =>
    ColoredJones.normalized_eq_of_markovEquiv N w w₀ (markovEquiv_of_isClosure h₁ h₀)
  rw [alexander_eq_of_isClosure h₁ h₀]
  simp only [hJ]
  exact ⟨h1, fun θ hθ => (h2 θ hθ).comp (Filter.tendsto_add_atTop_nat 1),
    fun u hu => (Filter.tendsto_add_atTop_nat 1).eventually (h3 u hu)⟩

/-- Rozansky's rationality theorem, proved.

Route: Rozansky's proof through the R-matrix, in a formal version. For a braid word whose
closure is a knot the permutation of the strands is a single cycle
(`ColoredJones.isCycleOn_of_isClosure`), and for such a word `J_N` is the state sum of the braid
with its first strand cut open, in the basis of the Verma module in which the entries of the
R-matrix are polynomials in `t = q^N` and `q` (`ColoredJones.even_of_isCycleOn`,
`ColoredJones.normalized_eq_normalisedStateSum`), and at `t = q^N` the bound on the labels may
be removed (`MelvinMorton.normalisedStateSum_eq_of_le`). With `t` a variable the state sum is
rational (`MelvinMorton.exists_coeff_stateSum_mul_det_pow_sub_mem`): every weight is its value
at `q = 1`, a weight of the Burau matrix acting on polynomials, times a series in `q - 1` whose
coefficient of `(q - 1)^j` is a polynomial of degree at most `2j` in the labels
(`MelvinMorton.Crossing.weight_eq_mul_ratio`, `MelvinMorton.hasSlope_weightRatio`); such
factors come from a classical model in which every crossing has parameters of its own, summed
over all labels to the inverse of a determinant by MacMahon's master theorem
(`MelvinMorton.sum_box_pamp_mul_det_sub_one_mem`,
`Matrix.sum_symCoeff_mul_det_sub_one_mem_of_tail`), and a factor of degree `2n` raises the
power of the determinant by at most `2n` (`MelvinMorton.stateEval_sum_box`,
`MelvinMorton.coeff_stateEval_eq_zero`). The determinant is the Alexander polynomial up to a
power of `t` (`Burau.det_one_sub_cutMatrix`, `Burau.alexander_eq`). The normalising power of
`q / t` is moved into the numerators
(`MelvinMorton.exists_coeff_normalisedStateSum_mul_det_pow_sub_mem`). The numerators have
integer coefficients, since the Laurent polynomials with integer coefficients are closed in
those with rational coefficients for the `(t - 1)`-adic topology
(`LaurentPolynomial.exists_mapRingHom_eq_of_forall_sub_mem`,
`MelvinMorton.exists_laurent_int_sub_mem`), and the congruences modulo the powers of `t - 1`
become limits of series in `q - 1` at `t = q^N` for every integer `N`
(`MelvinMorton.exists_forall_X_pow_dvd_normalisedStateSum_sub`,
`MelvinMorton.exists_coeffTendsto_normalisedStateSum`). The symmetry of the numerators under
`t ↦ t⁻¹`, which comes from the symmetry of the coloured Jones polynomial under `N ↦ -N`, is
proved on the state sum: the raising operator of the tensor product commutes with the R-matrix
(`MelvinMorton.wpos_intertwine_succ`, `MelvinMorton.wneg_intertwine_succ`,
`MelvinMorton.raiseSum_amp`), so that the partial trace does not depend on the label of the open
strand (`MelvinMorton.traceAt_succ_sub`), and at `t = q^N` the labels from `N` on carry a copy
of the state sum at `t = q^{-N}` (`MelvinMorton.wpos_shift`, `MelvinMorton.wneg_shift`,
`MelvinMorton.amp_shiftN_mul_linkGauge`); hence the state sum at `t = q^{-N}` converges to `J_N`
(`MelvinMorton.exists_coeff_normalisedStateSum_inv_eq`), the numerators are symmetric
(`MelvinMorton.invert_eq_of_forall_diagonalHom_eq`) and so are polynomials in `α²`
(`LaurentPolynomial.exists_aeval_T_add_T_neg_sub_two_eq_of_invert_eq`), like the Alexander
polynomial of such a braid (`Burau.invert_alexander`), which takes the value `1` at `t = 1`
(`Burau.eval₂_one_alexander_of_isCycleOn`) and so is invertible as a series in `α²`. The series
with the coefficients `P n / d ^ (2 * n + 1)` then gives back `J_N` at
`α² = q^N + q^{-N} - 2` (`MelvinMorton.specialize_ratSeries`,
`MelvinMorton.invert_and_specialize_ratSeries`).
Uniqueness: the expansion is determined by the coloured Jones polynomials
(`MelvinMorton.IsIntegralExpansion.unique`) and `d` by the Alexander polynomial
(`LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective`). Departures: the expansion is treated
`(t - 1)`-adically and `(q - 1)`-adically instead of analytically; the polynomial factors in
the labels are handled by a calculus of finite differences and a linear functional on the
polynomials in the parameters, instead of derivatives with respect to the parameters;
MacMahon's theorem is proved algebraically. The assembly is
`MelvinMorton.exists_isIntegralExpansion_ratSeries`,
`MelvinMorton.existsUnique_coeff_mul_pow_of_isCycleOn` and
`MelvinMorton.existsUnique_coeff_mul_pow_of_isClosure`.
The knot is a closure of the braid of a word by Alexander's theorem
(`Braid.exists_isClosure_proved`, `MelvinMorton.exists_word_isClosure`), and two words of one
knot have Markov equivalent braids by Markov's theorem
(`Braid.equivalent_closures_iff_markovEquiv_proved`, `MelvinMorton.markovEquiv_of_isClosure`),
so that the coloured Jones polynomials (`ColoredJones.normalized_eq_of_markovEquiv`) and the
Alexander polynomial (`MelvinMorton.alexander_eq_of_isClosure`) of all such words agree: the
expansion and the polynomials found for one word serve for all, and the uniqueness for one
word gives the uniqueness for the knot. -/
theorem existsUnique_isIntegralExpansion_coeff_mul_pow_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) ∧
    ∃! P : ℕ → Polynomial ℤ,
      ∃ (F : PowerSeries (PowerSeries ℤ)) (d : Polynomial ℤ),
        (∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
          Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K →
          IsIntegralExpansion m w F ∧
          Polynomial.aeval
              (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
            Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ∧
        ∀ n : ℕ, PowerSeries.coeff n F * (d : PowerSeries ℤ) ^ (2 * n + 1) =
          (P n : PowerSeries ℤ) := by
  obtain ⟨m₀, w₀, h₀⟩ := exists_word_isClosure K
  obtain ⟨P, ⟨F, d, ⟨J, hJ, hfam⟩, hd, hP⟩, huniq⟩ :=
    existsUnique_coeff_mul_pow_of_isClosure w₀ K h₀
  refine ⟨⟨m₀, w₀, h₀⟩, P, ⟨F, d, fun m w h => ⟨⟨J, fun N hN => ?_, hfam⟩, ?_⟩, hP⟩, ?_⟩
  · rw [hJ N hN,
      ColoredJones.normalized_eq_of_markovEquiv N w₀ w (markovEquiv_of_isClosure h₀ h)]
  · rw [hd, alexander_eq_of_isClosure h₀ h]
  · rintro P' ⟨F', d', hall, hP'⟩
    exact huniq P' ⟨F', d', (hall m₀ w₀ h₀).1, (hall m₀ w₀ h₀).2, hP'⟩

end MelvinMorton

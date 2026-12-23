import Canon.MelvinMorton.Knot
import Canon.MelvinMorton.HighestOrderPart.Sanity
import Canon.Lemmas.MelvinMorton.KnotCoefficients
import Canon.Lemmas.MelvinMorton.FiniteType
import Canon.Lemmas.MelvinMorton.MarkovInvariance
import Canon.Lemmas.ColoredJones.OfLink

/-!
# Tests for the coefficients `b_{n,j}` of a knot and its Melvin–Morton series

The first tests show that the coefficients `MelvinMorton.expansionCoeff K n j` exist for every
knot and are determined by any one braid word of the knot; then come their invariance under
isotopy, the colour `1`, the values for the unknot and for the two trefoils, the behaviour under
the mirror image and the finite type property on closed braids. The tests of the Melvin–Morton
series `MelvinMorton.series K` tie it to the series `MelvinMorton.highestOrderPart` of a braid
word and give its values, its parity, its product with the Alexander–Conway power series and its
finite type property.
-/

namespace MelvinMorton.KnotSanity

open Finset PowerSeries
open scoped Manifold

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### The coefficients exist and are unique -/

/-- The condition in the definition holds for every knot: exactly one sequence of coefficients
that stops after the index `n` gives, for all braid words of the knot and all colours `k ≥ 1`,
the coefficient of `hⁿ` divided by `k` as a polynomial in `k`. The default value is not used. -/
theorem existsUnique
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    ∃! b : ℕ → ℚ, (∀ i, n < i → b i = 0) ∧
      ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K → ∀ k : ℕ, 1 ≤ k →
          coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
            ∑ i ∈ range (n + 1), b i * (k : ℚ) ^ i :=
  existsUnique_coeff_of_knot (-1 / 4) K n

/-- The sequence `j ↦ b_{n,j}(K)` is the sequence singled out by the condition. -/
theorem expansionCoeff_eq_choose
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    expansionCoeff K n = (existsUnique K n).choose := by
  funext j
  rw [expansionCoeff, dif_pos (existsUnique K n)]

/-- The defining identity: for every braid word whose braid has the knot `K` as a closure and
every colour `k ≥ 1`, the coefficient of `hⁿ` in `J^k(K)` at `q = e^h`, divided by `k`, is
`∑_{j ≤ n} b_{n,j}(K) k^j`. -/
theorem spec {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n k : ℕ) (hk : 1 ≤ k) :
    coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
      ∑ j ∈ range (n + 1), expansionCoeff K n j * (k : ℚ) ^ j := by
  rw [expansionCoeff_eq_choose]
  exact (existsUnique K n).choose_spec.1.2 m w h k hk

/-- The coefficient of `hⁿ` in `J^k(K)` itself is a polynomial in `k` of degree at most `n + 1`
without constant term: `J^k_n(K) = ∑_{j ≤ n} b_{n,j}(K) k^{j+1}`. -/
theorem coeff_eq_sum {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n k : ℕ) (hk : 1 ≤ k) :
    coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) =
      ∑ j ∈ range (n + 1), expansionCoeff K n j * (k : ℚ) ^ (j + 1) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := spec h n k hk
  rw [div_eq_iff hk0, sum_mul] at h1
  rw [h1]
  exact sum_congr rfl fun j _ => by ring

/-- The double expansion: at `q = e^h` the polynomial `J^k(K)` is the series
`k ∑ₙ (∑_{j ≤ n} b_{n,j}(K) k^j) hⁿ`. -/
theorem expExpansion_eq {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (k : ℕ) (hk : 1 ≤ k) :
    LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w) =
      (k : ℚ) •
        PowerSeries.mk fun n => ∑ j ∈ range (n + 1), expansionCoeff K n j * (k : ℚ) ^ j := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext n
  rw [coeff_smul, coeff_mk, ← spec h n k hk, smul_eq_mul, mul_div_cancel₀ _ hk0]

/-- The coefficients in terms of the coloured Jones polynomial of the knot in the 3-sphere. Let
`J_k(K; q)` be the polynomial `ColoredJones.ofLink` of the image of `K` in the 3-sphere, with the
value `1` on the unknot, a Laurent polynomial in `T = q^{1/4}`. Then the coefficient of `hⁿ` in
`[k] J_k(K; e^h)`, divided by `k`, is `∑_{j ≤ n} b_{n,j}(K) k^j`: no braid word is needed to say
what the `b_{n,j}(K)` are. -/
theorem spec_ofLink
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n k : ℕ)
    (hk : 1 ≤ k) :
    coeff n (LaurentPolynomial.expExpansion (1 / 4)
        (QuantumGroup.qInt ColoredJones.v k * ColoredJones.ofLink K.toSphere k)) / k =
      ∑ j ∈ range (n + 1), expansionCoeff K n j * (k : ℚ) ^ j := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have hm : m ≠ 0 := Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)
  have h1 : QuantumGroup.qInt ColoredJones.v k * ColoredJones.ofLink K.toSphere k =
      LaurentPolynomial.invert (ColoredJones.unnormalized k m w) := by
    rw [ColoredJones.ofLink_eq_invert_normalized hw (Knot.Link.IsotopicB.refl _) k,
      ColoredJones.unnormalized_of_ne_zero k hm, map_mul, ColoredJones.invert_qInt]
  rw [h1, LaurentPolynomial.expExpansion_invert_eq, ← spec hw n k hk]
  norm_num

/-- There are no coefficients beyond the degree `n`: `b_{n,j}(K) = 0` for `j > n`. -/
theorem eq_zero_of_lt
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {n j : ℕ}
    (hj : n < j) : expansionCoeff K n j = 0 := by
  rw [expansionCoeff_eq_choose]
  exact (existsUnique K n).choose_spec.1.1 j hj

/-- One braid word is enough to find the coefficients: if, for a single braid word of the knot
`K`, the coefficient of `hⁿ` in its coloured Jones polynomials, divided by `k`, is
`∑_{j ≤ n} b j k^j` for all `k ≥ 1`, then `b_{n,j}(K) = b j` for `j ≤ n`. -/
theorem eq_of_word {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) {n : ℕ} {b : ℕ → ℚ}
    (hb : ∀ k : ℕ, 1 ≤ k →
      coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
        ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j) {j : ℕ} (hj : j ≤ n) :
    expansionCoeff K n j = b j :=
  eq_of_sum_range_mul_pow_eq n (expansionCoeff K n) b
    (fun k hk => (spec h n k hk).symm.trans (hb k hk)) j hj

/-- The coefficients are invariants of knots: isotopic knots have the same `b_{n,j}`. -/
theorem eq_of_isotopic (h : K.IsotopicB K') (n j : ℕ) :
    expansionCoeff K n j = expansionCoeff K' n j := by
  rcases Nat.lt_or_ge n j with hj | hj
  · rw [eq_zero_of_lt K hj, eq_zero_of_lt K' hj]
  · obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
    obtain ⟨m', w', hw'⟩ := ColoredJones.exists_isClosure_mk K'
    refine eq_of_word hw (fun k hk => ?_) hj
    rw [unnormalized_eq_of_isClosure_of_equivalent hw hw' h.equivalent k]
    exact spec hw' n k hk

/-! ### The colour `1` -/

/-- For the colour `1` the coloured Jones polynomial is `1`, so the coefficients `b_{n,j}(K)`,
`j ≤ n`, add up to `1` for `n = 0` and to `0` for `n ≥ 1`. -/
theorem sum_eq
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    ∑ j ∈ range (n + 1), expansionCoeff K n j = if n = 0 then 1 else 0 := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have hm : m ≠ 0 := Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)
  have h1 := spec hw n 1 le_rfl
  rw [unnormalized_colour_one hm, map_one, coeff_one] at h1
  simpa using h1.symm

/-- Every knot has `b_{0,0} = 1`: at `h = 0` the polynomial `J^k` is the dimension `k`. -/
theorem zero_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    expansionCoeff K 0 0 = 1 := by
  simpa using sum_eq K 0

/-! ### The unknot -/

/-- The coefficients of the unknot, whose polynomial `J^k` is the quantum integer
`[k] = sinh (k h / 2) / sinh (h / 2)`: `J^k / k = 1 + (k² - 1) h² / 24 + …`. -/
theorem unknot :
    expansionCoeff Knot.unknot 0 0 = 1 ∧
      expansionCoeff Knot.unknot 1 0 = 0 ∧ expansionCoeff Knot.unknot 1 1 = 0 ∧
      expansionCoeff Knot.unknot 2 0 = -1 / 24 ∧ expansionCoeff Knot.unknot 2 1 = 0 ∧
      expansionCoeff Knot.unknot 2 2 = 1 / 24 := by
  obtain ⟨s0, s1, s2⟩ := coeff_expHalfSubDivX_low
  obtain ⟨g0, g1, g2⟩ := coeff_hDivExpHalfSub_low
  have e : ∀ n j, j ≤ n → expansionCoeff Knot.unknot n j =
      coeff j expHalfSubDivX * coeff (n - j) hDivExpHalfSub := fun n j hj =>
    eq_of_word ColoredJones.isClosure_mk_nil_unknot (coeff_unnormalized_unknot_div n) hj
  rw [e 0 0 le_rfl, e 1 0 (by norm_num), e 1 1 le_rfl, e 2 0 (by norm_num), e 2 1 (by norm_num),
    e 2 2 le_rfl]
  norm_num [s0, s1, s2, g0, g1, g2]

/-! ### The trefoils -/

/-- The coefficients of the right-handed trefoil up to the degree `3` in `h`:
`J^k / k = 1 - (23/24) (k² - 1) h² + 2 (k² - 1) h³ + …`. They are found from the polynomials of
the colours `1`, `2` and `3` and, in degree `3`, from the vanishing of the top coefficient. -/
theorem rightTrefoil :
    (expansionCoeff Knot.rightTrefoil 1 0 = 0 ∧ expansionCoeff Knot.rightTrefoil 1 1 = 0) ∧
      (expansionCoeff Knot.rightTrefoil 2 0 = 23 / 24 ∧ expansionCoeff Knot.rightTrefoil 2 1 = 0 ∧
        expansionCoeff Knot.rightTrefoil 2 2 = -23 / 24) ∧
      (expansionCoeff Knot.rightTrefoil 3 0 = -2 ∧ expansionCoeff Knot.rightTrefoil 3 1 = 0 ∧
        expansionCoeff Knot.rightTrefoil 3 2 = 2 ∧ expansionCoeff Knot.rightTrefoil 3 3 = 0) := by
  have hcl := ColoredJones.isClosure_mk_cube_rightTrefoil
  have a1 := sum_eq Knot.rightTrefoil 1
  have a2 := sum_eq Knot.rightTrefoil 2
  have a3 := sum_eq Knot.rightTrefoil 3
  have b1 := spec hcl 1 2 (by norm_num)
  have b2 := spec hcl 2 2 (by norm_num)
  have b3 := spec hcl 3 2 (by norm_num)
  have c2 := spec hcl 2 3 (by norm_num)
  have c3 := spec hcl 3 3 (by norm_num)
  rw [coeff_expExpansion_unnormalized_two_trefoil] at b1 b2 b3
  rw [coeff_expExpansion_unnormalized_three_trefoil] at c2 c3
  have hodd : expansionCoeff Knot.rightTrefoil 3 3 = 0 := by
    obtain ⟨b, hb, hbn⟩ := highestOrderPart.exists_coeff_of_isClosure _ _ hcl 3
    have h1 := congrArg (coeff 3) (highestOrderPart.rescale_neg_one_of_isClosure _ _ hcl)
    rw [coeff_rescale, hbn] at h1
    rw [eq_of_word hcl hb le_rfl]
    linarith
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.factorial] at a1 a2 a3 b1 b2 b3 c2 c3
  norm_num at a1 a2 a3 b1 b2 b3 c2 c3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hodd⟩ <;> linarith

/-- The coefficients of the left-handed trefoil in the degree `3`: those of the right-handed
trefoil with the opposite sign. The coefficient `b_{3,2}` tells the two trefoils apart. -/
theorem leftTrefoil :
    expansionCoeff Knot.leftTrefoil 3 0 = 2 ∧ expansionCoeff Knot.leftTrefoil 3 1 = 0 ∧
      expansionCoeff Knot.leftTrefoil 3 2 = -2 ∧ expansionCoeff Knot.leftTrefoil 3 3 = 0 := by
  obtain ⟨-, -, r0, r1, r2, r3⟩ := rightTrefoil
  have hcl := ColoredJones.isClosure_mk_inv_cube_leftTrefoil
  have e : ∀ j, j ≤ 3 → expansionCoeff Knot.leftTrefoil 3 j =
      -expansionCoeff Knot.rightTrefoil 3 j := fun j hj => by
    refine eq_of_word hcl (b := fun j => -expansionCoeff Knot.rightTrefoil 3 j) (fun k hk => ?_) hj
    have h1 := coeff_expExpansion_unnormalized_mirror (-1 / 4) k 1
      [((0 : Fin (1 + 1 - 1)), true), (0, true), (0, true)] 3
    have h2 := spec ColoredJones.isClosure_mk_cube_rightTrefoil 3 k hk
    have h3 : coeff 3 (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k 2
        [((0 : Fin (2 - 1)), false), (0, false), (0, false)])) =
        (-1) ^ 3 * coeff 3 (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k 2
          [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) := h1
    rw [h3, mul_div_assoc, h2, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 le_rfl, r0, r1, r2, r3]
  norm_num

/-! ### The mirror image -/

/-- The mirror image changes `b_{n,j}` by the sign `(-1)ⁿ`: if `K` is a closure of the braid of
a word and `K'` a closure of the braid of the word with every generator exchanged with its
inverse, then `b_{n,j}(K') = (-1)ⁿ b_{n,j}(K)`. -/
theorem mirror {m : ℕ} {w : List (Fin (m + 1 - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (w.map fun x => (x.1, !x.2)))) K') (n j : ℕ) :
    expansionCoeff K' n j = (-1) ^ n * expansionCoeff K n j := by
  rcases Nat.lt_or_ge n j with hj | hj
  · rw [eq_zero_of_lt K hj, eq_zero_of_lt K' hj, mul_zero]
  · refine eq_of_word h' (b := fun j => (-1) ^ n * expansionCoeff K n j) (fun k hk => ?_) hj
    rw [coeff_expExpansion_unnormalized_mirror, mul_div_assoc, spec h n k hk, mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-! ### Finite type -/

/-- The coefficient `b_{n,j}` is an invariant of order at most `n` in the sense of Vassiliev, on
knots given as closed braids. Mark `d > n` crossings of a braid word, so that the word is
`u₀ σ^{±1} u₁ σ^{±1} ⋯ σ^{±1} v` with the marked crossings at the generators `i₀, …, i_{d-1}`;
a choice `ε` of their signs is a resolution of the singular braid with double points at the
marked crossings. If the resolutions close to the knots `K ε`, the alternating sum of the
`b_{n,j}(K ε)` over the `2^d` resolutions is zero. -/
theorem sum_resolutions_eq_zero {m d n : ℕ} (hn : n < d)
    (u : Fin d → List (Fin (m - 1) × Bool)) (i : Fin d → Fin (m - 1))
    (v : List (Fin (m - 1) × Bool))
    (K : (Fin d → Bool) → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ ε, Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk
      ((List.ofFn fun l => u l ++ [(i l, ε l)]).flatten ++ v))) (K ε)) (j : ℕ) :
    ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * expansionCoeff (K ε) n j = 0 := by
  rcases Nat.lt_or_ge n j with hj | hj
  · exact sum_eq_zero fun ε _ => by rw [eq_zero_of_lt (K ε) hj, mul_zero]
  · refine eq_of_sum_range_mul_pow_eq n
      (fun j => ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * expansionCoeff (K ε) n j)
      (fun _ => 0) (fun k hk => ?_) j hj
    have h1 := ColoredJones.sum_resolutions_coeff_unnormalized (-1 / 4) k m hn u i v
    calc ∑ j ∈ range (n + 1),
          (∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * expansionCoeff (K ε) n j) *
            (k : ℚ) ^ j
        = ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) *
            ∑ j ∈ range (n + 1), expansionCoeff (K ε) n j * (k : ℚ) ^ j := by
          simp only [sum_mul, mul_sum, mul_assoc]
          exact sum_comm
      _ = (∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) *
            coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m
              ((List.ofFn fun l => u l ++ [(i l, ε l)]).flatten ++ v)))) / k := by
          rw [sum_div]
          exact sum_congr rfl fun ε _ => by rw [← spec (hK ε) n k hk, mul_div_assoc]
      _ = ∑ j ∈ range (n + 1), (fun _ => (0 : ℚ)) j * (k : ℚ) ^ j := by
          rw [h1]
          simp

/-! ### The Melvin–Morton series -/

/-- The Melvin–Morton series of a knot is the highest order part of the coloured Jones
polynomial of any braid word whose braid has the knot as a closure. -/
theorem series_eq_highestOrderPart {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    series K = highestOrderPart m w := by
  ext n
  rw [series, coeff_mk, highestOrderPart.coeff_word m w n (expansionCoeff K n) (spec h n)]

/-- The Melvin–Morton series is an invariant of knots: isotopic knots have the same series. -/
theorem series_eq_of_isotopic (h : K.IsotopicB K') : series K = series K' := by
  ext n
  rw [series, series, coeff_mk, coeff_mk, eq_of_isotopic h]

/-- The constant term of the Melvin–Morton series of every knot is `1`. -/
theorem constantCoeff_series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    constantCoeff (series K) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, series, coeff_mk, zero_zero]

/-- The Melvin–Morton series of the unknot is `(e^{h/2} - e^{-h/2}) / h`. -/
theorem X_mul_series_unknot :
    X * series Knot.unknot = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ) := by
  rw [series_eq_highestOrderPart ColoredJones.isClosure_mk_nil_unknot,
    highestOrderPart.unknot_word]

/-- The Melvin–Morton series of the unknot starts with `1 + h² / 24`. -/
theorem series_unknot_coeff :
    coeff 0 (series Knot.unknot) = 1 ∧ coeff 1 (series Knot.unknot) = 0 ∧
      coeff 2 (series Knot.unknot) = 1 / 24 := by
  obtain ⟨h0, -, h11, -, -, h22⟩ := unknot
  simp only [series, coeff_mk]
  exact ⟨h0, h11, h22⟩

/-- The Melvin–Morton series of both trefoils starts with `1 - (23/24) h²`, the first terms of
the inverse of the Alexander–Conway power series `1 + (23/24) h² + …` of the trefoil; the third
coefficient vanishes. -/
theorem series_trefoil_coeff :
    (coeff 0 (series Knot.rightTrefoil) = 1 ∧ coeff 1 (series Knot.rightTrefoil) = 0 ∧
        coeff 2 (series Knot.rightTrefoil) = -23 / 24 ∧ coeff 3 (series Knot.rightTrefoil) = 0) ∧
      coeff 2 (series Knot.leftTrefoil) = -23 / 24 ∧ coeff 3 (series Knot.leftTrefoil) = 0 := by
  obtain ⟨⟨-, h11⟩, ⟨-, -, h22⟩, -, -, -, h33⟩ := rightTrefoil
  obtain ⟨-, -, -, l33⟩ := leftTrefoil
  have hl := mirror (K := Knot.rightTrefoil) (K' := Knot.leftTrefoil) (m := 1)
    (w := [((0 : Fin (1 + 1 - 1)), true), (0, true), (0, true)])
    ColoredJones.isClosure_mk_cube_rightTrefoil ColoredJones.isClosure_mk_inv_cube_leftTrefoil 2 2
  simp only [series, coeff_mk]
  refine ⟨⟨zero_zero _, h11, h22, h33⟩, ?_, l33⟩
  rw [hl, h22]
  norm_num

/-- The Melvin–Morton series of a knot is an even series in `h`. -/
theorem rescale_neg_one_series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    rescale (-1 : ℚ) (series K) = series K := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  rw [series_eq_highestOrderPart hw, highestOrderPart.rescale_neg_one_of_isClosure w K hw]

/-- The Melvin–Morton series does not tell a knot from its mirror image: if `K` is a closure of
the braid of a word and `K'` a closure of the braid of the word with every generator exchanged
with its inverse, the two series agree. -/
theorem series_mirror {m : ℕ} {w : List (Fin (m + 1 - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (w.map fun x => (x.1, !x.2)))) K') :
    series K' = series K := by
  have h1 : series K' = rescale (-1 : ℚ) (series K) := by
    ext n
    rw [coeff_rescale, series, series, coeff_mk, coeff_mk, mirror h h']
  rw [h1, rescale_neg_one_series]

/-- The Melvin–Morton theorem for a knot given as a closed braid: the Melvin–Morton series of the
knot is the inverse of the Alexander–Conway power series of the braid, `MM(K) · A(K) = 1`. -/
theorem series_mul_alexanderConwaySeries {m : ℕ} [NeZero m] {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    series K * alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
  rw [series_eq_highestOrderPart h, highestOrderPart_mul_alexanderConwaySeries h]

/-- The Melvin–Morton series is a power series invariant of finite type: its coefficient of `hⁿ`
is an invariant of order at most `n` on knots given as closed braids. Its alternating sum over
the `2^d` resolutions `K ε` of a singular braid with `d > n` double points is zero. -/
theorem sum_resolutions_coeff_series_eq_zero {m d n : ℕ} (hn : n < d)
    (u : Fin d → List (Fin (m - 1) × Bool)) (i : Fin d → Fin (m - 1))
    (v : List (Fin (m - 1) × Bool))
    (K : (Fin d → Bool) → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ ε, Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk
      ((List.ofFn fun l => u l ++ [(i l, ε l)]).flatten ++ v))) (K ε)) :
    ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * coeff n (series (K ε)) = 0 := by
  simp only [series, coeff_mk]
  exact sum_resolutions_eq_zero hn u i v K hK n

end MelvinMorton.KnotSanity

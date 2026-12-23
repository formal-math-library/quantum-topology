import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Canon.Lemmas.MelvinMorton.SymbolRing
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# From the normalised to the unnormalised Melvin–Morton expansion

The coloured Jones polynomial with value `[k]` on the unknot is `[k]` times the normalised one.
At `q = e^h` the quantum integer `[k]` is `k` times `sinh (k h / 2) / (k h / 2)` divided by
`sinh (h / 2) / (h / 2)`, and both factors are degree-filtered series in the sense of
`MelvinMorton.degreeFiltered`.  Hence an expansion `∑ b n j N^j hⁿ` of the normalised family
gives one for the unnormalised family divided by `k`, and the series of the top coefficients
gets multiplied by `(e^{h/2} - e^{-h/2}) / h`.

## Main definitions

* `MelvinMorton.ofCoeffs b`: the degree-filtered series `∑ₙ (∑_{j ≤ n} b n j νʲ) hⁿ`.
* `MelvinMorton.rescaleNu g`: the degree-filtered series `g(ν h)`.
* `MelvinMorton.constNu g`: the series `g(h)`, constant in `ν`, as a degree-filtered series.

## Main statements

* `MelvinMorton.expExpansion_qInt`: the expansion of `[k]` at `q = e^h`.
* `MelvinMorton.exists_coeff_qInt_mul_div_eq_sum`: the passage from the normalised to the
  unnormalised expansion.
* `MelvinMorton.eq_of_forall_sum_mul_pow_eq`: the coefficients `b n j` are determined by the
  family.
* `MelvinMorton.eq_of_expansion_eq`: two families with the same expansions have the same
  inverse of the series of top coefficients.
* `MelvinMorton.exists_coeff_unnormalized_of_isClosure`: the expansion at `T = e^{-h/4}` of the
  coloured Jones polynomials, with value `[k]` on the unknot, of a braid word whose closure is
  a knot, and the inverse of the series of its top coefficients.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-! ### Degree-filtered series with given coefficients -/

/-- The degree-filtered series `∑ₙ (∑_{j ≤ n} b n j νʲ) hⁿ` with prescribed coefficients. -/
noncomputable def ofCoeffs (b : ℕ → ℕ → ℚ) : degreeFiltered :=
  ⟨PowerSeries.mk fun n =>
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (b n j) * Polynomial.X ^ j, by
    intro n
    rw [coeff_mk]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

/-- Evaluating `ν = c` in the series with coefficients `b`. -/
theorem evalNu_ofCoeffs (c : ℚ) (b : ℕ → ℕ → ℚ) :
    evalNu c (ofCoeffs b) =
      PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b n j * c ^ j := by
  ext n
  rw [coeff_evalNu, coeff_mk]
  change Polynomial.eval c (coeff n (PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (b n j) * Polynomial.X ^ j)) = _
  rw [coeff_mk, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- The symbol of the series with coefficients `b` is the series of the `b n n`. -/
theorem symbolHom_ofCoeffs (b : ℕ → ℕ → ℚ) :
    symbolHom (ofCoeffs b) = PowerSeries.mk fun n => b n n := by
  ext n
  rw [coeff_symbolHom, coeff_mk]
  change (coeff n (PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (b n j) * Polynomial.X ^ j)).coeff n = _
  rw [coeff_mk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) n, if_pos (Finset.self_mem_range_succ n)]

/-- The coefficients of the evaluation at `ν = c` of a degree-filtered series, as a sum over
the coefficients of its polynomials. -/
theorem coeff_evalNu_eq_sum (c : ℚ) (f : degreeFiltered) (n : ℕ) :
    coeff n (evalNu c f) =
      ∑ j ∈ Finset.range (n + 1),
        (coeff n (f : PowerSeries (Polynomial ℚ))).coeff j * c ^ j := by
  rw [coeff_evalNu]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (f.2 n)) c

/-- The degree-filtered series `g(ν h) = ∑ gₙ νⁿ hⁿ`, for a series `g = ∑ gₙ hⁿ`. -/
noncomputable def rescaleNu (g : PowerSeries ℚ) : degreeFiltered :=
  ⟨PowerSeries.mk fun n => Polynomial.C (coeff n g) * Polynomial.X ^ n, by
    intro n
    rw [coeff_mk]
    exact Polynomial.natDegree_C_mul_X_pow_le _ _⟩

/-- Evaluating `ν = c` in `g(ν h)` gives `g(c h)`. -/
theorem evalNu_rescaleNu (c : ℚ) (g : PowerSeries ℚ) :
    evalNu c (rescaleNu g) = rescale c g := by
  ext n
  rw [coeff_evalNu, coeff_rescale]
  change Polynomial.eval c (coeff n (PowerSeries.mk fun n =>
    Polynomial.C (coeff n g) * Polynomial.X ^ n)) = _
  rw [coeff_mk, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_comm]

/-- The symbol of `g(ν h)` is `g`. -/
theorem symbolHom_rescaleNu (g : PowerSeries ℚ) : symbolHom (rescaleNu g) = g := by
  ext n
  rw [coeff_symbolHom]
  change (coeff n (PowerSeries.mk fun n =>
    Polynomial.C (coeff n g) * Polynomial.X ^ n)).coeff n = _
  rw [coeff_mk, Polynomial.coeff_C_mul_X_pow, if_pos rfl]

/-- A series `g(h)` with rational coefficients, constant in `ν`, as a degree-filtered
series. -/
noncomputable def constNu (g : PowerSeries ℚ) : degreeFiltered :=
  ⟨PowerSeries.map Polynomial.C g, by
    intro n
    rw [coeff_map, Polynomial.natDegree_C]
    exact Nat.zero_le n⟩

/-- Evaluating `ν = c` in a series that is constant in `ν` does not change it. -/
theorem evalNu_constNu (c : ℚ) (g : PowerSeries ℚ) : evalNu c (constNu g) = g := by
  ext n
  rw [coeff_evalNu]
  change Polynomial.eval c (coeff n (PowerSeries.map Polynomial.C g)) = _
  rw [coeff_map, Polynomial.eval_C]

/-- The symbol of a series that is constant in `ν` is its constant coefficient. -/
theorem symbolHom_constNu (g : PowerSeries ℚ) :
    symbolHom (constNu g) = PowerSeries.C (constantCoeff g) := by
  ext n
  rw [coeff_symbolHom, coeff_C]
  change (coeff n (PowerSeries.map Polynomial.C g)).coeff n = _
  rw [coeff_map, Polynomial.coeff_C]
  split_ifs with h
  · rw [h, coeff_zero_eq_constantCoeff_apply]
  · rfl

/-! ### The quantum integers at `q = e^h` -/

/-- The expansion at `T = e^{h/4}` sends the unit `v = T²` to `e^{h/2}`. -/
theorem map_expExpansion_v :
    Units.map (LaurentPolynomial.expExpansion (1 / 4) : LaurentPolynomial ℤ →* PowerSeries ℚ)
      ColoredJones.v = expUnitB (1 / 2) := by
  apply Units.ext
  change LaurentPolynomial.expExpansion (1 / 4) (LaurentPolynomial.T 2) = _
  rw [LaurentPolynomial.expExpansion_T_eq_expUnit]
  congr 2
  norm_num

/-- The expansion of the quantum integer `[k]` at `q = e^h`, times `e^{h/2} - e^{-h/2}`, is
`e^{k h/2} - e^{-k h/2}`. -/
theorem expHalfSub_mul_expExpansion_qInt (k : ℤ) :
    expHalfSub * LaurentPolynomial.expExpansion (1 / 4) (QuantumGroup.qInt ColoredJones.v k) =
      rescale (k : ℚ) expHalfSub := by
  have e1 : expUnitB ((k : ℚ) * (1 / 2)) = expUnitB ((k : ℚ) / 2) := by
    congr 1
    ring
  have e2 : expUnitB (((-k : ℤ) : ℚ) * (1 / 2)) = (expUnitB ((k : ℚ) / 2))⁻¹ := by
    rw [← expUnit_neg]
    congr 1
    push_cast
    ring
  rw [rescale_expHalfSub, QuantumGroup.map_qInt, map_expExpansion_v, expHalfSub_eq_expUnit_sub,
    QuantumGroup.sub_inv_mul_qInt, expUnit_zpow, expUnit_zpow, e1, e2]

/-- The expansion of the quantum integer `[k]` at `q = e^h` is `k` times
`sinh (k h / 2) / (k h / 2)` times the inverse of `sinh (h / 2) / (h / 2)`. -/
theorem expExpansion_qInt (k : ℤ) :
    LaurentPolynomial.expExpansion (1 / 4) (QuantumGroup.qInt ColoredJones.v k) =
      PowerSeries.C (k : ℚ) * rescale (k : ℚ) expHalfSubDivX * hDivExpHalfSub := by
  set q := LaurentPolynomial.expExpansion (1 / 4) (QuantumGroup.qInt ColoredJones.v k) with hq
  have h1 : X * (expHalfSubDivX * q) =
      X * (PowerSeries.C (k : ℚ) * rescale (k : ℚ) expHalfSubDivX) := by
    rw [← mul_assoc, X_mul_expHalfSubDivX, hq, expHalfSub_mul_expExpansion_qInt,
      ← X_mul_expHalfSubDivX, map_mul, rescale_X]
    ring
  have h2 := mul_left_cancel₀ X_ne_zero h1
  calc q = (expHalfSubDivX * q) * hDivExpHalfSub := by
        rw [mul_right_comm, expHalfSubDivX_mul_hDivExpHalfSub, one_mul]
    _ = _ := by rw [h2]

/-! ### The transfer of expansions -/

/-- **From the normalised to the unnormalised expansion.**  Let the series `J N`, `N ≥ 1`,
have coefficients of `hⁿ` that are polynomials `∑_{j ≤ n} b n j N^j` in `N`.  Then the
coefficient of `hⁿ` in `[k] · J k`, with `[k]` the quantum integer at `q = e^h`, is `k` times a
polynomial `∑_{j ≤ n} b' n j k^j` in `k`, and the series of the top coefficients `b' n n` is
`(e^{h/2} - e^{-h/2}) / h` times the series of the `b n n`. -/
theorem exists_coeff_qInt_mul_div_eq_sum (J : ℕ → PowerSeries ℚ) (b : ℕ → ℕ → ℚ)
    (hb : ∀ N : ℕ, 1 ≤ N →
      J N = PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j) :
    ∃ b' : ℕ → ℕ → ℚ,
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
        coeff n (LaurentPolynomial.expExpansion (1 / 4)
            (QuantumGroup.qInt ColoredJones.v k) * J k) / k =
          ∑ j ∈ Finset.range (n + 1), b' n j * (k : ℚ) ^ j) ∧
      PowerSeries.mk (fun n => b' n n) = expHalfSubDivX * PowerSeries.mk fun n => b n n := by
  set Φ : degreeFiltered := rescaleNu expHalfSubDivX * constNu hDivExpHalfSub * ofCoeffs b
    with hΦ
  refine ⟨fun n j => (coeff n (Φ : PowerSeries (Polynomial ℚ))).coeff j, ?_, ?_⟩
  · intro k hk n
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hE : evalNu (k : ℚ) Φ = rescale (k : ℚ) expHalfSubDivX * hDivExpHalfSub * J k := by
      rw [hΦ, map_mul, map_mul, evalNu_rescaleNu, evalNu_constNu, evalNu_ofCoeffs, ← hb k hk]
    have h1 := expExpansion_qInt (k : ℤ)
    rw [Int.cast_natCast] at h1
    rw [← coeff_evalNu_eq_sum, hE, h1, mul_assoc, mul_assoc, coeff_C_mul, mul_div_assoc,
      mul_comm, div_mul_cancel₀ _ hk0, mul_assoc]
  · have h1 : PowerSeries.mk (fun n => (coeff n (Φ : PowerSeries (Polynomial ℚ))).coeff n) =
        symbolHom Φ := by
      ext n
      rw [coeff_mk, coeff_symbolHom]
    rw [h1, hΦ, map_mul, map_mul, symbolHom_rescaleNu, symbolHom_constNu,
      symbolHom_ofCoeffs, constantCoeff_hDivExpHalfSub, map_one, mul_one]

/-! ### Uniqueness of the coefficients -/

/-- Two polynomial expressions `∑_{j ≤ n} a j N^j` that agree for all integers `N ≥ 1` have
the same coefficients. -/
theorem eq_of_forall_sum_mul_pow_eq {n : ℕ} {a a' : ℕ → ℚ}
    (h : ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.range (n + 1), a j * (N : ℚ) ^ j =
        ∑ j ∈ Finset.range (n + 1), a' j * (N : ℚ) ^ j)
    {j : ℕ} (hj : j ≤ n) : a j = a' j := by
  set P : Polynomial ℚ :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.C (a i - a' i) * Polynomial.X ^ i with hP
  have hroot : ∀ N : ℕ, P.IsRoot ((N : ℚ) + 1) := by
    intro N
    have h1 := h (N + 1) (Nat.le_add_left 1 N)
    rw [Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast h1
  have hinj : Function.Injective fun N : ℕ => (N : ℚ) + 1 := by
    intro x y hxy
    exact_mod_cast add_right_cancel hxy
  have h0 : P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem hinj hroot)
  have h2 : P.coeff j = a j - a' j := by
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) j,
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  rw [h0, Polynomial.coeff_zero] at h2
  exact sub_eq_zero.mp h2.symm

/-- Two families of series with the same members for all `N ≥ 1`, each with an expansion
`∑ₙ ∑_{j ≤ n} b n j N^j hⁿ` whose series of top coefficients is inverse to a given series,
have the same inverse series. -/
theorem eq_of_expansion_eq {J J' : ℕ → PowerSeries ℚ} {D D' : PowerSeries ℚ}
    {b b' : ℕ → ℕ → ℚ}
    (hb : ∀ N : ℕ, 1 ≤ N →
      J N = PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j)
    (hD : PowerSeries.mk (fun n => b n n) * D = 1)
    (hb' : ∀ N : ℕ, 1 ≤ N →
      J' N = PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), b' n j * (N : ℚ) ^ j)
    (hD' : PowerSeries.mk (fun n => b' n n) * D' = 1)
    (hJ : ∀ N : ℕ, 1 ≤ N → J' N = J N) : D' = D := by
  have h1 : PowerSeries.mk (fun n => b' n n) = PowerSeries.mk fun n => b n n := by
    ext n
    rw [coeff_mk, coeff_mk]
    refine eq_of_forall_sum_mul_pow_eq (n := n) (fun N hN => ?_) le_rfl
    have h2 := congrArg (coeff n) (hJ N hN)
    rwa [hb N hN, hb' N hN, coeff_mk, coeff_mk] at h2
  rw [h1] at hD'
  calc D' = (PowerSeries.mk (fun n => b n n) * D) * D' := by rw [hD, one_mul]
    _ = (PowerSeries.mk (fun n => b n n) * D') * D := by ring
    _ = D := by rw [hD', one_mul]

/-! ### The expansion of a knot in the variable `q` with `q⁻¹ = T⁴` -/

/-- **The Melvin–Morton expansion at `T = e^{-h/4}`.**  For a braid word whose closure is a
knot, the coefficient of `hⁿ` in the expansion at `T = e^{-h/4}` of the coloured Jones
polynomial with value `[k]` on the unknot, divided by `k`, is a polynomial
`∑_{j ≤ n} b n j k^j` in `k`, and the series of the top coefficients `b n n` is inverse to the
Alexander–Conway power series of the braid.  The coefficients are those of the expansion at
`T = e^{h/4}` with the signs `(-1)ⁿ`, and the Alexander–Conway series is even. -/
theorem exists_coeff_unnormalized_of_isClosure {m : ℕ} [NeZero m]
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ b : ℕ → ℕ → ℚ,
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
        coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
          ∑ j ∈ Finset.range (n + 1), b n j * (k : ℚ) ^ j) ∧
      PowerSeries.mk (fun n => b n n) *
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
  obtain ⟨b, hb, hD⟩ := exists_coeff_normalized_of_isClosure w K h
  obtain ⟨b', hb', hMM⟩ := exists_coeff_qInt_mul_div_eq_sum
    (fun N => LaurentPolynomial.expExpansion (1 / 4) (ColoredJones.normalized N m w)) b hb
  have hm : m ≠ 0 := (ColoredJones.isCycleOn_of_isClosure w K h).1.ne'
  refine ⟨fun n j => (-1) ^ n * b' n j, fun k hk n => ?_, ?_⟩
  · have h1 := hb' k hk n
    rw [← map_mul] at h1
    rw [show (-1 / 4 : ℚ) = -1 * (1 / 4) by norm_num, ← LaurentPolynomial.rescale_expExpansion,
      coeff_rescale, ColoredJones.unnormalized_of_ne_zero k hm, mul_div_assoc, h1,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h1 : PowerSeries.mk (fun n => (-1) ^ n * b' n n) =
        rescale (-1 : ℚ) (PowerSeries.mk fun n => b' n n) := by
      ext n
      rw [coeff_rescale, coeff_mk, coeff_mk]
    have h2 : PowerSeries.mk (fun n => b' n n) *
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
      rw [hMM, alexanderConwaySeries_eq_of_isClosure w K h]
      calc expHalfSubDivX * PowerSeries.mk (fun n => b n n) *
            (hDivExpHalfSub * LaurentPolynomial.expExpansion 1
              (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))
          = (expHalfSubDivX * hDivExpHalfSub) * (PowerSeries.mk (fun n => b n n) *
              LaurentPolynomial.expExpansion 1
                (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)))) := by ring
        _ = 1 := by rw [expHalfSubDivX_mul_hDivExpHalfSub, hD, one_mul]
    have h3 := congrArg (rescale (-1 : ℚ)) h2
    rwa [map_mul, map_one, rescale_neg_one_alexanderConwaySeries_of_isClosure w K h, ← h1] at h3

end MelvinMorton

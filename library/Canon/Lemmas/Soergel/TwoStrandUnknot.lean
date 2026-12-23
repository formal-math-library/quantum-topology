import Canon.Lemmas.Soergel.TwoStrandPowers

/-!
# The torus links on two strands in terms of the unknot

The ranks of the triply graded homology of the braid words `σ_1^n` on two strands, in the
normalisation of Hogancamp and Mellit, in every tridegree and over any commutative ring, written
as sums of ranks of shifted copies of the homology of the unknot (the identity braid on one
strand) and, for even `n`, of one copy of the homology of the unlink of two components.

* `Soergel.TwoStrand.finrank_HHH_rouquierHM_replicate_odd`: the torus knot `T(2, 2 r + 1)` has
  the homology of `2 r + 1` shifted copies of the unknot.
* `Soergel.TwoStrand.finrank_HHH_rouquierHM_replicate_even`: the torus link `T(2, 2 r + 2)` has
  the homology of `2 r + 2` shifted copies of the unknot and one shifted copy of the unlink.
* `Soergel.TwoStrand.finrank_HHH_rouquierHM_hopf`,
  `Soergel.TwoStrand.finrank_HHH_rouquierHM_trefoil`: the Hopf link and the trefoil.
-/

namespace Soergel

namespace TwoStrand

open BimoduleComplex Crossing

variable (k : Type) [CommRing k] [Nontrivial k]

/-- The ranks of the triply graded homology of the polynomial ring in one variable: the unknot,
with Poincaré series `(1 + a) / (1 - q)` in `q = Q²`, `a = A Q⁻²`. -/
theorem finrank_HHH_regular_one_eq (a j b : ℤ) :
    Module.finrank k (HHH (regular k 1) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 := by
  rw [HHH.finrank_regular_eq]
  by_cases h : b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a
  · obtain ⟨hb, hj, ha, hev⟩ := h
    rw [if_pos (⟨hb, by omega, ha, hev⟩ : b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a),
      if_pos ⟨hb, hj, ha, hev⟩, Nat.multichoose_one, mul_one]
    rcases hj with rfl | rfl <;> rfl
  · rw [if_neg h]
    by_cases h' : b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a
    · rw [if_pos h', Nat.choose_eq_zero_of_lt, zero_mul]
      have hj : ¬(j = 0 ∨ j = 1) := fun hj => h ⟨h'.1, hj, h'.2.2⟩
      have := h'.2.1
      omega
    · rw [if_neg h']

/-- A positive crossing on two strands has the triply graded homology of the unknot: the second
Markov move, in ranks. -/
theorem finrank_HHH_positiveHM_eq_regular (a j b : ℤ) :
    Module.finrank k (HHH (positiveHM k 2 0) a j b) =
      Module.finrank k (HHH (regular k 1) a j b) := by
  rw [finrank_HHH_positiveHM, finrank_HHH_regular_one_eq]

/-- Splitting off the first term of a sum over the shifts `Q^(4 l) T^(-2 l)`. -/
theorem sum_range_succ_shift (f : ℤ → ℤ → ℕ) (r : ℕ) (a b : ℤ) :
    ∑ l ∈ Finset.range (r + 1), f (a - 4 * l) (b + 2 * l) =
      f a b + ∑ l ∈ Finset.range r, f (a - 4 - 4 * l) (b + 2 + 2 * l) := by
  have e₁ : ∀ l : ℕ, a - 4 * ((l + 1 : ℕ) : ℤ) = a - 4 - 4 * (l : ℤ) := fun l => by
    push_cast
    ring
  have e₂ : ∀ l : ℕ, b + 2 * ((l + 1 : ℕ) : ℤ) = b + 2 + 2 * (l : ℤ) := fun l => by
    push_cast
    ring
  rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, mul_zero, sub_zero, add_zero, add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [e₁ l, e₂ l])

/-- The ranks of the triply graded homology of the minimal complexes with an odd number of
terms `B` on two strands, as sums of ranks of shifted copies of the homology of the unknot. -/
theorem finrank_HHH_minimalTower_even (r : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) (2 * r)).total a j b) =
      ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) j (b + 2 * l)) +
        ∑ l ∈ Finset.range r,
          Module.finrank k (HHH (regular k 1) (a - 4 * l) (j - 1) (b + 2 * l + 2)) := by
  induction r generalizing a b with
  | zero =>
    rw [Nat.mul_zero, finrank_HHH_minimalTower_zero, finrank_HHH_positiveHM_eq_regular,
      Finset.sum_range_one, Finset.sum_range_zero, Nat.cast_zero, mul_zero, mul_zero, sub_zero,
      add_zero, add_zero]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 from by ring, finrank_HHH_minimalTower_add_two, ih,
      finrank_HHH_positiveHM_eq_regular, finrank_HHH_positiveHM_eq_regular,
      sum_range_succ_shift (fun a' b' => Module.finrank k (HHH (regular k 1) a' j b')) (r + 1),
      sum_range_succ_shift
        (fun a' b' => Module.finrank k (HHH (regular k 1) a' (j - 1) (b' + 2))) r]
    ring

/-- The ranks of the triply graded homology of the minimal complexes with an even number of
terms `B` on two strands, as sums of ranks of shifted copies of the homology of the unknot and
of one shifted copy of the homology of the unlink of two components. -/
theorem finrank_HHH_minimalTower_odd (r : ℕ) (a j b : ℤ) :
    Module.finrank k
        (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) (2 * r + 1)).total a j b) =
      ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) j (b + 2 * l)) +
        ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) (j - 1) (b + 2 * l + 2)) +
        Module.finrank k (HHH (regular k 2) (a - 4 * (r + 1 : ℕ)) j (b + 2 * (r + 1 : ℕ))) := by
  induction r generalizing a b with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, finrank_HHH_minimalTower_one,
      finrank_HHH_positiveHM_eq_regular, finrank_HHH_positiveHM_eq_regular,
      Finset.sum_range_one, Finset.sum_range_one, Nat.cast_zero, mul_zero, mul_zero, sub_zero,
      add_zero, Nat.cast_one, mul_one, mul_one]
  | succ r ih =>
    have e₁ : a - 4 - 4 * ((r + 1 : ℕ) : ℤ) = a - 4 * ((r + 1 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    have e₂ : b + 2 + 2 * ((r + 1 : ℕ) : ℤ) = b + 2 * ((r + 1 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 from by ring, finrank_HHH_minimalTower_add_two, ih,
      finrank_HHH_positiveHM_eq_regular, finrank_HHH_positiveHM_eq_regular,
      sum_range_succ_shift (fun a' b' => Module.finrank k (HHH (regular k 1) a' j b')) (r + 1),
      sum_range_succ_shift
        (fun a' b' => Module.finrank k (HHH (regular k 1) a' (j - 1) (b' + 2))) (r + 1),
      e₁, e₂]
    ring

/-- **The torus knots on two strands.** The triply graded homology of the braid word
`σ_1^(2 r + 1)` on two strands, whose closure is the torus knot `T(2, 2 r + 1)`, has in every
tridegree the rank of `2 r + 1` shifted copies of the homology of the unknot: the copies
`Q^(4 l) T^(-2 l)` for `0 ≤ l ≤ r` and `Q^(4 l) A T^(-2 l - 2)` for `0 ≤ l < r`. -/
theorem finrank_HHH_rouquierHM_replicate_odd (r : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 (List.replicate (2 * r + 1) (0, true))) a j b) =
      ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) j (b + 2 * l)) +
        ∑ l ∈ Finset.range r,
          Module.finrank k (HHH (regular k 1) (a - 4 * l) (j - 1) (b + 2 * l + 2)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_HHH_rouquierHM_replicate k (2 * r) a j b
  rw [e.finrank_eq, finrank_HHH_minimalTower_even]

/-- **The torus links on two strands with two components.** The triply graded homology of the
braid word `σ_1^(2 r + 2)` on two strands, whose closure is the torus link `T(2, 2 r + 2)`, has
in every tridegree the rank of `2 r + 2` shifted copies of the homology of the unknot, namely
`Q^(4 l) T^(-2 l)` and `Q^(4 l) A T^(-2 l - 2)` for `0 ≤ l ≤ r`, and of the copy
`Q^(4 r + 4) T^(-2 r - 2)` of the homology of the unlink of two components. -/
theorem finrank_HHH_rouquierHM_replicate_even (r : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 (List.replicate (2 * r + 2) (0, true))) a j b) =
      ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) j (b + 2 * l)) +
        ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) (j - 1) (b + 2 * l + 2)) +
        Module.finrank k (HHH (regular k 2) (a - 4 * (r + 1 : ℕ)) j (b + 2 * (r + 1 : ℕ))) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_HHH_rouquierHM_replicate k (2 * r + 1) a j b
  rw [e.finrank_eq, finrank_HHH_minimalTower_odd]

/-- **The Hopf link.** The triply graded homology of the braid word `σ_1²` on two strands has
in every tridegree the rank of the sum of the homology of the unknot, of its shift by `A T⁻²`
and of the homology of the unlink of two components shifted by `Q⁴ T⁻²`. -/
theorem finrank_HHH_rouquierHM_hopf (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true), (0, true)]) a j b) =
      Module.finrank k (HHH (regular k 1) a j b) +
        Module.finrank k (HHH (regular k 1) a (j - 1) (b + 2)) +
        Module.finrank k (HHH (regular k 2) (a - 4) j (b + 2)) := by
  have e₁ : a - 4 * ((0 : ℕ) : ℤ) = a := by simp
  have e₂ : b + 2 * ((0 : ℕ) : ℤ) = b := by simp
  have e₃ : a - 4 * ((0 + 1 : ℕ) : ℤ) = a - 4 := by simp
  have e₄ : b + 2 * ((0 + 1 : ℕ) : ℤ) = b + 2 := by simp
  have h := finrank_HHH_rouquierHM_replicate_even k 0 a j b
  rw [Finset.sum_range_one, Finset.sum_range_one, e₁, e₂, e₃, e₄] at h
  exact h

/-- **The trefoil.** The triply graded homology of the braid word `σ_1³` on two strands has in
every tridegree the rank of three shifted copies of the homology of the unknot, with the shifts
`1`, `Q⁴ T⁻²` and `A T⁻²`. -/
theorem finrank_HHH_rouquierHM_trefoil (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true), (0, true), (0, true)]) a j b) =
      Module.finrank k (HHH (regular k 1) a j b) +
        Module.finrank k (HHH (regular k 1) (a - 4) j (b + 2)) +
        Module.finrank k (HHH (regular k 1) a (j - 1) (b + 2)) := by
  have e₁ : a - 4 * ((0 : ℕ) : ℤ) = a := by simp
  have e₂ : b + 2 * ((0 : ℕ) : ℤ) = b := by simp
  have e₃ : a - 4 * ((1 : ℕ) : ℤ) = a - 4 := by simp
  have e₄ : b + 2 * ((1 : ℕ) : ℤ) = b + 2 := by simp
  have h := finrank_HHH_rouquierHM_replicate_odd k 1 a j b
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one, e₁, e₂, e₃, e₄]
    at h
  exact h

end TwoStrand

end Soergel

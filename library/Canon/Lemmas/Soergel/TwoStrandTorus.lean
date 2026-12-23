import Canon.Lemmas.Soergel.TwoStrandTower
import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Lemmas.TorusLinkHomology.TwoStrand
import Canon.Lemmas.Braid.Torus

/-!
# The triply graded homology of the torus links on two strands

The ranks of the triply graded homology of the minimal complexes of the braids `σ_1ⁿ` on two
strands, over any commutative ring, are the coefficients of the expansions of the values
`p(00, 0ⁿ)` of the family of Hogancamp and Mellit: both satisfy the same recursion in steps of
two, `X_(n+2) = U + A T⁻² U + Q⁴ T⁻² X_n`, where `U` is the graded rank of the unknot, and they
agree for the unlink of two components and for the unknot.

* `Soergel.TwoStrand.finrank_HHH_positiveHM_eq_expansionCoeff`,
  `Soergel.TwoStrand.finrank_HHH_regular_eq_expansionCoeff`: the unknot and the unlink.
* `Soergel.TwoStrand.finrank_HHH_minimalTower_eq_expansionCoeff`: the minimal complexes.
* `Soergel.TwoStrand.finrank_HHH_rouquierHM_replicate`: the Rouquier complex of the word `σ_1ⁿ`,
  which is homotopy equivalent to the minimal complex.
* `Soergel.TwoStrand.finrank_HHH_rouquierHM_of_mk_eq`: every braid word on two strands that
  represents the torus braid with `n` twists, over any commutative ring.
* `Soergel.TwoStrand.finrank_HHH_rouquierHM_torusBraid_two`: the theorem of Hogancamp and Mellit
  on the triply graded homology of the torus links `T(2, n)`, over the integers.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Crossing HogancampMellit

namespace TwoStrand

variable (k : Type) [CommRing k] [Nontrivial k]

/-- The ranks of the triply graded homology of one positive crossing on two strands are the
coefficients of the expansion of `(1 + a) / (1 - q)`, the graded rank of the unknot. -/
theorem finrank_HHH_positiveHM_eq_expansionCoeff (i j b : ℤ) :
    (Module.finrank k (HHH (positiveHM k 2 0) i j b) : ℚ) =
      expansionCoeff ((1 + a) / (1 - q)) i j b := by
  have h := expansionCoeff_unknot_pow 1 i j b
  rw [pow_one] at h
  rw [h, finrank_HHH_positiveHM]
  by_cases h1 : b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 * j ∧ Even i
  · obtain ⟨hb, hj, hi, he⟩ := h1
    rw [if_pos ⟨hb, hj, hi, he⟩, if_pos ⟨hb, by omega, hi, he⟩]
    rcases hj with rfl | rfl <;> simp [Nat.multichoose_one]
  · rw [if_neg h1]
    by_cases h2 : b = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i
    · rw [if_pos h2]
      have hj : 1 < j.toNat := by
        have := h2.2.1
        have : ¬(j = 0 ∨ j = 1) := fun h' => h1 ⟨h2.1, h', h2.2.2⟩
        omega
      rw [Nat.choose_eq_zero_of_lt hj]
      simp
    · rw [if_neg h2]
      simp

/-- The ranks of the triply graded homology of the polynomial ring in two variables are the
coefficients of the expansion of `((1 + a) / (1 - q))²`, the graded rank of the unlink of two
components. -/
theorem finrank_HHH_regular_eq_expansionCoeff (i j b : ℤ) :
    (Module.finrank k (HHH (regular k 2) i j b) : ℚ) =
      expansionCoeff (((1 + a) / (1 - q)) ^ 2) i j b := by
  rw [expansionCoeff_unknot_pow, HHH.finrank_regular_eq]
  split_ifs <;> simp

/-- **The torus links on two strands.** Over any commutative ring, the rank of the triply graded
homology of the minimal complex `B → ⋯ → B → R` with `m + 1` terms `B` on two strands in the
tridegree `Q^i A^j T^b` is the coefficient of that monomial in the expansion of the value
`p(00, 0ᵐ⁺¹)` of the family of Hogancamp and Mellit. -/
theorem finrank_HHH_minimalTower_eq_expansionCoeff (m : ℕ) (i j b : ℤ) :
    (Module.finrank k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m).total i j b) : ℚ) =
      expansionCoeff (poly [false, false] (List.replicate (m + 1) false)) i j b := by
  induction m using Nat.twoStepInduction generalizing i j b with
  | zero =>
    rw [finrank_HHH_minimalTower_zero, finrank_HHH_positiveHM_eq_expansionCoeff,
      poly_pair_false_singleton]
  | one =>
    rw [finrank_HHH_minimalTower_one, expansionCoeff_poly_pair_false_add_two, Nat.cast_add,
      Nat.cast_add, finrank_HHH_positiveHM_eq_expansionCoeff,
      finrank_HHH_positiveHM_eq_expansionCoeff, finrank_HHH_regular_eq_expansionCoeff,
      poly_pair_false_nil]
  | more m ih _ =>
    rw [finrank_HHH_minimalTower_add_two, expansionCoeff_poly_pair_false_add_two, Nat.cast_add,
      Nat.cast_add, finrank_HHH_positiveHM_eq_expansionCoeff,
      finrank_HHH_positiveHM_eq_expansionCoeff, ih]

/-- The triply graded homology of the polynomial ring is free in every tridegree. -/
theorem free_HHH_regular (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Module.Free k (HHH (regular k n) a j b) := by
  by_cases hb : b = 0
  · subst hb
    have := free_polyPiece k n
    exact Module.Free.of_equiv (HHH.regularEquiv k n a j).symm
  · have := HHH.regular_subsingleton k n a j hb
    infer_instance

/-- The triply graded homology of the polynomial ring is finitely generated in every
tridegree. -/
theorem finite_HHH_regular (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Module.Finite k (HHH (regular k n) a j b) := by
  by_cases hb : b = 0
  · subst hb
    have := finite_polyPiece k n
    exact Module.Finite.equiv (HHH.regularEquiv k n a j).symm
  · have := HHH.regular_subsingleton k n a j hb
    infer_instance

/-- Over any commutative ring, the triply graded homology of the Rouquier complex of the braid
word `σ_1ⁿ` on two strands is free in every tridegree. -/
theorem free_HHH_rouquierHM_replicate (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Module.Free k (HHH (rouquierHM k 2 (List.replicate n (0, true))) a j b) := by
  cases n with
  | zero => exact free_HHH_regular k 2 a j b
  | succ m =>
    obtain ⟨e⟩ :=
      (rouquierHM_replicate_htpyEquiv k 2 0 m).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    have := free_HHH_minimalTower k m a j b
    exact Module.Free.of_equiv e.symm

/-- Over any commutative ring, the triply graded homology of the Rouquier complex of the braid
word `σ_1ⁿ` on two strands is finitely generated in every tridegree. -/
theorem finite_HHH_rouquierHM_replicate (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Module.Finite k (HHH (rouquierHM k 2 (List.replicate n (0, true))) a j b) := by
  cases n with
  | zero => exact finite_HHH_regular k 2 a j b
  | succ m =>
    obtain ⟨e⟩ :=
      (rouquierHM_replicate_htpyEquiv k 2 0 m).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    have := finite_HHH_minimalTower k m a j b
    exact Module.Finite.equiv e.symm

/-- **The torus links `T(2, n)`, for the braid word `σ_1ⁿ`.** Over any commutative ring, the rank
of the triply graded homology of the Rouquier complex of the word `σ_1ⁿ` on two strands, in the
normalisation of Hogancamp and Mellit, in the tridegree `Q^i A^j T^b` is the coefficient of that
monomial in the expansion of `p(00, 0ⁿ)`. -/
theorem finrank_HHH_rouquierHM_replicate (n : ℕ) (i j b : ℤ) :
    (Module.finrank k (HHH (rouquierHM k 2 (List.replicate n (0, true))) i j b) : ℚ) =
      expansionCoeff (poly [false, false] (List.replicate n false)) i j b := by
  cases n with
  | zero =>
    rw [poly_pair_false_nil]
    exact finrank_HHH_regular_eq_expansionCoeff k i j b
  | succ m =>
    rw [(rouquierHM_replicate_htpyEquiv k 2 0 m).homotopyEquivalent.finrank_HHH_eq i j b]
    exact finrank_HHH_minimalTower_eq_expansionCoeff k m i j b

/-- The word `σ_1ⁿ` represents the torus braid on two strands with `n` twists. -/
theorem mk_replicate (n : ℕ) :
    Braid.BraidGroup.mk 2 (FreeGroup.mk (List.replicate n ((0 : Fin (2 - 1)), true))) =
      Braid.torusBraid 2 (n : ℤ) := by
  rw [Braid.torusBraid_natCast]
  have h : ((List.finRange (2 - 1)).map (Braid.BraidGroup.σ (n := 2))).prod =
      Braid.BraidGroup.σ 0 := by
    simp [List.finRange_succ]
  rw [h]
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : FreeGroup.mk (List.replicate (n + 1) ((0 : Fin (2 - 1)), true)) =
        FreeGroup.of 0 * FreeGroup.mk (List.replicate n ((0 : Fin (2 - 1)), true)) := rfl
    rw [e, map_mul, ih, Braid.BraidGroup.mk_of, pow_succ']

variable {k} in
/-- **The torus links `T(2, n)`.** Let `w` be any braid word on two strands that represents the
torus braid with `n` twists. Over any commutative ring, the triply graded homology of its
Rouquier complex, in the normalisation of Hogancamp and Mellit, is free of finite rank in every
tridegree, and its rank in the tridegree `Q^i A^j T^b` is the coefficient of that monomial in
the expansion of `p(00, 0ⁿ)`. -/
theorem finrank_HHH_rouquierHM_of_mk_eq (n : ℕ) (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.torusBraid 2 (n : ℤ)) (i j b : ℤ) :
    Module.Free k (HHH (rouquierHM k 2 w) i j b) ∧
      Module.Finite k (HHH (rouquierHM k 2 w) i j b) ∧
      (Module.finrank k (HHH (rouquierHM k 2 w) i j b) : ℚ) =
        expansionCoeff (poly [false, false] (List.replicate n false)) i j b := by
  have he := homotopyEquivalent_rouquierHM_of_mk_eq k 2 w
    (List.replicate n ((0 : Fin (2 - 1)), true)) (hw.trans (mk_replicate n).symm)
  obtain ⟨e⟩ := he.nonempty_linearEquiv_HHH i j b
  have h1 := free_HHH_rouquierHM_replicate k n i j b
  have h2 := finite_HHH_rouquierHM_replicate k n i j b
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [he.finrank_HHH_eq i j b]
  exact finrank_HHH_rouquierHM_replicate k n i j b

/-- **Hogancamp–Mellit, Theorem 1.2, on two strands.** Let `w` be any braid word representing
the torus braid on two strands with `n` twists. The triply graded homology of its Rouquier
complex over `ℤ`, in the normalisation of Hogancamp and Mellit and without any further shift, is
in every tridegree a free `ℤ`-module of finite rank, and its rank in the tridegree
`Q^i A^j T^k` is the coefficient of that monomial in the expansion of `p(00, 0ⁿ)`. Moreover, for
`n ≥ 1`, `p(00, 0ⁿ) = (1 - q)⁻¹ p(10, 10ⁿ⁻¹)`. -/
theorem finrank_HHH_rouquierHM_torusBraid_two (n : ℕ) (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.torusBraid 2 n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ 2 w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ 2 w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ 2 w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate 2 false) (List.replicate n false)) i j k) ∧
      (1 ≤ n → HogancampMellit.poly (List.replicate 2 false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (2 - 1) false)
            (true :: List.replicate (n - 1) false)) := by
  refine ⟨fun i j b => ?_, fun hn => ?_⟩
  · have h := finrank_HHH_rouquierHM_of_mk_eq (k := ℤ) n w hw i j b
    refine ⟨?_, ?_, ?_⟩
    · convert h.1
      · rfl
      · exact Subsingleton.elim _ _
    · convert h.2.1
      · rfl
      · exact Subsingleton.elim _ _
    · convert h.2.2
      · rfl
      · exact Subsingleton.elim _ _
      · rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact poly_replicate_succ 1 m

end TwoStrand

end Soergel

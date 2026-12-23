import Canon.Soergel.EulerCharacteristic
import Canon.Lemmas.Soergel.EulerPoincare
import Canon.Lemmas.Soergel.HochschildHomology

/-!
# The Euler characteristic of triply graded homology as a Laurent series

The Euler characteristic `Soergel.eulerCharacteristic M w` of the triply graded homology of a
complex `M` of graded bimodules is a Laurent series in `q` whose coefficients are Laurent
polynomials in `a`.  This file contains the rules by which it is computed.

* It depends only on the ranks of the triply graded homology; a shift of the three degrees that is
  compatible with the normalisation does not change it.  This covers isomorphic homologies and
  the two stabilisations of a braid word.
* Over a field, for a complex whose pieces are finite-dimensional and vanish in low polynomial
  degrees and outside finitely many homological degrees, the triply graded homology is finite in
  the sense needed to form the Euler characteristic, and by the Euler–Poincaré principle the
  coefficients are computed from the Hochschild homology of the terms of the complex.
* If the ranks of the Hochschild homology of three such complexes satisfy the relation that holds
  for the Rouquier complexes of the braid words `x σ y`, `x σ⁻¹ y` and `x y`, then the three Euler
  characteristics satisfy the skein relation `a χ₊ - a⁻¹ χ₋ = (q - q⁻¹) χ₀`.
* The Euler characteristic of the regular bimodule in one variable is `(a - a⁻¹) / (q - q⁻¹)`.

## Main statements

* `Soergel.eulerCharacteristic_congr`, `Soergel.eulerCharacteristic_stabilisation_pos`,
  `Soergel.eulerCharacteristic_stabilisation_neg`: invariance.
* `Soergel.finite_tripleHomology_of_piece`: finiteness of the triply graded homology.
* `Soergel.eulerCoeff_eq_sum_hochschildEuler`: the coefficients in terms of Hochschild homology.
* `Soergel.eulerCharacteristic_skein`: the skein relation.
* `Soergel.eulerCharacteristic_regular_one`: the value for the unknot.
-/

namespace Soergel

open Module LaurentPolynomial

section Ring

variable {k : Type} [CommRing k] {n n' : ℕ}

/-- Complexes with the same coefficients have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_eulerCoeff_eq {M : BimoduleComplex k n}
    {N : BimoduleComplex k n'} {w w' : ℤ} (h : eulerCoeff M w = eulerCoeff N w') :
    eulerCharacteristic M w = eulerCharacteristic N w' := by
  by_cases hb : BddBelow (Function.support (eulerCoeff M w))
  · have hb' : BddBelow (Function.support (eulerCoeff N w')) := h ▸ hb
    rw [eulerCharacteristic, eulerCharacteristic, dif_pos hb, dif_pos hb']
    apply HahnSeries.ext
    funext m
    rw [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_ofSuppBddBelow, h]
  · have hb' : ¬ BddBelow (Function.support (eulerCoeff N w')) := h ▸ hb
    rw [eulerCharacteristic, eulerCharacteristic, dif_neg hb, dif_neg hb']

/-- If the ranks of the triply graded homology of two complexes agree up to a shift of the three
degrees that is compatible with the normalisations, then the coefficients of their Euler
characteristics agree. -/
theorem eulerCoeff_eq_of_finrank_eq (M : BimoduleComplex k n) (N : BimoduleComplex k n')
    (w w' di dp db : ℤ)
    (hrank : ∀ i p b : ℤ, finrank k (tripleHomology M i p b) =
      finrank k (tripleHomology N (i + di) (p + dp) (b + db)))
    (hsign : Even (di + db)) (hp : (n : ℤ) = n' + dp)
    (hw : (n : ℤ) + w + 2 * di = n' + w') : eulerCoeff M w = eulerCoeff N w' := by
  funext m
  unfold eulerCoeff
  refine Eq.trans ?_ (finsum_comp_equiv ((Equiv.addRight di).prodCongr (Equiv.addRight db)))
  refine finsum_congr fun x => ?_
  have e1 : m - (n : ℤ) + dp = m - n' := by omega
  have e2 : 2 * x.1 - (n : ℤ) - w = 2 * (x.1 + di) - n' - w' := by omega
  have e3 : ((x.1 + di + (x.2 + db)).negOnePow : ℤˣ) = (x.1 + x.2).negOnePow := by
    rw [show x.1 + di + (x.2 + db) = x.1 + x.2 + (di + db) by ring, Int.negOnePow_add,
      Int.negOnePow_even _ hsign, mul_one]
  change _ = (((x.1 + di + (x.2 + db)).negOnePow : ℤ) *
    (finrank k (tripleHomology N (x.1 + di) (m - n') (x.2 + db)) : ℤ)) •
      (T (2 * (x.1 + di) - n' - w') : LaurentPolynomial ℤ)
  rw [hrank, e1, e2, e3]


/-- Complexes over the same polynomial ring whose triply graded homologies are isomorphic degree
by degree have the same Euler characteristic. -/
theorem eulerCharacteristic_congr (M N : BimoduleComplex k n) (w : ℤ)
    (h : ∀ i p b : ℤ, Nonempty (tripleHomology M i p b ≃ₗ[k] tripleHomology N i p b)) :
    eulerCharacteristic M w = eulerCharacteristic N w :=
  eulerCharacteristic_eq_of_eulerCoeff_eq
    (eulerCoeff_eq_of_finrank_eq M N w w 0 0 0
      (fun i p b => by
        rw [add_zero, add_zero, add_zero]
        exact (h i p b).some.finrank_eq)
      (by simp) (by simp) (by simp))

/-- The Euler characteristic under a positive stabilisation: if the triply graded homology of a
complex `M` over `n + 1` variables is that of a complex `N` over `n` variables with the degrees
shifted by `(-1, 1, -1)`, then the Euler characteristic of `M` normalised by `w + 1` is the Euler
characteristic of `N` normalised by `w`. -/
theorem eulerCharacteristic_stabilisation_pos (M : BimoduleComplex k (n + 1))
    (N : BimoduleComplex k n) (w : ℤ)
    (h : ∀ i p b : ℤ,
      Nonempty (tripleHomology M i p b ≃ₗ[k] tripleHomology N (i - 1) (p + 1) (b - 1))) :
    eulerCharacteristic M (w + 1) = eulerCharacteristic N w :=
  eulerCharacteristic_eq_of_eulerCoeff_eq
    (eulerCoeff_eq_of_finrank_eq M N (w + 1) w (-1) 1 (-1)
      (fun i p b => by
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        exact (h i p b).some.finrank_eq)
      (by decide) (by push_cast; ring) (by push_cast; ring))

/-- The Euler characteristic under a negative stabilisation: if the triply graded homology of a
complex `M` over `n + 1` variables is that of a complex `N` over `n` variables with the
polynomial degree shifted by one, then the Euler characteristic of `M` normalised by `w - 1` is
the Euler characteristic of `N` normalised by `w`. -/
theorem eulerCharacteristic_stabilisation_neg (M : BimoduleComplex k (n + 1))
    (N : BimoduleComplex k n) (w : ℤ)
    (h : ∀ i p b : ℤ, Nonempty (tripleHomology M i p b ≃ₗ[k] tripleHomology N i (p + 1) b)) :
    eulerCharacteristic M (w - 1) = eulerCharacteristic N w :=
  eulerCharacteristic_eq_of_eulerCoeff_eq
    (eulerCoeff_eq_of_finrank_eq M N (w - 1) w 0 1 0
      (fun i p b => by
        rw [add_zero, add_zero]
        exact (h i p b).some.finrank_eq)
      (by simp) (by push_cast; ring) (by push_cast; ring))

end Ring

section Field

variable {K : Type} [Field K] {n : ℕ}

/-- The triply graded homology has rank zero in a degree in which the complex vanishes. -/
theorem finrank_tripleHomology_eq_zero_of_piece (M : BimoduleComplex K n) (i : ℤ) {p b : ℤ}
    (h : M.piece p b = ⊥) : finrank K (tripleHomology M i p b) = 0 := by
  have := subsingleton_hochschildHomology_of_piece M i h
  have := subsingleton_tripleHomology M i p b
  exact finrank_zero_of_subsingleton

/-- The triply graded homology has rank zero in the Hochschild degrees that are negative or
exceed the number of variables. -/
theorem finrank_tripleHomology_eq_zero_of_degree (M : BimoduleComplex K n) {i : ℤ} (p b : ℤ)
    (h : i < 0 ∨ (n : ℤ) < i) : finrank K (tripleHomology M i p b) = 0 := by
  have := subsingleton_hochschildHomology_of_degree M p b h
  have := subsingleton_tripleHomology M i p b
  exact finrank_zero_of_subsingleton

/-- **Finiteness of triply graded homology.**  Let `M` be a complex of graded bimodules over a
field whose pieces are finite-dimensional and vanish in the polynomial degrees below `-c` and in
the homological degrees outside the interval from `-c` to `c`.  Then every piece of its triply
graded homology is finite-dimensional, for each polynomial degree only finitely many pieces are
not zero, and the polynomial degrees of the pieces that are not zero are bounded below. -/
theorem finite_tripleHomology_of_piece (M : BimoduleComplex K n) (c : ℤ)
    (hfin : ∀ p b, Module.Finite K (M.piece p b))
    (hbot : ∀ p b, (p < -c ∨ b < -c ∨ c < b) → M.piece p b = ⊥) :
    (∀ i p b : ℤ, Module.Finite K (tripleHomology M i p b)) ∧
    (∀ p : ℤ, {x : ℤ × ℤ | Nontrivial (tripleHomology M x.1 p x.2)}.Finite) ∧
    BddBelow {p : ℤ | ∃ i b : ℤ, Nontrivial (tripleHomology M i p b)} := by
  refine ⟨fun i p b => finite_tripleHomology M i p b (hfin p b), fun p => ?_, -c, ?_⟩
  · refine (Finset.finite_toSet (Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (-c) c)).subset ?_
    rintro ⟨i, b⟩ hx
    change Nontrivial (tripleHomology M i p b) at hx
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    by_contra hmem
    rw [← not_subsingleton_iff_nontrivial] at hx
    apply hx
    by_cases hi : i < 0 ∨ (n : ℤ) < i
    · have := subsingleton_hochschildHomology_of_degree M p b hi
      exact subsingleton_tripleHomology M i p b
    · have := subsingleton_hochschildHomology_of_piece M i
        (hbot p b (Or.inr (by omega)))
      exact subsingleton_tripleHomology M i p b
  · rintro p ⟨i, b, hx⟩
    by_contra hp
    rw [← not_subsingleton_iff_nontrivial] at hx
    apply hx
    have := subsingleton_hochschildHomology_of_piece M i (hbot p b (Or.inl (by omega)))
    exact subsingleton_tripleHomology M i p b

/-- The alternating sum over the homological degrees of the dimensions of the Hochschild homology
of the terms of a complex, in a fixed Hochschild degree and a fixed polynomial degree. -/
noncomputable def hochschildEuler (M : BimoduleComplex K n) (i p : ℤ) : ℤ :=
  ∑ᶠ b : ℤ, (b.negOnePow : ℤ) * (finrank K (hochschildHomology M i p b) : ℤ)

/-- The terms of the alternating sum of the dimensions of the Hochschild homology vanish outside
the homological degrees in which the complex is not zero. -/
theorem support_hochschildEuler_subset (M : BimoduleComplex K n) (i p c : ℤ)
    (hbot : ∀ b, (b < -c ∨ c < b) → M.piece p b = ⊥) :
    (Function.support fun b : ℤ =>
      (b.negOnePow : ℤ) * (finrank K (hochschildHomology M i p b) : ℤ)) ⊆
      ↑(Finset.Icc (-c) c) := by
  intro b hb
  rw [Finset.coe_Icc, Set.mem_Icc]
  by_contra hmem
  apply hb
  have := subsingleton_hochschildHomology_of_piece M i (hbot b (by omega))
  simp [finrank_zero_of_subsingleton]

/-- The alternating sum of the dimensions of the Hochschild homology as a finite sum. -/
theorem hochschildEuler_eq_sum (M : BimoduleComplex K n) (i p c : ℤ)
    (hbot : ∀ b, (b < -c ∨ c < b) → M.piece p b = ⊥) :
    hochschildEuler M i p =
      ∑ b ∈ Finset.Icc (-c) c, (b.negOnePow : ℤ) * (finrank K (hochschildHomology M i p b) : ℤ) :=
  finsum_eq_sum_of_support_subset _ (support_hochschildEuler_subset M i p c hbot)

/-- The coefficients of the Euler characteristic of the triply graded homology, computed from the
Hochschild homology of the terms of the complex by the Euler–Poincaré principle. -/
theorem eulerCoeff_eq_sum_hochschildEuler (M : BimoduleComplex K n) (c w m : ℤ)
    (hfin : ∀ b, Module.Finite K (M.piece (m - n) b))
    (hbot : ∀ b, (b < -c ∨ c < b) → M.piece (m - n) b = ⊥) :
    eulerCoeff M w m =
      ∑ i ∈ Finset.Icc (0 : ℤ) n,
        ((i.negOnePow : ℤ) * hochschildEuler M i (m - n)) •
          (T (2 * i - n - w) : LaurentPolynomial ℤ) := by
  unfold eulerCoeff
  have hsupp : (Function.support fun x : ℤ × ℤ =>
      (((x.1 + x.2).negOnePow : ℤ) *
        (finrank K (tripleHomology M x.1 (m - n) x.2) : ℤ)) •
          (T (2 * x.1 - n - w) : LaurentPolynomial ℤ)) ⊆
      ↑(Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (-c) c) := by
    rintro ⟨i, b⟩ hx
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    by_contra hmem
    apply hx
    have h0 : finrank K (tripleHomology M i (m - n) b) = 0 := by
      by_cases hi : i < 0 ∨ (n : ℤ) < i
      · exact finrank_tripleHomology_eq_zero_of_degree M _ b hi
      · exact finrank_tripleHomology_eq_zero_of_piece M i (hbot b (by omega))
    simp [h0]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ b ∈ Finset.Icc (-c) c, (((i + b).negOnePow : ℤ) *
    (finrank K (tripleHomology M i (m - n) b) : ℤ)) •
      (T (2 * i - n - w) : LaurentPolynomial ℤ) = _
  rw [← Finset.sum_smul]
  congr 1
  rw [hochschildEuler_eq_sum M i (m - n) c hbot,
    ← sum_negOnePow_finrank_tripleHomology M i (m - n) c hfin hbot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Int.negOnePow_add]
  push_cast
  ring

/-- The coefficients of the Euler characteristic of a complex whose pieces vanish in the
polynomial degrees below `-c`. -/
theorem coeff_eulerCharacteristic (M : BimoduleComplex K n) (c w m : ℤ)
    (hbot : ∀ p b, p < -c → M.piece p b = ⊥) :
    (eulerCharacteristic M w).coeff m = eulerCoeff M w m := by
  have hb : BddBelow (Function.support (eulerCoeff M w)) := by
    refine ⟨-c + n, fun m hm => ?_⟩
    by_contra h'
    apply hm
    unfold eulerCoeff
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    rw [finrank_tripleHomology_eq_zero_of_piece M x.1 (hbot _ x.2 (by omega))]
    simp
  rw [eulerCharacteristic, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow]

/-- If the dimensions of the Hochschild homology of three complexes satisfy
`h₊(i, p, b) - h₋(i, p, b) = h₀(i, p + 1, b - 1) - h₀(i, p - 1, b + 1)`, then their alternating
sums over the homological degrees satisfy
`e₊(i, p) - e₋(i, p) = e₀(i, p - 1) - e₀(i, p + 1)`. -/
theorem hochschildEuler_sub (Mp Mm M0 : BimoduleComplex K n) (c i p : ℤ)
    (hbotP : ∀ b, (b < -c ∨ c < b) → Mp.piece p b = ⊥)
    (hbotM : ∀ b, (b < -c ∨ c < b) → Mm.piece p b = ⊥)
    (hbot0 : ∀ p b, (b < -c ∨ c < b) → M0.piece p b = ⊥)
    (hrank : ∀ b : ℤ, (finrank K (hochschildHomology Mp i p b) : ℤ) -
        finrank K (hochschildHomology Mm i p b) =
      finrank K (hochschildHomology M0 i (p + 1) (b - 1)) -
        finrank K (hochschildHomology M0 i (p - 1) (b + 1))) :
    hochschildEuler Mp i p - hochschildEuler Mm i p =
      hochschildEuler M0 i (p - 1) - hochschildEuler M0 i (p + 1) := by
  have hP := (Finset.finite_toSet _).subset (support_hochschildEuler_subset Mp i p c hbotP)
  have hM := (Finset.finite_toSet _).subset (support_hochschildEuler_subset Mm i p c hbotM)
  have h1 := (Finset.finite_toSet _).subset
    (support_hochschildEuler_subset M0 i (p + 1) c (hbot0 (p + 1)))
  have h2 := (Finset.finite_toSet _).subset
    (support_hochschildEuler_subset M0 i (p - 1) c (hbot0 (p - 1)))
  have e1 : hochschildEuler M0 i (p + 1) = -∑ᶠ b : ℤ, (b.negOnePow : ℤ) *
      (finrank K (hochschildHomology M0 i (p + 1) (b - 1)) : ℤ) := by
    rw [hochschildEuler, ← finsum_comp_equiv (Equiv.subRight (1 : ℤ)), ← finsum_neg_distrib]
    refine finsum_congr fun b => ?_
    rw [Equiv.subRight_apply, Int.negOnePow_sub, Int.negOnePow_one]
    simp
  have e2 : hochschildEuler M0 i (p - 1) = -∑ᶠ b : ℤ, (b.negOnePow : ℤ) *
      (finrank K (hochschildHomology M0 i (p - 1) (b + 1)) : ℤ) := by
    rw [hochschildEuler, ← finsum_comp_equiv (Equiv.addRight (1 : ℤ)), ← finsum_neg_distrib]
    refine finsum_congr fun b => ?_
    rw [Equiv.coe_addRight, Int.negOnePow_succ]
    simp
  have h1' : (Function.support fun b : ℤ => (b.negOnePow : ℤ) *
      (finrank K (hochschildHomology M0 i (p + 1) (b - 1)) : ℤ)).Finite := by
    refine ((Finset.finite_toSet (Finset.Icc (-c) c)).preimage
      (f := fun b : ℤ => b - 1) (fun a _ b _ h => by simpa using h)).subset ?_
    intro b hb
    have hb' : b - 1 ∈ (Function.support fun b : ℤ =>
        (b.negOnePow : ℤ) * (finrank K (hochschildHomology M0 i (p + 1) b) : ℤ)) := by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hb ⊢
      exact ⟨by simp, hb.2⟩
    exact support_hochschildEuler_subset M0 i (p + 1) c (hbot0 (p + 1)) hb'
  have h2' : (Function.support fun b : ℤ => (b.negOnePow : ℤ) *
      (finrank K (hochschildHomology M0 i (p - 1) (b + 1)) : ℤ)).Finite := by
    refine ((Finset.finite_toSet (Finset.Icc (-c) c)).preimage
      (f := fun b : ℤ => b + 1) (fun a _ b _ h => by simpa using h)).subset ?_
    intro b hb
    have hb' : b + 1 ∈ (Function.support fun b : ℤ =>
        (b.negOnePow : ℤ) * (finrank K (hochschildHomology M0 i (p - 1) b) : ℤ)) := by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hb ⊢
      exact ⟨by simp, hb.2⟩
    exact support_hochschildEuler_subset M0 i (p - 1) c (hbot0 (p - 1)) hb'
  rw [e1, e2, hochschildEuler, hochschildEuler, ← finsum_sub_distrib hP hM, neg_sub_neg,
    ← finsum_sub_distrib h1' h2']
  refine finsum_congr fun b => ?_
  rw [← mul_sub, ← mul_sub, hrank b]

/-- **The skein relation for the Euler characteristic.**  Let `M₊`, `M₋`, `M₀` be complexes of
graded bimodules over a field whose pieces are finite-dimensional and vanish in the polynomial
degrees below `-c` and in the homological degrees outside the interval from `-c` to `c`.  If the
dimensions of the Hochschild homology of their terms satisfy
`h₊(i, p, b) - h₋(i, p, b) = h₀(i, p + 1, b - 1) - h₀(i, p - 1, b + 1)` in all degrees, then the
Euler characteristics of their triply graded homology, normalised by `w + 1`, `w - 1` and `w`,
satisfy `a * χ₊ - a⁻¹ * χ₋ = (q - q⁻¹) * χ₀`. -/
theorem eulerCharacteristic_skein (Mp Mm M0 : BimoduleComplex K n) (c w : ℤ)
    (hfinP : ∀ p b, Module.Finite K (Mp.piece p b))
    (hbotP : ∀ p b, (p < -c ∨ b < -c ∨ c < b) → Mp.piece p b = ⊥)
    (hfinM : ∀ p b, Module.Finite K (Mm.piece p b))
    (hbotM : ∀ p b, (p < -c ∨ b < -c ∨ c < b) → Mm.piece p b = ⊥)
    (hfin0 : ∀ p b, Module.Finite K (M0.piece p b))
    (hbot0 : ∀ p b, (p < -c ∨ b < -c ∨ c < b) → M0.piece p b = ⊥)
    (hrank : ∀ i p b : ℤ, (finrank K (hochschildHomology Mp i p b) : ℤ) -
        finrank K (hochschildHomology Mm i p b) =
      finrank K (hochschildHomology M0 i (p + 1) (b - 1)) -
        finrank K (hochschildHomology M0 i (p - 1) (b + 1))) :
    HahnSeries.C (T 1) * eulerCharacteristic Mp (w + 1) -
        HahnSeries.C (T (-1)) * eulerCharacteristic Mm (w - 1) =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        eulerCharacteristic M0 w := by
  apply HahnSeries.ext
  funext m
  rw [HahnSeries.coeff_sub, sub_mul, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, one_mul, one_mul,
    sub_neg_eq_add,
    coeff_eulerCharacteristic Mp c _ _ (fun p b h => hbotP p b (Or.inl h)),
    coeff_eulerCharacteristic Mm c _ _ (fun p b h => hbotM p b (Or.inl h)),
    coeff_eulerCharacteristic M0 c _ _ (fun p b h => hbot0 p b (Or.inl h)),
    coeff_eulerCharacteristic M0 c _ _ (fun p b h => hbot0 p b (Or.inl h)),
    eulerCoeff_eq_sum_hochschildEuler Mp c (w + 1) m (fun b => hfinP _ b)
      (fun b hb => hbotP _ b (Or.inr hb)),
    eulerCoeff_eq_sum_hochschildEuler Mm c (w - 1) m (fun b => hfinM _ b)
      (fun b hb => hbotM _ b (Or.inr hb)),
    eulerCoeff_eq_sum_hochschildEuler M0 c w (m - 1) (fun b => hfin0 _ b)
      (fun b hb => hbot0 _ b (Or.inr hb)),
    eulerCoeff_eq_sum_hochschildEuler M0 c w (m + 1) (fun b => hfin0 _ b)
      (fun b hb => hbot0 _ b (Or.inr hb)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key := hochschildEuler_sub Mp Mm M0 c i (m - n) (fun b hb => hbotP _ b (Or.inr hb))
    (fun b hb => hbotM _ b (Or.inr hb)) (fun p b hb => hbot0 p b (Or.inr hb))
    (fun b => hrank i (m - n) b)
  have t1 : (T 1 : LaurentPolynomial ℤ) * T (2 * i - n - (w + 1)) = T (2 * i - n - w) := by
    rw [← T_add]
    congr 1
    ring
  have t2 : (T (-1) : LaurentPolynomial ℤ) * T (2 * i - n - (w - 1)) = T (2 * i - n - w) := by
    rw [← T_add]
    congr 1
    ring
  rw [mul_smul_comm, mul_smul_comm, t1, t2, ← sub_smul, ← sub_smul, ← mul_sub, ← mul_sub, key,
    show m - 1 - (n : ℤ) = m - n - 1 by ring, show m + 1 - (n : ℤ) = m - n + 1 by ring]

end Field

/-- The coefficients of the Euler characteristic of the triply graded homology of the regular
bimodule in one variable, normalised by zero: `a⁻¹ - a` at the odd powers `q ^ m` with `m ≥ 1`,
and zero at the other powers. -/
theorem eulerCoeff_regular_one (m : ℤ) :
    eulerCoeff (regular ℚ 1) 0 m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0 := by
  unfold eulerCoeff
  have hsupp : (Function.support fun x : ℤ × ℤ =>
      (((x.1 + x.2).negOnePow : ℤ) *
        (finrank ℚ (tripleHomology (regular ℚ 1) x.1 (m - (1 : ℕ)) x.2) : ℤ)) •
          (T (2 * x.1 - (1 : ℕ) - 0) : LaurentPolynomial ℤ)) ⊆
      ↑({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) := by
    rintro ⟨i, b⟩ hx
    by_contra hmem
    apply hx
    have h0 : ¬(b = 0 ∧ (i = 0 ∨ i = 1) ∧ 0 ≤ m - ((1 : ℕ) : ℤ) ∧ Even (m - ((1 : ℕ) : ℤ))) := by
      rintro ⟨rfl, hi, -⟩
      apply hmem
      rcases hi with rfl | rfl <;> simp
    simp only [finrank_tripleHomology_regular_one, if_neg h0]
    simp
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by simp)]
  simp only [finrank_tripleHomology_regular_one]
  by_cases hm : 1 ≤ m ∧ Odd m
  · have h1 : 0 ≤ m - ((1 : ℕ) : ℤ) ∧ Even (m - ((1 : ℕ) : ℤ)) := by
      obtain ⟨h1, c, hc⟩ := hm
      exact ⟨by push_cast; omega, c, by push_cast; omega⟩
    rw [if_pos hm, if_pos ⟨trivial, Or.inl trivial, h1⟩, if_pos ⟨trivial, Or.inr trivial, h1⟩]
    norm_num
    rw [sub_eq_add_neg]
  · have h1 : ¬(0 ≤ m - ((1 : ℕ) : ℤ) ∧ Even (m - ((1 : ℕ) : ℤ))) := by
      rintro ⟨h1, c, hc⟩
      exact hm ⟨by push_cast at h1; omega, c - 1 + 1, by push_cast at hc; omega⟩
    rw [if_neg hm, if_neg fun h => h1 h.2.2, if_neg fun h => h1 h.2.2]
    simp

/-- **The Euler characteristic of the unknot.**  The Euler characteristic of the triply graded
homology of the regular bimodule in one variable, normalised by zero, is
`(a - a⁻¹) / (q - q⁻¹)`: its product with `q - q⁻¹` is `a - a⁻¹`. -/
theorem eulerCharacteristic_regular_one :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        eulerCharacteristic (regular ℚ 1) 0 =
      HahnSeries.single 0 (T 1 - T (-1)) := by
  have hbot : ∀ p b : ℤ, p < -0 → (regular ℚ 1).piece p b = ⊥ := by
    intro p b hp
    by_cases hb : b = 0
    · subst hb
      rw [regular_piece_zero]
      exact polyPiece_eq_bot_of_neg ℚ 1 (by omega)
    · exact regular_piece_of_ne ℚ 1 p hb
  apply HahnSeries.ext
  funext m
  rw [sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    coeff_eulerCharacteristic _ 0 _ _ hbot, coeff_eulerCharacteristic _ 0 _ _ hbot,
    eulerCoeff_regular_one, eulerCoeff_regular_one, HahnSeries.coeff_single, one_mul, one_mul]
  by_cases h0 : m = 0
  · subst h0
    rw [if_neg (by omega), if_pos ⟨by omega, ⟨0, by omega⟩⟩, if_pos rfl]
    ring
  · rw [if_neg h0]
    by_cases he : Even m
    · obtain ⟨c, hc⟩ := he
      by_cases h2 : 2 ≤ m
      · rw [if_pos ⟨by omega, ⟨c - 1, by omega⟩⟩, if_pos ⟨by omega, ⟨c, by omega⟩⟩, sub_self]
      · rw [if_neg (by omega), if_neg (by omega), sub_self]
    · have ho : Odd m := Int.not_even_iff_odd.mp he
      obtain ⟨c, hc⟩ := ho
      rw [if_neg (fun h => by obtain ⟨d, hd⟩ := h.2; omega),
        if_neg (fun h => by obtain ⟨d, hd⟩ := h.2; omega), sub_self]

end Soergel

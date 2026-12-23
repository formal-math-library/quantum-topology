import Canon.Lemmas.Soergel.Singular.Outer.Invariance
import Canon.Lemmas.Soergel.Singular.Outer.SignedSubstitution
import Canon.Soergel.EulerCharacteristic

/-!
# The Euler characteristic of coloured homology from that of the cable

If the dimensions of the coloured homology of a closable coloured word are those of its cable
divided by the Poincaré polynomial of the blocks, then its Euler characteristic, after
substituting `-v ^ 2` for `q` and `a² v²` for `t`, is a sign times a monomial times the image
of the normalised Euler characteristic of the cable under `q ↦ -v ^ 2`, `a ↦ a⁻¹`, divided by the
image of the Poincaré polynomial.

## Main results

* `Soergel.Singular.exists_colouredSeries_eq_zero`: the degrees with homology are bounded.
* `Soergel.Singular.mirrorSeries_eulerCharacteristic`: the Euler characteristic of the cable.
* `Soergel.Singular.exists_isColouredEulerSeries_of_hasCabledSeries`: the coloured Euler
  characteristic and its substitution.
-/

noncomputable section

namespace Soergel.Singular

open HahnSeries Homfly BimoduleComplex

variable {n : ℕ} (μ : Fin n → ℕ) (u : List (Fin (n - 1) × Bool))

/-- The substitution `a ↦ a⁻¹` in the coefficients. -/
def mirrorCoeff : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹

/-- The value on a power of `a`. -/
theorem mirrorCoeff_T (r : ℤ) :
    mirrorCoeff (LaurentPolynomial.T r) = (RatFunc.X : RatFunc ℚ) ^ (-r) := by
  rw [mirrorCoeff, LaurentPolynomial.eval₂_T, inv_zpow', Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

/-- The substitution `q ↦ -v ^ 2`, `a ↦ a⁻¹` in Euler characteristics. -/
def mirrorSeries : LaurentSeries (LaurentPolynomial ℤ) →+* LaurentSeries (RatFunc ℚ) :=
  signedDouble mirrorCoeff

/-- The substitution `q ↦ -v ^ 2` in series over `ℤ`. -/
abbrev intSeries : LaurentSeries ℤ →+* LaurentSeries (RatFunc ℚ) :=
  signedDouble (Int.castRingHom (RatFunc ℚ))

/-- The image of a series over `ℤ` placed in a degree of `q` and one of `a`. -/
theorem mirrorSeries_single_mul_map (e : ℤ) (r : LaurentPolynomial ℤ) (φ : LaurentSeries ℤ) :
    mirrorSeries (single e r * φ.map (Int.castRingHom (LaurentPolynomial ℤ))) =
      single (2 * e) ((((e.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) * mirrorCoeff r) * intSeries φ := by
  rw [map_mul]
  congr 1
  · ext m
    by_cases hm : 2 ∣ m
    · obtain ⟨j, rfl⟩ := hm
      rw [mirrorSeries, signedDouble_coeff_two_mul]
      by_cases hj : j = e
      · subst hj; simp
      · rw [coeff_single_of_ne hj, map_zero, mul_zero, coeff_single_of_ne (by omega)]
    · rw [mirrorSeries, signedDouble_coeff_of_odd _ _ hm,
        coeff_single_of_ne (by rintro rfl; exact hm ⟨e, rfl⟩)]
  · ext m
    by_cases hm : 2 ∣ m
    · obtain ⟨j, rfl⟩ := hm
      simp only [mirrorSeries, intSeries, signedDouble_coeff_two_mul, HahnSeries.map_coeff]
      simp
    · rw [mirrorSeries, intSeries, signedDouble_coeff_of_odd _ _ hm,
        signedDouble_coeff_of_odd _ _ hm]

variable (K : Type) [Field K]

/-- The dimensions in triply graded homology are coefficients of the series. -/
theorem finrank_tripleHomology_colouredComplex (i p b : ℤ) :
    (Module.finrank K (tripleHomology (colouredComplex K μ rfl u) i p b) : ℤ) =
      (colouredSeries μ K u (((∑ a, μ a : ℕ) : ℤ) - i) b).coeff
        (p - 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) := by
  set N : ℤ := ((∑ a, μ a : ℕ) : ℤ)
  have e := (HHH.equivTripleHomology (colouredComplex K μ rfl u) (p - 2 * (N - i)) (N - i)
    b).finrank_eq
  rw [show N - (N - i) = i by ring, show p - 2 * (N - i) + 2 * (N - i) = p by ring] at e
  rw [colouredSeries_coeff μ rfl K u, e]

/-- **The Hochschild and homological degrees with homology are bounded.** -/
theorem exists_colouredSeries_eq_zero : ∃ C : ℤ, ∀ i b : ℤ,
    ¬(i ∈ Finset.Icc 0 ((∑ a, μ a : ℕ) : ℤ) ∧ b ∈ Finset.Icc (-C) C) →
      colouredSeries μ K u (((∑ a, μ a : ℕ) : ℤ) - i) b = 0 := by
  obtain ⟨X, C, e, hX⟩ := exists_pieceBound_rouquierBraid_tensor_blockBimodule (K := K)
    (Braid.cableBraid μ rfl u (Equiv.refl _)) (Braid.cableEndBlock μ rfl u)
  refine ⟨C, fun i b hib => ?_⟩
  ext a
  obtain ⟨f⟩ := tripleHomology_equiv_of_homotopyEquivalent e.homotopyEquivalent i
    (a + 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) b
  have h0 : Subsingleton (tripleHomology X i (a + 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) b) := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hib
    rcases hib with hi | hb
    · have := subsingleton_hochschildHomology_of_degree X
        (a + 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) b hi
      exact subsingleton_tripleHomology X i _ b
    · have := subsingleton_hochschildHomology_of_piece X i
        (hX.eq_bot (a + 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) b (Or.inr hb))
      exact subsingleton_tripleHomology X i _ b
  have h := finrank_tripleHomology_colouredComplex μ u K i
    (a + 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) b
  rw [add_sub_cancel_right, show Module.finrank K (tripleHomology (colouredComplex K μ rfl u) i
      (a + 2 * (((∑ a, μ a : ℕ) : ℤ) - i)) b) = 0 from
    f.finrank_eq.trans Module.finrank_zero_of_subsingleton, Nat.cast_zero] at h
  simpa using h.symm

/-- **The Euler characteristic of the cable as a finite sum of its series.** -/
theorem mirrorSeries_eulerCharacteristic (w₀ C : ℤ)
    (hC : ∀ i b : ℤ, ¬(i ∈ Finset.Icc 0 ((∑ a, μ a : ℕ) : ℤ) ∧ b ∈ Finset.Icc (-C) C) →
      colouredSeries μ K u (((∑ a, μ a : ℕ) : ℤ) - i) b = 0) :
    mirrorSeries (eulerCharacteristic (colouredComplex K μ rfl u) w₀) =
      ∑ x ∈ Finset.Icc 0 ((∑ a, μ a : ℕ) : ℤ) ×ˢ Finset.Icc (-C) C,
        single (2 * (3 * ((∑ a, μ a : ℕ) : ℤ) - 2 * x.1))
          (((((((∑ a, μ a : ℕ) : ℤ) + x.1 + x.2).negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) *
            RatFunc.X ^ (-(2 * x.1 - ((∑ a, μ a : ℕ) : ℤ) - w₀))) *
          intSeries (colouredSeries μ K u (((∑ a, μ a : ℕ) : ℤ) - x.1) x.2) := by
  set N : ℤ := ((∑ a, μ a : ℕ) : ℤ) with hN
  set box := Finset.Icc 0 N ×ˢ Finset.Icc (-C) C
  set term : ℤ × ℤ → LaurentSeries (LaurentPolynomial ℤ) := fun x =>
    single (3 * N - 2 * x.1) ((((x.1 + x.2).negOnePow : ℤˣ) : ℤ) •
        (LaurentPolynomial.T (2 * x.1 - N - w₀) : LaurentPolynomial ℤ)) *
      (colouredSeries μ K u (N - x.1) x.2).map (Int.castRingHom (LaurentPolynomial ℤ))
  have hcoeff : (∑ x ∈ box, term x).coeff = eulerCoeff (colouredComplex K μ rfl u) w₀ := by
    funext m
    rw [eulerCoeff, finsum_eq_sum_of_support_subset _ (s := box), HahnSeries.coeff_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [finrank_tripleHomology_colouredComplex, ← hN, coeff_single_mul, HahnSeries.map_coeff,
        show m - (3 * N - 2 * x.1) = m - N - 2 * (N - x.1) by ring]
      simp only [zsmul_eq_mul, eq_intCast, Int.cast_mul]
      ring
    · intro x hx
      by_contra hmem
      apply hx
      dsimp only
      rw [finrank_tripleHomology_colouredComplex, ← hN,
        hC x.1 x.2 fun hm => hmem (Finset.mem_product.2 hm)]
      simp
  have heuler : eulerCharacteristic (colouredComplex K μ rfl u) w₀ = ∑ x ∈ box, term x := by
    have hb : BddBelow (Function.support (eulerCoeff (colouredComplex K μ rfl u) w₀)) := by
      rw [← hcoeff]
      exact BddBelow.mono (subset_refl _)
        ⟨(∑ x ∈ box, term x).order, fun _ hm => order_le_of_coeff_ne_zero hm⟩
    rw [eulerCharacteristic, dif_pos hb]
    exact HahnSeries.ext hcoeff.symm
  rw [heuler, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mirrorSeries_single_mul_map, zsmul_eq_mul, map_mul mirrorCoeff, map_intCast mirrorCoeff,
    mirrorCoeff_T, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 4
  rw [(Int.negOnePow_eq_iff _ (N + x.1 + x.2)).2 ⟨N - x.1, by ring⟩]

variable {μ K} {w : List (Fin (n - 1) × Bool)}

/-- **The Euler characteristic of coloured homology and its substitution.**  If the homology has
the series of the cable and the image of the Euler characteristic of the cable is a sign times a
monomial times the image of the Poincaré polynomial times `y`, then there is an Euler
characteristic of the coloured homology and its substitution is a sign times a monomial times
`y`. -/
theorem exists_isColouredEulerSeries_of_hasCabledSeries {h : endColours w μ = μ}
    (hw : HasCabledSeries K μ w h) {w₀ : ℤ} {y : LaurentSeries (RatFunc ℚ)} {ε : ℤˣ} {s t : ℤ}
    (hy : mirrorSeries (eulerCharacteristic (colouredComplex K μ rfl (flipLetters w)) w₀) =
      single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) * intSeries (blockPoincare μ) * y) :
    ∃ (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)),
      IsColouredEulerSeries K μ w h χ ∧
        IsMonomialSubstitution (-1, 0, 2) (1, 2, 2) χ S ∧
          ∃ (ε' : ℤˣ) (s' t' : ℤ),
            S = single t' (((ε' : ℤ) : RatFunc ℚ) * RatFunc.X ^ s') * y := by
  classical
  obtain ⟨H, hH, d, c, v, hs⟩ := hw
  obtain ⟨C, hC⟩ := exists_colouredSeries_eq_zero μ (flipLetters w) K
  set N : ℤ := ((∑ a, μ a : ℕ) : ℤ) with hN
  set I := Finset.Icc (-C) C
  set L := (Finset.Icc 0 N).image fun i => c - N + i with hL
  have hP := blockPoincare_ne_zero μ
  have hzero : ∀ i l, ¬(i + v ∈ I ∧ l ∈ L) → H i l = 0 := fun i l hil => by
    refine (mul_eq_zero.1 ?_).resolve_right hP
    rw [hs, show c - l = N - (l - c + N) by ring, hC, mul_zero]
    rintro ⟨hl, hi⟩
    exact hil ⟨hi, Finset.mem_image.2 ⟨l - c + N, hl, by ring⟩⟩
  set χl : ℤ → LaurentSeries ℤ := fun l =>
    ∑ b ∈ I, (((b - v).negOnePow : ℤˣ) : ℤ) • H (b - v) l with hχl
  set χ : LaurentSeries (LaurentPolynomial ℤ) :=
    ∑ l ∈ L, single (-l) (LaurentPolynomial.T (-l) : LaurentPolynomial ℤ) *
      (χl l).map (Int.castRingHom (LaurentPolynomial ℤ)) with hχ
  have hχj : ∀ j, χ.coeff j = ∑ l ∈ L, (χl l).coeff (j + l) • (LaurentPolynomial.T (-l) :
      LaurentPolynomial ℤ) := fun j => by
    rw [hχ, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_single_mul, sub_neg_eq_add, HahnSeries.map_coeff, zsmul_eq_mul, eq_intCast, mul_comm]
  have hχc : ∀ j k, (χ.coeff j).coeff k = if -k ∈ L then (χl (-k)).coeff (j - k) else 0 :=
      fun j k => by
    rw [hχj, sub_eq_add_neg j k, ← Finset.sum_ite_eq' L (-k) (fun l => (χl l).coeff (j + l))]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> first | omega | simp
  refine ⟨χ, _, ⟨fun i j l => (hH i j l).1, ?_, fun j => ?_, fun j => ?_⟩,
    isMonomialSubstitution_of_forall_coeff χ L χl hχc, ?_⟩
  · obtain ⟨j₀, hj₀⟩ : BddBelow (⋃ x ∈ (↑(I ×ˢ L) : Set (ℤ × ℤ)),
        (fun p => p - x.2) '' (H (x.1 - v) x.2).support) :=
      (Finset.finite_toSet _).bddBelow_biUnion.2 fun x _ =>
        ⟨(H (x.1 - v) x.2).order - x.2, Set.forall_mem_image.2 fun p hm =>
          sub_le_sub_right (order_le_of_coeff_ne_zero hm) _⟩
    refine ⟨j₀, fun j hj i k => ?_⟩
    set l := -k with hlk
    rw [show j - k = j + l by omega]
    have := (hH i (j + l) l).1
    refine (Module.finrank_zero_iff (R := K)).1 ?_
    by_contra h0
    have hm : i + v ∈ I ∧ l ∈ L := by
      by_contra hil
      have := (hH i (j + l) l).2
      rw [hzero i l hil, coeff_zero] at this
      exact h0 (by exact_mod_cast this.symm)
    refine absurd (hj₀ (Set.mem_biUnion (x := (i + v, l)) (Finset.mem_product.2 hm)
      ⟨j + l, ?_, add_sub_cancel_right j l⟩)) (not_le.2 hj)
    rw [HahnSeries.mem_support, add_sub_cancel_right, (hH i (j + l) l).2]
    exact_mod_cast h0
  · refine ((I.image fun b => b - v) ×ˢ L.image (- ·)).finite_toSet.subset fun p hp => ?_
    by_contra hmem
    have := (hH p.1 (j - p.2) (-p.2)).1
    have h0 := (hH p.1 (j - p.2) (-p.2)).2
    rw [hzero p.1 (-p.2) fun hm => hmem (Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨_, hm.1, add_sub_cancel_right _ _⟩,
        Finset.mem_image.2 ⟨_, hm.2, neg_neg _⟩⟩), coeff_zero] at h0
    exact (not_subsingleton_iff_nontrivial.2 hp)
      ((Module.finrank_zero_iff (R := K)).1 (by exact_mod_cast h0.symm))
  · rw [hχj, finsum_eq_sum_of_support_subset _ (s := (I.image fun b => b - v) ×ˢ L.image (- ·)),
      Finset.sum_product_right, Finset.sum_image fun a _ b _ h => neg_injective h]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_image fun a _ b _ h => sub_left_injective h, hχl, HahnSeries.coeff_sum,
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [HahnSeries.coeff_smul, neg_neg, sub_neg_eq_add, (hH (b - v) (j + l) l).2, smul_eq_mul]
    · intro p hp
      by_contra hmem
      apply hp
      have h0 := (hH p.1 (j - p.2) (-p.2)).2
      rw [hzero p.1 (-p.2) fun hm => hmem (Finset.mem_product.2
        ⟨Finset.mem_image.2 ⟨_, hm.1, add_sub_cancel_right _ _⟩,
          Finset.mem_image.2 ⟨_, hm.2, neg_neg _⟩⟩), coeff_zero] at h0
      simp [← h0]
  · refine ⟨(c + d - v).negOnePow * ε, -2 * c + N - w₀ + s, -4 * c + 2 * d - 2 * N + t, ?_⟩
    refine mul_right_cancel₀ (b := intSeries (blockPoincare μ)) ?_ ?_
    · exact (map_ne_zero_iff _ (signedDouble_injective _ Int.cast_injective)).2 hP
    · calc _ = single (-4 * c + 2 * d - 2 * N)
              (((((c + d - v).negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) * RatFunc.X ^ (-2 * c + N - w₀)) *
            mirrorSeries (eulerCharacteristic (colouredComplex K μ rfl (flipLetters w)) w₀) := by
            rw [mirrorSeries_eulerCharacteristic μ _ K w₀ C hC, ← hN, Finset.mul_sum,
              Finset.sum_mul, hL, Finset.sum_image fun a _ b _ h => add_right_injective _ h,
              Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_assoc (single _ _), ← map_mul (intSeries), hχl, Finset.sum_mul,
              map_sum intSeries, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [smul_mul_assoc, hs, show c - (c - N + i) = N - i by ring, sub_add_cancel,
              map_zsmul intSeries, map_mul intSeries, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc,
              ← mul_assoc (single (-4 * c + 2 * d - 2 * N) _), single_mul_single]
            congr 1
            have hd : intSeries (single d (1 : ℤ)) =
                single (2 * d) (((d.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) := by
              ext m
              by_cases hm : 2 ∣ m
              · obtain ⟨j, rfl⟩ := hm
                rw [intSeries, signedDouble_coeff_two_mul]
                by_cases hj : j = d
                · subst hj; simp
                · rw [coeff_single_of_ne hj, map_zero, mul_zero, coeff_single_of_ne (by omega)]
              · rw [intSeries, signedDouble_coeff_of_odd _ _ hm,
                  coeff_single_of_ne (by rintro rfl; exact hm ⟨d, rfl⟩)]
            rw [hd, single_mul_single]
            rw [show ∀ (z e : ℤ) (r : RatFunc ℚ), z • single e r = single e (z • r) from
              fun z e r => map_zsmul (single.addMonoidHom e) z r |>.symm]
            congr 1
            · ring_nf
            · have hsign : (b - v).negOnePow * ((c - N + i).negOnePow * d.negOnePow) =
                  (c + d - v).negOnePow * (N + i + b).negOnePow := by
                simp only [← Int.negOnePow_add]
                rw [Int.negOnePow_eq_iff]
                exact ⟨-N, by ring⟩
              have hsign' := congrArg (fun z : ℤˣ => ((z : ℤ) : RatFunc ℚ)) hsign
              simp only [Units.val_mul, Int.cast_mul] at hsign'
              have hX : (RatFunc.X : RatFunc ℚ) ^ (-2 * c + N - w₀) *
                  RatFunc.X ^ (-(2 * i - N - w₀)) = RatFunc.X ^ (-2 * (c - N + i)) := by
                rw [← zpow_add₀ RatFunc.X_ne_zero]
                congr 1
                ring
              rw [zsmul_eq_mul, ← hX]
              linear_combination ((RatFunc.X : RatFunc ℚ) ^ (-2 * c + N - w₀) *
                RatFunc.X ^ (-(2 * i - N - w₀))) * hsign'
        _ = _ := by
            rw [hy, ← mul_assoc, ← mul_assoc, single_mul_single, zpow_add₀ RatFunc.X_ne_zero,
              Units.val_mul, Int.cast_mul]
            ring_nf

end Soergel.Singular

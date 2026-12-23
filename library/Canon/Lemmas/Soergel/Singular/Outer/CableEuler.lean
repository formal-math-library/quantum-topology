import Canon.Lemmas.Homfly.ColumnColoured.Mirrored
import Canon.Lemmas.Soergel.Singular.Outer.EulerSeries
import Canon.Lemmas.Soergel.Singular.Outer.FramedClosure

/-!
# The Euler characteristic of the cable as the coloured HOMFLY-PT invariant

If the Euler characteristic of the cable of a word is the sum over the permutations inside the
blocks of `q ^ ℓ` times those of the cable followed by their positive braids, then for the word
with its letters inverted in place its image under `q ↦ -v ^ 2`, `a ↦ a⁻¹` is a sign times a
monomial times the image of the Poincaré polynomial of the blocks times the expansion of the
invariant of the closure coloured by columns.

## Main results

* `Soergel.Singular.eulerIdentity_of_blockSum`.
-/

noncomputable section

open scoped Manifold

namespace Soergel.Singular

open Braid HahnSeries Homfly

/-- A column as the diagram of the list of ones. -/
theorem column_eq_ofRowLens_replicate (r : ℕ) :
    (YoungDiagram.Std.column r).shape =
      YoungDiagram.ofRowLens (List.replicate r 1)
        (List.pairwise_replicate_of_refl).sortedGE := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.Std.mem_shape_column,
    YoungDiagram.mem_ofRowLens]
  simp [and_comm]

/-- The image of the Poincaré polynomial of the blocks, written with the inversions. -/
theorem intSeries_blockPoincare {n : ℕ} (μ : Fin n → ℕ) :
    intSeries (blockPoincare μ) = ∏ a, ∑ π : Equiv.Perm (Fin (μ a)),
      (single (4 : ℤ) (1 : RatFunc ℚ)) ^ Garside.Perm.invCount π := by
  have hs : ∀ t : ℕ, intSeries (single (2 * (t : ℤ)) 1) = (single (4 : ℤ) (1 : RatFunc ℚ)) ^ t := by
    intro t
    rw [single_pow, one_pow]
    ext e
    by_cases he : 2 ∣ e
    · obtain ⟨j, rfl⟩ := he
      rw [intSeries, signedDouble_coeff_two_mul]
      by_cases hj : j = 2 * t
      · subst hj
        rw [coeff_single_same, show 2 * (2 * (t : ℤ)) = t • (4 : ℤ) by simp; ring,
          coeff_single_same, Int.negOnePow_two_mul]
        simp
      · rw [coeff_single_of_ne hj, map_zero, mul_zero,
          coeff_single_of_ne (by simp only [nsmul_eq_mul]; omega)]
    · rw [intSeries, signedDouble_coeff_of_odd _ _ he, coeff_single_of_ne]
      rintro rfl
      exact he ⟨2 * t, by simp; ring⟩
  rw [blockPoincare, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Garside.Perm.sum_pow_invCount, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => hs t

/-- The expansion at `q = 0` sends `a` to `X`. -/
theorem halfPowerExpansion_a :
    halfPowerExpansion (AQField.a : AQField) = HahnSeries.C RatFunc.X := by
  rw [halfPowerExpansion, RingHom.comp_apply, AQField.a, AQField.var, Units.val_mk0,
    DAHA.TypeA.rightOrderHom, IsFractionRing.lift_algebraMap]
  simp [DAHA.TypeA.expansionHom, HahnSeries.C_apply, doubleExponent]

/-- The expansion at `q = 0` sends `q` to `v ^ 2`. -/
theorem halfPowerExpansion_q :
    halfPowerExpansion (AQField.q : AQField) = HahnSeries.single 2 1 := by
  rw [halfPowerExpansion, RingHom.comp_apply, AQField.q, AQField.var, Units.val_mk0,
    DAHA.TypeA.rightOrderHom, IsFractionRing.lift_algebraMap]
  simp [DAHA.TypeA.expansionHom, doubleExponent]

variable {n m : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **The Euler characteristic of the cable of the inverted word** is, up to a sign and a
monomial, the Poincaré polynomial times the invariant of the closure coloured by columns. -/
theorem eulerIdentity_of_blockSum {k : Type} [Field k] (h : endColours w μ = μ) {w₀ : ℤ}
    (hsum : eulerCharacteristic (colouredComplex k μ rfl (flipLetters w)) w₀ =
      ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin (∑ a, μ a)) => ∀ y,
          ((cableSlot μ rfl (Equiv.refl _)).symm (x y)).1 =
            ((cableSlot μ rfl (Equiv.refl _)).symm y).1),
        single (Garside.Perm.invCount x : ℤ) 1 *
          HahnSeries.C (LaurentPolynomial.T (SymColour.braidExp
            (cableBraid μ rfl (flipLetters w) (Equiv.refl _) * Hecke.positivePermBraid x) - w₀)) *
          braidEuler ⟨_, cableBraid μ rfl (flipLetters w) (Equiv.refl _) *
            Hecke.positivePermBraid x⟩)
    (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsLabelledClosure w f L) (W : (Fin m → YoungDiagram) → Homfly.AQField)
    (hW : Homfly.IsColouredHomfly L W) :
    ∃ (ε : ℤˣ) (s t w₁ : ℤ),
      mirrorSeries (eulerCharacteristic (colouredComplex k μ rfl (flipLetters w)) w₁) =
        HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
          intSeries (blockPoincare μ) *
          Homfly.halfPowerExpansion
            (W fun c => YoungDiagram.ofRowLens (List.replicate (μ (f c)) 1)
              (List.pairwise_replicate_of_refl).sortedGE) := by
  obtain ⟨φ, lab, e, hfc, he, hμ⟩ := exists_isFramedClosure_of_isLabelledClosure h hL
  set A : (LaurentSeries (RatFunc ℚ))ˣ :=
    Units.mk0 (HahnSeries.C (RatFunc.X : RatFunc ℚ)⁻¹)
      (HahnSeries.C_ne_zero (inv_ne_zero RatFunc.X_ne_zero)) with hAdef
  set Q : (LaurentSeries (RatFunc ℚ))ˣ :=
    Units.mk0 (single (2 : ℤ) (-1 : RatFunc ℚ)) (by simp) with hQdef
  have hsingle : ∀ (j : ℤ) (p : LaurentPolynomial ℤ), mirrorSeries (single j p) =
      single (2 * j) ((((j.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) * mirrorCoeff p) :=
      fun j p => by
    have h1 := mirrorSeries_single_mul_map j p 1
    rw [map_one intSeries, mul_one] at h1
    rw [← h1]
    congr 1
    rw [show (1 : LaurentSeries ℤ).map (Int.castRingHom (LaurentPolynomial ℤ)) = 1 from by
      ext k; by_cases hk : k = 0 <;> simp [HahnSeries.coeff_one, hk], mul_one]
  have hC : ∀ r : ℤ, mirrorSeries (HahnSeries.C (LaurentPolynomial.T r)) =
      (A : LaurentSeries (RatFunc ℚ)) ^ r := fun r => by
    rw [HahnSeries.C_apply, hsingle, mirrorCoeff_T, hAdef, Units.val_mk0, ← map_zpow₀,
      HahnSeries.C_apply]
    simp
  have hA : (A : LaurentSeries (RatFunc ℚ)) =
      mirrorSeries (HahnSeries.C (LaurentPolynomial.T 1)) := by rw [hC, zpow_one]
  have hQ : (Q : LaurentSeries (RatFunc ℚ)) = mirrorSeries (single 1 1) := by
    rw [hsingle, map_one mirrorCoeff]
    simp [hQdef]
  have hinj : Function.Injective mirrorSeries := by
    refine signedDouble_injective _ ?_
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    by_contra hp0
    obtain ⟨k, q, hq⟩ := LaurentPolynomial.exists_T_pow p
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact hp0 ((LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hq.symm)
    have h2 := congrArg mirrorCoeff hq
    rw [map_mul, hp, zero_mul, mirrorCoeff, LaurentPolynomial.eval₂_toLaurent] at h2
    let _ : Invertible (RatFunc.X : RatFunc ℚ) := invertibleOfNonzero RatFunc.X_ne_zero
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← invOf_eq_inv,
      ← Polynomial.eval₂_reverse_eq_zero_iff] at h2
    simp only [invOf_eq_inv, inv_inv] at h2
    have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (q.reverse.map (Int.castRingHom ℚ)) = 0 := by
      rw [← h2, ← RatFunc.algebraMap_X, show Int.castRingHom (RatFunc ℚ) =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
          (Polynomial.C.comp (Int.castRingHom ℚ)) from RingHom.ext_int _ _,
        ← Polynomial.hom_eval₂]
      rfl
    rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
      Polynomial.map_eq_zero_iff Int.cast_injective, Polynomial.reverse_eq_zero] at h3
    exact hq0 h3
  have hΨa : halfPowerExpansion (AQField.a : AQField) =
      ((A⁻¹ : (LaurentSeries (RatFunc ℚ))ˣ) : LaurentSeries (RatFunc ℚ)) := by
    rw [Units.val_inv_eq_inv_val, hAdef, Units.val_mk0, map_inv₀, inv_inv]
    exact halfPowerExpansion_a
  have hΨq : halfPowerExpansion (AQField.q : AQField) = -(Q : LaurentSeries (RatFunc ℚ)) := by
    rw [hQdef, Units.val_mk0, ← single_neg, neg_neg]
    exact halfPowerExpansion_q
  have key := ColumnColoured.sum_braidEuler_mirrored_cable (ι := mirrorSeries) hinj hA hQ
    (Ψ := halfPowerExpansion) hΨa hΨq hfc he hW (fun c => μ (f c)) (sz := μ) hμ rfl
  have hA0 : (A : LaurentSeries (RatFunc ℚ)) ≠ 0 := A.ne_zero
  have hmirror : mirrorSeries
      (eulerCharacteristic (colouredComplex k μ rfl (flipLetters w)) w₀) =
      (A : LaurentSeries (RatFunc ℚ)) ^ (-w₀) *
        ((∏ a, ∑ π : Equiv.Perm (Fin (μ a)),
            ((Q : LaurentSeries (RatFunc ℚ)) ^ 2) ^ Garside.Perm.invCount π) *
          (((A⁻¹ : (LaurentSeries (RatFunc ℚ))ˣ) : LaurentSeries (RatFunc ℚ)) ^
              (∑ c, φ c * μ (f c)) *
            (-(Q : LaurentSeries (RatFunc ℚ))) ^
              (-∑ c, φ c * ((μ (f c) : ℤ) * ((μ (f c) : ℤ) - 1))) *
            halfPowerExpansion (W fun c => (YoungDiagram.Std.column (μ (f c))).shape))) := by
    rw [hsum, map_sum, ← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul mirrorSeries, map_mul mirrorSeries, hC, sub_eq_add_neg, zpow_add₀ hA0,
      show (single (Garside.Perm.invCount x : ℤ) (1 : LaurentPolynomial ℤ)) =
        single 1 1 ^ Garside.Perm.invCount x by simp [single_pow], map_pow, ← hQ]
    unfold flipLetters
    ring
  have hP : (∏ a, ∑ π : Equiv.Perm (Fin (μ a)),
      ((Q : LaurentSeries (RatFunc ℚ)) ^ 2) ^ Garside.Perm.invCount π) =
      intSeries (blockPoincare μ) := by
    rw [intSeries_blockPoincare]
    refine Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun π _ => ?_
    rw [hQdef, Units.val_mk0, single_pow (2 : ℤ)]
    norm_num
  set E := ∑ c, φ c * μ (f c)
  set K := -∑ c, φ c * ((μ (f c) : ℤ) * ((μ (f c) : ℤ) - 1))
  refine ⟨1, w₀ + E, 2 * K, w₀, ?_⟩
  rw [hmirror, hP]
  simp only [hAdef, hQdef, Units.val_inv_eq_inv_val, Units.val_mk0, column_eq_ofRowLens_replicate,
    ← single_neg, neg_neg, map_inv₀, inv_inv, inv_zpow', ← map_zpow₀]
  rw [show (single (2 : ℤ) (1 : RatFunc ℚ)) ^ K = single (2 * K) 1 by
    rw [RatFunc.single_zpow 2, RatFunc.single_zpow (2 * K), zpow_mul]]
  rw [show ∀ a b c d e : LaurentSeries (RatFunc ℚ), a * (b * (c * d * e)) = a * c * d * b * e
    from fun a b c d e => by ring]
  simp only [HahnSeries.C_apply, single_mul_single]
  rw [zpow_add₀ RatFunc.X_ne_zero]
  simp

end Soergel.Singular

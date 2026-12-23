import Canon.Lemmas.Soergel.EulerHomfly
import Canon.Lemmas.Soergel.Hochschild

/-!
# Triply graded homology does not vanish

The HOMFLY-PT polynomial of a closed braid takes the value `1` at `(a, z) = (2, 3/2)`, where the
skein relation is solved by the constant `1`, so it is not zero; as `q - q⁻¹` satisfies no
polynomial equation over `ℤ[a, a⁻¹]`, neither is the Euler characteristic of the triply graded
homology, and so this homology has a nonzero part.

## Main results

* `Soergel.exists_nontrivial_HHH_rouquierEH`.
-/

noncomputable section

namespace Soergel

open Braid LaurentPolynomial

/-- The HOMFLY-PT polynomial of a closed braid is not zero. -/
theorem homflyPT_closureDiagram_ne_zero (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    LinkPoly.homflyPT (closureDiagram w) (closureOrientation w) ≠ 0 := by
  let a₀ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
    Units.map (C : LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom
      (isUnit_T 1).unit
  have ha₀ : (a₀ : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1) := rfl
  let α : ℚˣ := Units.mk0 2 two_ne_zero
  let ζ : ℚˣ := Units.mk0 (3 / 2) (by norm_num)
  let ψ : LaurentPolynomial (LaurentPolynomial ℤ) →+* ℚ :=
    eval₂ (eval₂ (Int.castRingHom ℚ) α) ζ
  have hψ : ψ (T 1) = 3 / 2 := by simp [ψ, ζ]
  have hA : Units.map (ψ : _ →* ℚ) a₀ = α⁻¹⁻¹ := by
    ext
    simp [ψ, ha₀, α]
  have hF := (LinkPoly.isHomflyPT_homflyPT ha₀).map ψ
  rw [hψ, hA] at hF
  have key := LinkPoly.IsHomflyPT.apply_closureDiagram_eq_of_skein_of_markovEquiv hF
    (by norm_num) (by norm_num [α]) (P := fun _ => (1 : ℚ)) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by norm_num [α]) rfl m w
  intro h
  simp only at key
  rw [h, map_zero] at key
  exact zero_ne_one key

/-- A polynomial that vanishes at `q - q⁻¹` is zero. -/
theorem eval₂_single_sub_single_injective {S : Type*} [CommRing S] [IsDomain S]
    (u : (LaurentSeries S)ˣ)
    (hu : (u : LaurentSeries S) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1) :
    Function.Injective (eval₂ (HahnSeries.C : S →+* LaurentSeries S) u) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  obtain ⟨N, p, hp⟩ := exists_T_pow f
  suffices p = 0 by
    rw [this, map_zero] at hp
    exact ((isUnit_T (N : ℤ)).mul_left_eq_zero).mp hp.symm
  have hev : p.eval₂ (HahnSeries.C : S →+* LaurentSeries S) (u : LaurentSeries S) = 0 := by
    rw [← eval₂_toLaurent, hp, map_mul, hf, zero_mul]
  by_contra hne
  -- clear the denominators: `q ^ d * p(q - q⁻¹)` is a polynomial with constant term `± p_d`
  let G : Polynomial S := ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff j) * Polynomial.X ^ (p.natDegree - j) * (Polynomial.X ^ 2 - 1) ^ j
  let ι : Polynomial S →+* LaurentSeries S :=
    Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single 1 1)
  have hι : Function.Injective ι := by
    have h : ι = (HahnSeries.ofPowerSeries ℤ S).comp Polynomial.coeToPowerSeries.ringHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ι]
    rw [h]
    exact HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective S)
  have hG : ι G =
      HahnSeries.single 1 1 ^ p.natDegree * p.eval₂ HahnSeries.C (u : LaurentSeries S) := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : HahnSeries.single (1 : ℤ) (1 : S) * (u : LaurentSeries S) =
        HahnSeries.single 1 1 ^ 2 - 1 := by
      rw [hu, mul_sub, sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      norm_num
    simp only [ι, map_mul, map_pow, map_sub, map_one, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [← h, mul_pow, mul_assoc (HahnSeries.C (p.coeff j)), ← mul_assoc (_ ^ _) (_ ^ j),
      ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    ring
  rw [hev, mul_zero, ← map_zero ι] at hG
  have hc := congrArg (fun P : Polynomial S => P.coeff 0) (hι hG)
  simp only [G, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single p.natDegree] at hc
  · rw [Nat.sub_self, if_pos rfl, mul_one, Polynomial.coeff_zero_eq_eval_zero] at hc
    simp [hne] at hc
  · intro j hj hjd
    rw [if_neg (by have := Finset.mem_range.mp hj; omega)]
    simp
  · exact fun h => absurd (Finset.self_mem_range_succ _) h

/-- **The triply graded homology of a braid word has a nonzero part**, as its Euler
characteristic is the HOMFLY-PT polynomial of the closure, which is not zero. -/
theorem exists_nontrivial_HHH_rouquierEH {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) :
    ∃ a j b : ℤ, Nontrivial (HHH (rouquierEH ℚ n w) a j b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_contra hall
  simp only [not_exists, not_nontrivial_iff_subsingleton] at hall
  have h1 : IsUnit (HahnSeries.single (-1) 1 : LaurentSeries (LaurentPolynomial ℤ)) :=
    IsUnit.of_mul_eq_one (HahnSeries.single 1 1) (by
      rw [HahnSeries.single_mul_single]
      norm_num)
  have h2 : IsUnit (1 - HahnSeries.single 2 1 : LaurentSeries (LaurentPolynomial ℤ)) := by
    refine HahnSeries.isUnit_of_orderTop_pos ?_
    rw [sub_sub_cancel_left, HahnSeries.orderTop_neg, HahnSeries.orderTop_single one_ne_zero]
    norm_num
  obtain ⟨u, hu⟩ := (h1.mul h2).neg
  replace hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1 := by
    rw [hu, mul_sub, mul_one, HahnSeries.single_mul_single]
    norm_num
  have heq := eulerCharacteristic_rouquierEH_mul_eq_homflyPT hn w u hu
  set e := Multiplicative.toAdd
    (BraidGroup.exponentSum (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w)))
  have hcoeff : eulerCoeff (rouquierEH ℚ (m + 1) w) e = 0 := by
    funext q
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    have f := HHH.equivTripleHomology (rouquierEH ℚ (m + 1) w)
      (q - ((m + 1 : ℕ) : ℤ) - 2 * (((m + 1 : ℕ) : ℤ) - x.1)) (((m + 1 : ℕ) : ℤ) - x.1) x.2
    rw [sub_sub_cancel, sub_add_cancel] at f
    have := hall (q - ((m + 1 : ℕ) : ℤ) - 2 * (((m + 1 : ℕ) : ℤ) - x.1))
      (((m + 1 : ℕ) : ℤ) - x.1) x.2
    have : Subsingleton (tripleHomology (rouquierEH ℚ (m + 1) w) x.1
        (q - ((m + 1 : ℕ) : ℤ)) x.2) := f.symm.toEquiv.subsingleton
    rw [Module.finrank_zero_of_subsingleton]
    simp
  have hχ : eulerCharacteristic (rouquierEH ℚ (m + 1) w) e = 0 := by
    rw [eulerCharacteristic, dif_pos (by simp [hcoeff])]
    ext q
    simp [hcoeff]
  rw [hχ, mul_zero] at heq
  have hC : (HahnSeries.C (T 1 - T (-1)) : LaurentSeries (LaurentPolynomial ℤ)) ≠ 0 := by
    refine HahnSeries.C_ne_zero fun h => ?_
    have h' := congrArg LaurentPolynomial.degree (sub_eq_zero.mp h)
    rw [degree_T, degree_T] at h'
    exact absurd (WithBot.coe_injective h') (by norm_num)
  refine homflyPT_closureDiagram_ne_zero m w
    (eval₂_single_sub_single_injective u hu ?_)
  rw [map_zero]
  exact (mul_eq_zero.mp heq.symm).resolve_left hC

end Soergel

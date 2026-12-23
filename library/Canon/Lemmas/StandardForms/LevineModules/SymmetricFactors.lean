/-
Self-conjugate rational divisors of an integral Laurent polynomial with unit value at `1` have
symmetric integral generators with value `1` at `1`.
-/
import Canon.Lemmas.Alexander.Blanchfield.SeifertPairing
import Canon.Lemmas.Alexander.RationalModule
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Span

/-!
# Symmetric factors

Let `Δ` be an integral Laurent polynomial with `Δ(1) = ± 1`.  By Gauss' lemma a rational factor of
`Δ` is up to a unit an integral `l` with `l(1) = 1`.  If it is associated to its conjugate then
`l(T⁻¹) = T ^ n l(T)`; the value `l(-1)` is odd, so `n` is even and a power of `T` makes `l`
symmetric.  The same parity makes `T - T⁻¹` prime to `Δ` over the rationals.
-/

open LaurentPolynomial
open Polynomial (toLaurent toLaurent_C toLaurent_X_pow toLaurent_C_mul_X_pow toLaurent_injective)

namespace StandardForms.LevineModules

/-- Passing to rational coefficients commutes with the inclusion of the polynomials. -/
theorem mapRingHom_toLaurent (p : Polynomial ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (toLaurent p) =
      toLaurent (p.map (Int.castRingHom ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow,
      Alexander.mapRingHom_C_mul_T]
    rfl

/-- Conjugation does not change the value at a unit of the integers. -/
theorem eval₂_invert (a : ℤˣ) (f : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) a (invert f) = eval₂ (RingHom.id ℤ) a f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n c =>
    rw [map_mul invert, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, zpow_neg,
      Int.units_inv_eq_self]

/-- The value at `-1` of an integral Laurent polynomial has the parity of its value at `1`. -/
theorem two_dvd_eval₂_neg_one_sub (f : ℤ[T;T⁻¹]) :
    2 ∣ eval₂ (RingHom.id ℤ) (-1) f - eval₂ (RingHom.id ℤ) 1 f := by
  obtain ⟨c, hc⟩ := Alexander.T_sub_one_dvd_sub_C_eval₂_one f
  refine ⟨-eval₂ (RingHom.id ℤ) (-1) c, ?_⟩
  have h := congrArg (eval₂ (RingHom.id ℤ) (-1)) hc
  rw [map_sub, map_mul, map_sub, map_one, eval₂_C, eval₂_T, zpow_one, Units.val_neg,
    Units.val_one, RingHom.id_apply] at h
  linear_combination h

/-- An integral Laurent polynomial with value `± 1` at `1` does not vanish at `-1`. -/
theorem eval₂_neg_one_ne_zero {f : ℤ[T;T⁻¹]} (h : IsUnit (eval₂ (RingHom.id ℤ) 1 f)) :
    eval₂ (RingHom.id ℤ) (-1) f ≠ 0 := fun h0 => by
  have h2 := two_dvd_eval₂_neg_one_sub f
  rw [h0, zero_sub, dvd_neg] at h2
  exact absurd (isUnit_of_dvd_unit h2 h) (by decide)

/-- An integral Laurent polynomial is congruent to its value at a unit `a` modulo `T - a`. -/
theorem T_sub_C_dvd_sub_C_eval₂ (a : ℤˣ) (f : ℤ[T;T⁻¹]) :
    (T 1 - C (a : ℤ) : ℤ[T;T⁻¹]) ∣ f - C (eval₂ (RingHom.id ℤ) a f) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  set π := Ideal.Quotient.mk (Ideal.span {(T 1 - C (a : ℤ) : ℤ[T;T⁻¹])})
  have h1 : π (T 1) = π (C (a : ℤ)) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  have hu : IsUnit (π (C (a : ℤ))) := (a.isUnit.map C).map π
  have hn : ∀ n : ℤ, π (T n) = π (C ((a ^ n : ℤˣ) : ℤ)) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [T_add, map_mul, ih, h1, ← map_mul, ← map_mul, ← Units.val_mul, ← zpow_add_one]
    | pred i ih =>
      refine hu.mul_left_injective ?_
      show π (T (-(i : ℤ) - 1)) * π (C (a : ℤ)) = _
      rw [← h1, ← map_mul, ← T_add, sub_add_cancel, ih, h1]
      dsimp only
      rw [← map_mul, ← map_mul,
        ← Units.val_mul, ← zpow_add_one, sub_add_cancel]
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add π, map_add, map_add C, map_add π, hp, hq]
  | C_mul_T n b =>
    rw [map_mul π, hn, ← map_mul π, eval₂_C_mul_T, RingHom.id_apply, ← map_mul C]

/-- Over the rationals `T - T⁻¹` is prime to an integral Laurent polynomial with value `± 1`
at `1`. -/
theorem isCoprime_T_sub_invert_T {Δ : ℤ[T;T⁻¹]} (h : IsUnit (eval₂ (RingHom.id ℤ) 1 Δ)) :
    IsCoprime ((T 1 : ℚ[T;T⁻¹]) - invert (T 1))
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) := by
  set ι := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  have key : ∀ a : ℤˣ, eval₂ (RingHom.id ℤ) a Δ ≠ 0 →
      IsCoprime ((T 1 : ℚ[T;T⁻¹]) - C ((a : ℤ) : ℚ)) (ι Δ) := by
    intro a ha
    obtain ⟨c, hc⟩ := T_sub_C_dvd_sub_C_eval₂ a Δ
    have hC : ∀ x : ℤ, ι (C x) = C (x : ℚ) := fun x => by
      have h := Alexander.mapRingHom_C_mul_T x 0
      rwa [T_zero, mul_one, T_zero, mul_one] at h
    have hc' := congrArg ι hc
    rw [map_sub, map_mul, map_sub, hC, hC, Alexander.mapRingHom_T] at hc'
    set v : ℚ := ((eval₂ (RingHom.id ℤ) a Δ : ℤ) : ℚ) with hv
    have hv0 : v ≠ 0 := Int.cast_ne_zero.2 ha
    refine ⟨-(C v⁻¹ * ι c), C v⁻¹, ?_⟩
    have hvv : (C v⁻¹ : ℚ[T;T⁻¹]) * C v = 1 := by rw [← map_mul, inv_mul_cancel₀ hv0, map_one]
    linear_combination (C v⁻¹ : ℚ[T;T⁻¹]) * hc' + hvv
  have h1 := key 1 h.ne_zero
  have h2 := key (-1) (eval₂_neg_one_ne_zero h)
  simp only [Units.val_one, Int.cast_one, map_one, Units.val_neg, Int.cast_neg, map_neg,
    sub_neg_eq_add] at h1 h2
  have hT : (T (-1) : ℚ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  rw [show (T 1 : ℚ[T;T⁻¹]) - invert (T 1) = T (-1) * ((T 1 - 1) * (T 1 + 1)) by
    rw [invert_T]; linear_combination (-(T 1 : ℚ[T;T⁻¹])) * hT]
  exact (isCoprime_mul_unit_left_left (isUnit_T (-1)) _ _).2 (h1.mul_left h2)

/-- **Symmetric integral generators.**  A rational factor, associated to its conjugate, of an
integral Laurent polynomial with value `± 1` at `1` generates the same ideal as a symmetric
integral Laurent polynomial with value `1` at `1`. -/
theorem exists_symmetric_span_eq {Δ : ℤ[T;T⁻¹]} (hΔ : IsUnit (eval₂ (RingHom.id ℤ) 1 Δ))
    {d : ℚ[T;T⁻¹]} (hd : d ∣ AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
    (hass : Associated (invert d) d) :
    ∃ P : ℤ[T;T⁻¹], invert P = P ∧ eval₂ (RingHom.id ℤ) 1 P = 1 ∧
      Ideal.span {AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) P} = Ideal.span {d} := by
  set ι := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hι
  have hιinj : Function.Injective ι := fun x y hxy => AddMonoidAlgebra.ext (Finsupp.ext fun m => by
    have := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff m) hxy
    simpa [hι] using this)
  -- a primitive integral polynomial `p` associated to `d`
  obtain ⟨n, f, hf⟩ := d.exists_T_pow
  obtain ⟨b, hb', hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  set p := g.primPart with hp
  have hΔ0 : Δ ≠ 0 := fun h0 => hΔ.ne_zero (by rw [h0, map_zero])
  have hd0 : d ≠ 0 := fun h0 => hΔ0 <| hιinj <| by
    rw [map_zero]
    exact zero_dvd_iff.1 (h0 ▸ hd)
  have hf0 : f ≠ 0 := fun h0 => hd0 <| (isUnit_T (n : ℤ)).mul_left_eq_zero.1 <| by
    rw [← hf, h0, map_zero]
  have hfC : b • f = Polynomial.C (b : ℚ) * f := by
    rw [← Polynomial.smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  rw [algebraMap_int_eq, hfC, g.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C,
    ← hp] at hb
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb')
  have hc0 : (Int.castRingHom ℚ) g.content ≠ 0 := fun h0 => hf0 <| by
    rw [h0, map_zero, zero_mul] at hb
    exact (mul_eq_zero.1 hb.symm).resolve_left (Polynomial.C_ne_zero.2 hb0)
  have hpd : Associated (toLaurent (p.map (Int.castRingHom ℚ))) d := by
    have h := congrArg toLaurent hb
    rw [map_mul, map_mul, toLaurent_C, toLaurent_C, hf] at h
    have h1 : IsUnit (C ((Int.castRingHom ℚ) g.content) : ℚ[T;T⁻¹]) := (IsUnit.mk0 _ hc0).map C
    have h2 : IsUnit (C (b : ℚ) : ℚ[T;T⁻¹]) := (IsUnit.mk0 _ hb0).map C
    refine (associated_isUnit_mul_left_iff h1).1 ?_
    rw [h]
    exact (associated_isUnit_mul_left_iff h2).2 (associated_mul_unit_left _ _ (isUnit_T _))
  -- Gauss' lemma gives its value at `1`
  obtain ⟨m, D, hD⟩ := Δ.exists_T_pow
  obtain ⟨w, hw⟩ := hpd.dvd.trans hd
  obtain ⟨j, w', hw'⟩ := w.exists_T_pow
  have hdiv : p ∣ D * Polynomial.X ^ j := by
    refine (g.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map ℚ).2
      ⟨w' * Polynomial.X ^ m, ?_⟩
    refine toLaurent_injective ?_
    rw [algebraMap_int_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_mul,
      map_mul, map_mul, toLaurent_X_pow, toLaurent_X_pow, hw', ← mapRingHom_toLaurent, hD,
      map_mul, hw, Alexander.mapRingHom_T, ← hp]
    ring
  have hp1 : IsUnit (p.eval 1) := by
    have h1 := Polynomial.eval_dvd (x := (1 : ℤ)) hdiv
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at h1
    refine isUnit_of_dvd_unit h1 ?_
    have h2 := congrArg (eval₂ (RingHom.id ℤ) 1) hD
    rw [map_mul, eval₂_T, one_zpow, Units.val_one, mul_one, eval₂_toLaurent,
      Units.val_one] at h2
    rwa [← Polynomial.eval₂_id, h2]
  -- the normalised generator `l`
  obtain ⟨l, hl⟩ : ∃ l : ℤ[T;T⁻¹], l = C (p.eval 1) * toLaurent p := ⟨_, rfl⟩
  have hl1 : eval₂ (RingHom.id ℤ) 1 l = 1 := by
    rw [hl, map_mul, eval₂_C, eval₂_toLaurent, Units.val_one, Polynomial.eval₂_id,
      RingHom.id_apply, Int.isUnit_mul_self hp1]
  have hld : Associated (ι l) d := by
    rw [hl, map_mul, mapRingHom_toLaurent]
    exact (associated_unit_mul_left _ _ ((hp1.map C).map ι)).trans hpd
  obtain ⟨u, hu⟩ := hld.trans (hass.symm.trans (hld.map invert).symm)
  obtain ⟨k, a, -, hua⟩ := isUnit_iff_exists_C_mul_T.mp u.isUnit
  rw [hua, Alexander.invert_mapRingHom] at hu
  have ha : a = 1 := by
    have h := congrArg (eval₂ (RingHom.id ℚ) 1) hu
    simp only [hι] at h
    rw [map_mul (eval₂ (RingHom.id ℚ) 1), Alexander.eval₂_one_mapRingHom,
      Alexander.eval₂_one_mapRingHom, map_mul, hl1,
      eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one] at h
    rw [eval₂_invert, hl1] at h
    simpa using h
  subst ha
  rw [map_one, one_mul, ← Alexander.mapRingHom_T, ← map_mul] at hu
  have hsym : invert l = l * T k := (hιinj hu).symm
  -- the exponent is even
  have hk : Even k := by
    by_contra hk
    have h := congrArg (eval₂ (RingHom.id ℤ) (-1)) hsym
    rw [eval₂_invert, map_mul, eval₂_T, (Int.not_even_iff_odd.1 hk).neg_one_zpow, Units.val_neg,
      Units.val_one, mul_neg, mul_one] at h
    exact eval₂_neg_one_ne_zero (hl1 ▸ isUnit_one) (by omega)
  obtain ⟨e, rfl⟩ := hk
  refine ⟨T e * l, ?_, ?_, ?_⟩
  · rw [map_mul, invert_T, hsym, mul_comm l, ← mul_assoc, ← T_add, neg_add_cancel_left]
  · rw [map_mul, hl1, eval₂_T, one_zpow, Units.val_one, mul_one]
  · rw [Ideal.span_singleton_eq_span_singleton, map_mul, Alexander.mapRingHom_T]
    exact (associated_unit_mul_left _ _ (isUnit_T e)).trans hld

end StandardForms.LevineModules

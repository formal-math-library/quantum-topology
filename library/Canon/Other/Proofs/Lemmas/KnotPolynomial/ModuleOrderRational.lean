import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingCharpoly
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Orders of modules over `ℤ[T;T⁻¹]` on which `T - 1` is surjective

For a finitely generated module over `ℤ[T;T⁻¹]` on which `T - 1` is surjective, the Fitting ideal
has an element with value `1` at `1`, so every order has value `±1` there. An order of a module
with nonzero Fitting ideal is the characteristic polynomial of `T` on the rationalised module, up
to a unit of `ℚ[T;T⁻¹]`: by Gauss's lemma, passing to the smallest principal ideal commutes with
rationalisation. The Fitting ideal need not be principal.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial Submodule

namespace Canon

/-- If an element `c` acts surjectively on a finitely generated module, the Fitting ideal has an
element congruent to `1` modulo `c`. -/
theorem exists_mem_fittingIdeal_dvd_sub_one {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] {c : R} (hc : Function.Surjective fun m : M => c • m) :
    ∃ d ∈ fittingIdeal R M, c ∣ d - 1 := by
  classical
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose y hy using fun k => hc (x k)
  choose B hB using fun k => (mem_span_range_iff_exists_fun R).1 (hx ▸ mem_top : y k ∈ _)
  let A : Matrix (Fin n) (Fin n) R := 1 - c • Matrix.of B
  refine ⟨A.det, Ideal.subset_span ⟨n, x, A, hx, fun k => ?_, rfl⟩, ?_⟩
  · have h : ∑ j, (c * B k j) • x j = x k := by
      simp only [mul_smul, ← Finset.smul_sum, hB k]
      exact hy k
    simp [A, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, h]
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
      RingHom.map_det, sub_eq_zero]
    have h1 : (Ideal.Quotient.mk (Ideal.span {c})).mapMatrix A = 1 := by
      ext i j
      have : Ideal.Quotient.mk (Ideal.span {c}) c = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c)
      simp [A, Matrix.one_apply, apply_ite (Ideal.Quotient.mk (Ideal.span {c})), this]
    rw [h1, Matrix.det_one]

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] {Δ : ℤ[T;T⁻¹]}

/-- If `T - 1` is surjective on a finitely generated module, the Fitting ideal has an element
with value `1` at `1`. -/
theorem exists_mem_fittingIdeal_eval_one [Module.Finite ℤ[T;T⁻¹] M]
    (h : Function.Surjective fun m : M => (T 1 - 1 : ℤ[T;T⁻¹]) • m) :
    ∃ d ∈ fittingIdeal ℤ[T;T⁻¹] M, eval₂ (RingHom.id ℤ) (1 : ℤˣ) d = 1 := by
  obtain ⟨d, hd, e, he⟩ := exists_mem_fittingIdeal_dvd_sub_one h
  refine ⟨d, hd, sub_eq_zero.1 ?_⟩
  have := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) he
  simpa [map_sub, eval₂_T] using this

/-- If `T - 1` is surjective on a finitely generated module, its Fitting ideal is not zero. -/
theorem fittingIdeal_ne_bot_of_surjective [Module.Finite ℤ[T;T⁻¹] M]
    (h : Function.Surjective fun m : M => (T 1 - 1 : ℤ[T;T⁻¹]) • m) :
    fittingIdeal ℤ[T;T⁻¹] M ≠ ⊥ := by
  obtain ⟨d, hd, h1⟩ := exists_mem_fittingIdeal_eval_one h
  intro hbot
  rw [hbot, Ideal.mem_bot] at hd
  simp [hd] at h1

/-- If `T - 1` is surjective on a finitely generated module, every order has value `±1` at `1`. -/
theorem IsModuleOrder.isUnit_eval_one [Module.Finite ℤ[T;T⁻¹] M]
    (hΔ : IsModuleOrder ℤ[T;T⁻¹] M Δ)
    (h : Function.Surjective fun m : M => (T 1 - 1 : ℤ[T;T⁻¹]) • m) :
    IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ) := by
  obtain ⟨d, hd, h1⟩ := exists_mem_fittingIdeal_eval_one h
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.1 (hΔ.1 hd)
  rw [map_mul] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- A power of the variable is unchanged when read in `ℚ`. -/
@[simp] lemma laurentIntToRat_T (n : ℤ) : laurentIntToRat (T n) = T n := by
  simpa using laurentIntToRat_C_mul_T 1 n

/-- A Laurent polynomial over `ℤ` read in `ℚ` commutes with reading polynomials as Laurent
polynomials. -/
lemma laurentIntToRat_toLaurent (p : Polynomial ℤ) :
    laurentIntToRat p.toLaurent = (p.map (Int.castRingHom ℚ)).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- Gauss's lemma for Laurent polynomials: a primitive polynomial dividing a Laurent polynomial
over `ℚ` divides it over `ℤ`. -/
lemma dvd_of_laurentIntToRat_dvd {g : Polynomial ℤ} (hg : g.IsPrimitive) {f : ℤ[T;T⁻¹]}
    (h : laurentIntToRat g.toLaurent ∣ laurentIntToRat f) : g.toLaurent ∣ f := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨m, w', hw'⟩ := exists_T_pow w
  obtain ⟨n, f', hf'⟩ := exists_T_pow f
  have e : g.map (Int.castRingHom ℚ) * (w' * Polynomial.X ^ n) =
      (f' * Polynomial.X ^ m).map (Int.castRingHom ℚ) := by
    refine Polynomial.toLaurent_injective ?_
    simp only [map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_pow,
      ← laurentIntToRat_toLaurent, hf', hw', hw, laurentIntToRat_T]
    simp only [Polynomial.toLaurent_X, T_pow]
    ring_nf
  have hdvd : g ∣ f' * Polynomial.X ^ m :=
    (hg.dvd_iff_fraction_map_dvd_fraction_map ℚ).2 ⟨_, e.symm⟩
  have := map_dvd Polynomial.toLaurent hdvd
  rw [map_mul, hf', Polynomial.toLaurent_X_pow] at this
  exact ((((isUnit_T _).dvd_mul_right).1 this) |> (isUnit_T _).dvd_mul_right.1)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- An order of a module with nonzero Fitting ideal is, up to a unit of `ℚ[T;T⁻¹]`, the
characteristic polynomial of `T` on a rational vector space spanned by the module modulo
torsion. -/
theorem IsModuleOrder.finite_and_associated_charpoly (hΔ : IsModuleOrder ℤ[T;T⁻¹] M Δ)
    (φ : V ≃ₗ[ℚ] V) (ι : M →+ V) (hT : ∀ m, ι ((T 1 : ℤ[T;T⁻¹]) • m) = φ (ι m))
    (hker : ∀ m, ι m = 0 → ∃ N : ℕ, N ≠ 0 ∧ N • m = 0) (hspan : span ℚ (Set.range ι) = ⊤)
    (hne : fittingIdeal ℤ[T;T⁻¹] M ≠ ⊥) :
    ∃ h : Module.Finite ℚ V, Associated (laurentIntToRat Δ)
      (Polynomial.toLaurent (@LinearMap.charpoly ℚ _ _ _ _ _ h φ.toLinearMap)) := by
  obtain ⟨h, hmap⟩ := finite_and_map_fittingIdeal_eq_span_charpoly φ ι hT hker hspan hne
  refine ⟨h, ?_⟩
  set χ := @LinearMap.charpoly ℚ _ _ _ _ _ h φ.toLinearMap
  have hχ0 : χ ≠ 0 := (@LinearMap.charpoly_monic ℚ _ _ _ _ _ h φ.toLinearMap).ne_zero
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) χ
  set p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) χ
  have hp : p.map (Int.castRingHom ℚ) = Polynomial.C (b : ℚ) * χ := by
    rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
    exact hb
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hbM)
  have hcont : ((p.content : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h0 => by
    rw [Polynomial.content_eq_zero_iff] at h0
    rw [h0, Polynomial.map_zero] at hp
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hb0) hχ0 hp.symm
  have hassoc : Associated (laurentIntToRat p.primPart.toLaurent) χ.toLaurent := by
    rw [laurentIntToRat_toLaurent]
    refine Associated.map Polynomial.toLaurent ?_
    have hp' := hp
    rw [p.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C] at hp'
    exact (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hcont.isUnit)).symm.trans
      (hp' ▸ associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hb0.isUnit))
  refine associated_of_dvd_dvd ?_ ?_
  · rw [← Ideal.span_singleton_le_span_singleton, ← hmap]
    exact (Ideal.map_mono hΔ.1).trans (by rw [Ideal.map_span, Set.image_singleton])
  · refine hassoc.dvd'.trans (map_dvd laurentIntToRat (Ideal.span_singleton_le_span_singleton.1
      (hΔ.2 _ fun f hf => Ideal.mem_span_singleton.2 ?_)))
    refine dvd_of_laurentIntToRat_dvd p.isPrimitive_primPart (hassoc.dvd.trans ?_)
    exact Ideal.mem_span_singleton.1 (hmap ▸ Ideal.mem_map_of_mem _ hf)

end Canon

end

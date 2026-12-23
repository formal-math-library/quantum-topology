import Canon.Other.Proofs.Lemmas.KnotPolynomial.ModuleOrderRational
import Canon.Other.Proofs.Lemmas.KnotPolynomial.NormPolynomial

/-!
# Orders symmetric up to units

A module over a Noetherian factorial ring has an order. An integral Laurent polynomial with value
`±1` at `1` that is symmetric up to a unit over `ℚ` is so over `ℤ`, and then a unit multiple of it
is symmetric with value `1` at `1`.

## Main results

* `Canon.exists_isModuleOrder_of_factorial`
* `Canon.associated_invert_of_rat`
* `Canon.exists_normalized_of_associated_invert`
-/

noncomputable section

open LaurentPolynomial
open scoped LaurentPolynomial Polynomial

namespace Canon

/-- A finitely generated ideal of a factorial ring is contained in a smallest principal one, so a
module over a Noetherian factorial ring has an order. -/
theorem exists_isModuleOrder_of_factorial (R M : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M] :
    ∃ d : R, IsModuleOrder R M d := by
  classical
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (fittingIdeal R M)
  have key : ∀ s : Finset R, ∃ d : R, (∀ a ∈ s, d ∣ a) ∧ ∀ e, (∀ a ∈ s, e ∣ a) → e ∣ d :=
      fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp, fun e _ => dvd_zero e⟩
    | insert a s _ ih =>
      obtain ⟨d, hd, hd'⟩ := ih
      refine ⟨gcd a d, fun b hb => ?_, fun e he => dvd_gcd (he a (Finset.mem_insert_self a s))
        (hd' e fun b hb => he b (Finset.mem_insert_of_mem hb))⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact gcd_dvd_left b d
      · exact (gcd_dvd_right a d).trans (hd b hb)
  obtain ⟨d, hd, hd'⟩ := key s
  refine ⟨d, ?_, fun e he => Ideal.span_singleton_le_span_singleton.2 (hd' e fun a ha => ?_)⟩
  · rw [← hs]
    exact Ideal.span_le.2 fun a ha => Ideal.mem_span_singleton.2 (hd a ha)
  · exact Ideal.mem_span_singleton.1 (he (hs ▸ Submodule.subset_span ha))

/-- A Laurent polynomial with value `±1` at `1` that agrees with its inversion up to a unit has
a symmetric unit multiple with value `1` at `1`. -/
theorem exists_normalized_of_associated_invert {Δ : ℤ[T;T⁻¹]}
    (h1 : IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ)) (h : Associated Δ (invert Δ)) :
    ∃ Δ' : ℤ[T;T⁻¹], Associated Δ Δ' ∧ invert Δ' = Δ' ∧
      eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ' = 1 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, n, hr, hrn⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
  rw [hrn] at hu
  set v := eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ with hv
  have hinv : ∀ (ε : ℤˣ) (f : ℤ[T;T⁻¹]), eval₂ (RingHom.id ℤ) ε (invert f) =
      eval₂ (RingHom.id ℤ) ε f := fun ε f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | C_mul_T m a => simp [Int.units_inv_eq_self]
  have hr1 : r = 1 := by
    have h' := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hu
    rw [hinv, ← hv] at h'
    simp only [map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply,
      ← hv] at h'
    exact mul_left_cancel₀ h1.ne_zero (h'.trans (mul_one v).symm)
  subst hr1
  have hn : Even n := by
    by_contra hodd
    have h' := congrArg (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) hu
    rw [hinv] at h'
    simp only [map_mul, eval₂_C, eval₂_T, RingHom.id_apply,
      (Int.not_even_iff_odd.1 hodd).neg_one_zpow, Units.val_neg, Units.val_one, mul_neg,
      mul_one] at h'
    have h0 := NormPolynomial.cast_eval_neg_one Δ
    rw [show eval₂ (RingHom.id ℤ) (-1 : ℤˣ) Δ = 0 by omega] at h0
    rcases Int.isUnit_iff.1 h1 with h1 | h1 <;>
      simp [NormPolynomial.valueAtOne, ← hv, h1] at h0
  obtain ⟨m, rfl⟩ := hn
  refine ⟨C v * T m * Δ, (associated_unit_mul_left Δ _ ((h1.map C).mul (isUnit_T m))).symm, ?_, ?_⟩
  · rw [map_mul, map_mul, invert_C, invert_T, ← hu, map_one, one_mul]
    rw [show C v * T (-m) * (Δ * T (m + m)) = C v * (T (-m) * T (m + m)) * Δ by ring, ← T_add,
      neg_add_cancel_left]
  · simp only [map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply,
      ← hv]
    exact Int.isUnit_mul_self h1

/-- Inversion commutes with reading in `ℚ`. -/
lemma laurentIntToRat_invert (f : ℤ[T;T⁻¹]) :
    laurentIntToRat (invert f) = invert (laurentIntToRat f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | C_mul_T n a => simp

/-- An integral Laurent polynomial with value `±1` at `1` is symmetric up to a unit when it is so
over `ℚ`. -/
lemma associated_invert_of_rat {Δ : ℤ[T;T⁻¹]} (h1 : IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ))
    (h : Associated (laurentIntToRat Δ) (invert (laurentIntToRat Δ))) :
    Associated Δ (invert Δ) := by
  obtain ⟨n, p, hp⟩ := exists_T_pow Δ
  have hassoc : Associated p.toLaurent Δ := hp ▸ associated_mul_unit_left Δ _ (isUnit_T _)
  have hprim : p.IsPrimitive := fun c hc => by
    have h' := map_dvd (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
      ((map_dvd Polynomial.toLaurent hc).trans hassoc.dvd)
    rw [Polynomial.toLaurent_C, eval₂_C] at h'
    exact isUnit_of_dvd_unit h' h1
  have hdvd : Δ ∣ invert Δ := hassoc.symm.dvd.trans <| dvd_of_laurentIntToRat_dvd hprim <| by
    rw [laurentIntToRat_invert]
    exact (hassoc.map laurentIntToRat).dvd.trans h.dvd
  have hdvd' : invert (invert Δ) = Δ := involutive_invert Δ
  refine associated_of_dvd_dvd hdvd ?_
  have h' := map_dvd (invert (R := ℤ)) hdvd
  rwa [hdvd'] at h'

/-- If `c₂ c₁` is `c₁` inverted, up to a unit, then `c₁` is its own inversion up to a unit. -/
lemma associated_invert_of_mul {c₁ c₂ : ℚ[T;T⁻¹]} (hc₁ : c₁ ≠ 0)
    (h : Associated (c₂ * c₁) (invert c₁)) : Associated c₁ (invert c₁) := by
  have hne : invert c₁ ≠ 0 := (map_ne_zero_iff _ (invert (R := ℚ)).injective).2 hc₁
  have h' : Associated (invert c₂ * invert c₁) c₁ := by
    have := h.map (invert (R := ℚ))
    rwa [map_mul, involutive_invert c₁] at this
  have hu : IsUnit (c₂ * invert c₂) := by
    refine associated_one_iff_isUnit.1 (Associated.of_mul_right ?_ (Associated.refl
      (c₁ * invert c₁)) (mul_ne_zero hc₁ hne))
    rw [one_mul, show c₂ * invert c₂ * (c₁ * invert c₁) = c₂ * c₁ * (invert c₂ * invert c₁) by
      ring, show c₁ * invert c₁ = invert c₁ * c₁ by ring]
    exact h.mul_mul h'
  exact (associated_unit_mul_left c₁ _ (isUnit_of_mul_isUnit_left hu)).symm.trans h

end Canon

end

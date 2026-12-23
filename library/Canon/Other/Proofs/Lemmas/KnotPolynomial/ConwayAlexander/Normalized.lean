import Canon.Other.Proofs.KnotPolynomial.Alexander
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderModule
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.ConstantTerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.ElementaryIdeal
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Knot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingIdeal
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentSpan

/-!
# The normalised Alexander polynomial exists and is unique

The Conway polynomial of a knot is symmetric after the change of variable and has constant term
one, so it gives a normalised Alexander polynomial; the units `± T ^ k` leave only one.

## Main results

* `Canon.Knot.existsUnique_isNormalizedAlexanderPolynomial`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Canon

/-- Any two Alexander polynomials of one knot differ by a unit, whichever generators are used. -/
theorem IsAlexanderPolynomial.associated (K : Knot) {Δ Δ' : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial K Δ) (h' : IsAlexanderPolynomial K Δ') : Associated Δ Δ' := by
  obtain ⟨D, hD⟩ := K.1.exists_represents
  obtain ⟨y, s, hs, hΔ⟩ := h
  obtain ⟨y', s', hs', hΔ'⟩ := h'
  obtain ⟨e₀⟩ := hD.nonempty_wirtingerGroup_mulEquiv y
  obtain ⟨-, -, d, -, -, -, hd⟩ := exists_fittingIdeal_knotGroup hD y e₀
  exact Ideal.span_singleton_eq_span_singleton.1
    ((hΔ.span_eq (isModuleOrder_of_fittingIdeal_eq (hd y s hs))).trans
      (hΔ'.span_eq (isModuleOrder_of_fittingIdeal_eq (hd y' s' hs'))).symm)

/-- A knot has at most one normalised Alexander polynomial. -/
theorem IsNormalizedAlexanderPolynomial.eq_of_knot (K : Knot) {Δ Δ' : ℤ[T;T⁻¹]}
    (h : IsNormalizedAlexanderPolynomial K Δ) (h' : IsNormalizedAlexanderPolynomial K Δ') :
    Δ = Δ' := by
  obtain ⟨u, hu⟩ := IsAlexanderPolynomial.associated K h.1 h'.1
  obtain ⟨r, n, hr, hrn⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
  rw [hrn] at hu
  obtain rfl : r = 1 := by
    have := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hu
    simpa [h.2.2, h'.2.2, eval₂_C, eval₂_T] using this
  have h0 : Δ ≠ 0 := fun e => by simpa [e] using h.2.2
  simp only [map_one, one_mul] at hu
  have e := congrArg invert hu
  rw [map_mul, invert_T, h.2.1, h'.2.1, ← hu] at e
  have hn : n = 0 := by
    have := (AddMonoidAlgebra.single_left_inj one_ne_zero).1 (mul_left_cancel₀ h0 e)
    omega
  rw [← hu, hn, T_zero, mul_one]

/-- Every unit multiple of an Alexander polynomial is one. -/
theorem IsAlexanderPolynomial.of_associated {K : Knot} {Δ Δ' : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial K Δ) (ha : Associated Δ Δ') : IsAlexanderPolynomial K Δ' := by
  obtain ⟨x, t, hgen, h⟩ := h
  refine ⟨x, t, hgen, ?_⟩
  unfold IsGroupAlexanderPolynomial IsModuleOrder at *
  rwa [← Ideal.span_singleton_eq_span_singleton.2 ha]

/-- The Conway polynomial of a knot is, at `t = T²`, a normalised Alexander polynomial: it is
symmetric and has constant term one. -/
theorem IsConwayInvariant.exists_isNormalizedAlexanderPolynomial
    {C : NonemptyLinkType → Polynomial ℤ} (hC : IsConwayInvariant C) (K : Knot)
    (hK : K.1.numComponents ≠ 0) :
    ∃ Δ, IsNormalizedAlexanderPolynomial K Δ ∧ sqVar Δ = conwayToAlexander (C (.of K.1 hK)) := by
  obtain ⟨D, hD⟩ := K.1.exists_represents
  obtain ⟨⟨p, hp⟩, hall⟩ := hC.alexander_of_mulEquiv K hK hD
    fun x => hD.nonempty_wirtingerGroup_mulEquiv x
  obtain ⟨e, k, he⟩ := hall p hp
  set d : ℤ[T;T⁻¹] := (e : ℤ) • (T k * p) with hd
  have hsq : sqVar d = conwayToAlexander (C (.of K.1 hK)) := by
    rw [he, hd, map_zsmul, map_mul, sqVar_T]
  refine ⟨d, ⟨IsAlexanderPolynomial.of_associated hp ?_, sqVar_injective ?_, ?_⟩, hsq⟩
  · rw [hd, zsmul_eq_mul, ← mul_assoc]
    exact (associated_unit_mul_left p _ ((e.isUnit.map (Int.castRingHom ℤ[T;T⁻¹])).mul
      (isUnit_T k))).symm
  · rw [← invert_sqVar, hsq, hC.invert_conwayToAlexander K hK]
  · have hev : ∀ q, eval₂ (RingHom.id ℤ) (1 : ℤˣ) (sqVar q) = eval₂ (RingHom.id ℤ) (1 : ℤˣ) q :=
      fun q => by
        induction q using LaurentPolynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | C_mul_T n a => rw [map_mul sqVar, sqVar_T]; simp
    have hev₀ : (eval₂ (RingHom.id ℤ) (1 : ℤˣ)).comp conwayToAlexander.toRingHom =
        Polynomial.evalRingHom 0 := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp [conwayToAlexander]
    have h1 := RingHom.congr_fun hev₀ (C (.of K.1 hK))
    rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
      hC.coeff_zero, if_pos (show K.1.numComponents = 1 from K.2)] at h1
    rw [← hev, hsq]
    exact h1

/-- Every knot has a normalised Alexander polynomial. -/
theorem Knot.exists_isNormalizedAlexanderPolynomial (K : Knot) :
    ∃ Δ, IsNormalizedAlexanderPolynomial K Δ := by
  obtain ⟨C, hC⟩ := exists_isConwayInvariant
  obtain ⟨Δ, hΔ, -⟩ := hC.exists_isNormalizedAlexanderPolynomial K
    (by rw [show K.1.numComponents = 1 from K.2]; exact one_ne_zero)
  exact ⟨Δ, hΔ⟩

/-- The normalised Alexander polynomial of a knot is, at `t = T²`, its Conway polynomial. -/
theorem IsNormalizedAlexanderPolynomial.sqVar_eq {C : NonemptyLinkType → Polynomial ℤ}
    {K : Knot} {Δ : ℤ[T;T⁻¹]} (h : IsNormalizedAlexanderPolynomial K Δ) (hC : IsConwayInvariant C)
    (hK : K.1.numComponents ≠ 0) : sqVar Δ = conwayToAlexander (C (.of K.1 hK)) := by
  obtain ⟨Δ', h', e⟩ := hC.exists_isNormalizedAlexanderPolynomial K hK
  rwa [h.eq_of_knot K h']

/-- Every knot has exactly one normalised Alexander polynomial. -/
theorem Knot.existsUnique_isNormalizedAlexanderPolynomial (K : Knot) :
    ∃! Δ, IsNormalizedAlexanderPolynomial K Δ := by
  obtain ⟨Δ, hΔ⟩ := K.exists_isNormalizedAlexanderPolynomial
  exact ⟨Δ, hΔ, fun Δ' hΔ' => IsNormalizedAlexanderPolynomial.eq_of_knot K hΔ' hΔ⟩

end Canon

end

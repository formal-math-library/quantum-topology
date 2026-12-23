import Canon.Other.Proofs.KnotPolynomial.ConwayPotential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedPotential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedUnique

/-!
# The Alexander–Conway function from any Alexander polynomial

The Alexander–Conway function is an Alexander polynomial at the squares of the variables times a
sign and a monomial in the variables, over `t ^ 2 - 1` for a knot.

## Main results

* `Canon.Link.IsUnsignedAlexanderConwayFunction.exists_mul_eq_squaresHom`
-/

noncomputable section

open AddMonoidAlgebra Complex

namespace Canon

variable {L : Link} {f : (Fin L.numComponents → ℂ) → ℂ}

/-- Off the pole of a knot, the Alexander–Conway function, times `t ^ 2 - 1` for a knot, is any
Alexander polynomial at the squares of the variables up to a sign and a monomial. -/
theorem Link.IsUnsignedAlexanderConwayFunction.exists_mul_eq_squaresHom
    (hf : L.IsUnsignedAlexanderConwayFunction f) {y : ↥L.complement}
    {φ : knotGroup L.sphereImage (L.complementMap y) →*
      Multiplicative (Fin L.numComponents → ℤ)} (hφ : L.IsLinkingHom y φ)
    {Δ : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)}
    (hΔ : IsMultivariableAlexanderPolynomial φ Δ) :
    ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) →
      f u * (if L.numComponents = 1 then ∏ i, (exp (2 * u i) - 1) else 1) =
        ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * squaresHom u (castExponents Δ) := by
  obtain ⟨-, p, ⟨x, ψ, hψ, ⟨Δ', k, hΔ', rfl⟩, -⟩, -, rfl⟩ := hf
  obtain ⟨w, hw⟩ := hΔ.associated ((hψ.isMultivariableAlexanderPolynomial_iff L hφ Δ').1 hΔ')
  obtain ⟨z, c, hc, hwc⟩ := exists_eq_single_of_isUnit w.isUnit
  subst hw
  refine ⟨hc.unit, fun i => k i + 2 * z i + (if L.numComponents = 1 then 1 else 0),
    fun u hu => ?_⟩
  have hsingle : squaresHom u (castExponents (single z c)) =
      (c : ℂ) * exp (2 * ∑ j, (z j : ℂ) * u j) := by
    rw [show c = c * 1 from (mul_one c).symm, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single,
      map_zsmul, map_zsmul, castExponents_single, squaresHom_single]
    simp
  have hval : squaresHom u (single (fun i => (k i : ℚ) / 2) 1 *
      rationalExponents (Δ * (w : AddMonoidAlgebra ℤ _))) =
      (c : ℂ) * exp (∑ j, ((k j + 2 * z j : ℤ) : ℂ) * u j) * squaresHom u (castExponents Δ) := by
    rw [show ∀ r, rationalExponents r = castExponents r from fun r => rfl, map_mul, map_mul,
      map_mul, squaresHom_single, hwc, hsingle,
      show ∑ j, ((k j + 2 * z j : ℤ) : ℂ) * u j = 2 * ∑ j, (((k j : ℚ) / 2 : ℚ) : ℂ) * u j +
          2 * ∑ j, (z j : ℂ) * u j by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring,
      exp_add]
    ring
  rw [alexanderConwayValue, ← squaresHom_apply, hval]
  simp only [IsUnit.unit_spec]
  by_cases h1 : L.numComponents = 1
  · simp only [h1, if_true]
    have : Subsingleton (Fin L.numComponents) := by rw [h1]; infer_instance
    let i₀ : Fin L.numComponents := ⟨0, h1 ▸ one_pos⟩
    rw [Fintype.prod_subsingleton _ i₀, Fintype.prod_subsingleton _ i₀,
      Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ i₀,
      show exp (2 * u i₀) - 1 = exp (u i₀) * (exp (u i₀) - exp (-u i₀)) by
        rw [mul_sub, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, two_mul],
      show (((k i₀ + 2 * z i₀ + 1 : ℤ)) : ℂ) * u i₀ = ((k i₀ + 2 * z i₀ : ℤ) : ℂ) * u i₀ + u i₀ by
        push_cast; ring,
      exp_add]
    have hne : exp (u i₀) - exp (-u i₀) ≠ 0 := fun h => hu i₀ <| by
      rw [two_mul, exp_add]; nth_rewrite 2 [sub_eq_zero.1 h]; rw [← exp_add, add_neg_cancel,
        exp_zero]
    field_simp
  · simp only [if_neg h1, div_one, mul_one, add_zero]

end Canon

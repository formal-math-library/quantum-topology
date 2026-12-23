import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.WittCharge
import Canon.Lemmas.TensorCat.FPGauss.Phase

/-!
# The phase of a minimal extension of super vector spaces

The phase of the Frobenius–Perron Gauss sum of a minimal extension of `sVec` with braiding
invariant `ξ` is `ξ⁻¹`: the extension is equivalent to a unitary one, for which the central
charge is `ξ`.  So the phase separates the extensions.
-/

universe u

namespace TensorCat

open CategoryTheory Sixteen

/-- The phase of a minimal extension of `sVec` with braiding invariant `ξ` is `ξ⁻¹`. -/
theorem IsMinimalExtension.gaussPhase_eq_inv {M : Type u} [Category.{0} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] [IsFusion ℂ M] {ι : SVec.1 ⥤ M}
    [ι.Braided] (hι : IsMinimalExtension ι) {ξ : ℂ} (h : IsInvariant ι ξ) :
    gaussPhase M = ξ⁻¹ := by
  have hξ := hι.pow_sixteen_of_isInvariant h
  let E := std ⟨ξ, hξ⟩
  rw [← (hι.isEquivalentExtension_std ⟨ξ, hξ⟩ h).isBraidedEquivalent.gaussPhase_eq]
  let _ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  obtain ⟨θ, hθ⟩ := E.exists_isPositiveTwist
  obtain ⟨s, hs, es⟩ := (hθ.isModular E.isMinimalExtension.hasTrivialMugerCenter
    ).exists_centralCharge_mul_fpGaussSum_eq hθ
  rw [← E.charge_eq hθ, E.charge_eq_invariant, invariant_std ⟨ξ, hξ⟩] at es
  have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0] at hξ; norm_num at hξ
  have hn : ‖ξ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (by norm_num : (16 : ℕ) ≠ 0)).1
    (by rw [← norm_pow, hξ, norm_one])
  have hg : fpGaussSum E.carrier = ξ⁻¹ * (s : ℂ) := (eq_inv_mul_iff_mul_eq₀ hξ0).2 es
  rw [gaussPhase_eq E.carrier, hg, norm_mul, norm_inv, hn, inv_one, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hs.ne'), mul_one]

end TensorCat

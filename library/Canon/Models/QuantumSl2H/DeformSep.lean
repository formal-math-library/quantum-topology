import Canon.Models.QuantumSl2H.Deform

noncomputable section

open PowerSeries

namespace UhSl2

namespace Deform

/-- `H³ ≠ H` in `U(sl₂)`: in the adjoint representation `ad(h)³ e = 8e` and `ad(h) e = 2e`. -/
theorem hU_pow_three_ne : hU ^ 3 ≠ hU := by
  intro h
  have h1 : UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ L) hU = LieAlgebra.ad ℚ L hL :=
    UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
  have h2 := congrArg (fun u => UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ L) u eL) h
  simp only [map_pow, h1] at h2
  simp [pow_succ, LieAlgebra.ad_apply, lie_h_e, smul_smul] at h2
  have := congrArg (fun x : L => x.1 0 1) h2
  norm_num [eL] at this

theorem cartanQuotient_ne_H : cartanQuotient ≠ H := by
  intro h
  have hd : divX vDiff * (divX vDiff)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_divX_vDiff]; norm_num)
  have h2 : divX vDiff • H = divX (K - Kinv) := by
    rw [← h, cartanQuotient, smul_smul, hd, one_smul]
  have h3 := congrArg (coeff 2) h2
  rw [Algebra.smul_def, H, gen, coeff_mul_C] at h3
  change coeff 2 (PowerSeries.map (algebraMap ℚ U) (divX vDiff)) * hU = _ at h3
  simp [coeff_map, divX, vDiff, expQ, expH, Algebra.algebraMap_eq_smul_one] at h3
  rw [← sub_smul] at h3
  norm_num at h3
  exact hU_pow_three_ne (smul_right_injective U (by norm_num [Nat.factorial]) h3).symm

end Deform

/-- Separation at the witness: the undeformed lowering element `f` fails
`[E, F] = (K - K⁻¹)/(v - v⁻¹)`. -/
theorem E_mul_Fc_ne_cartanQuotient : E * Fc - Fc * E ≠ cartanQuotient := by
  rw [E_mul_Fc]
  exact fun h => Deform.cartanQuotient_ne_H h.symm

/-- The deforming map is not the identity: `F ≠ f`. -/
theorem Fq_ne_Fc : Fq ≠ Fc := fun h => E_mul_Fc_ne_cartanQuotient (h ▸ E_mul_Fq)

end UhSl2

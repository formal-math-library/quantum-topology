import Canon.Models.QuantumSl2H.HopfAntipodeLaw

noncomputable section

open PowerSeries

namespace UhSl2

/-- `e ≠ 0` in `U(sl₂)`: in the adjoint representation `ad(e) f = h ≠ 0`. -/
theorem eU_ne_zero : eU ≠ 0 := by
  intro h
  have h1 : UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ L) eU = LieAlgebra.ad ℚ L eL :=
    UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
  have h2 := congrArg (fun u => UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ L) u fL) h
  simp only [h1, LieAlgebra.ad_apply, lie_e_f, map_zero, LinearMap.zero_apply] at h2
  have := congrArg (fun x : L => x.1 0 0) h2
  norm_num [hL] at this

/-- `S²(E) = v⁻² E`. -/
theorem antipode_antipode_E :
    antipode (antipode E) = E * algebraMap ℚ⟦X⟧ UU (expQ (-1 / 4)) := by
  rw [antipode_antipode, HopfAux.Kinv_mul_E, mul_assoc E Kinv, ← Algebra.commutes,
    mul_assoc E, mul_assoc, HopfAux.Kinv_mul_K, mul_one]

/-- Separation at the witness: `S² ≠ id`, unlike the classical (involutive) antipode. -/
theorem antipode_antipode_ne : antipode (antipode E) ≠ E := by
  rw [antipode_antipode_E]
  intro h
  have h1 := congrArg (coeff 1) h
  change coeff 1 (C eU * PowerSeries.map (algebraMap ℚ U) (expQ (-1 / 4))) = coeff 1 (C eU) at h1
  rw [coeff_C_mul, coeff_map, coeff_C, if_neg one_ne_zero] at h1
  simp only [expQ, coeff_mk] at h1
  norm_num [Algebra.algebraMap_eq_smul_one] at h1
  exact eU_ne_zero h1

end UhSl2

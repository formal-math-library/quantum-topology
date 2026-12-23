import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeModule
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# The vector module of quantum affine `sl(3)` as a type 1 module

* `QuantumAffineExampleModules.vectorThree q a hv`: the type 1 module.
* `vectorThree_isHighestLWeightVector`, `vectorThree_isRoot`: its highest ℓ-weight has the
  polynomial `1 - a q⁻¹ u` at the first node and `1` at the second, and any polynomials of it have
  the root `q a⁻¹` at the first node.
-/

namespace QuantumGroup

namespace QuantumAffineExampleModules

open QuantumGroup.QuantumAffine Polynomial

variable {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- The vector module as a type 1 module. -/
noncomputable def vectorThree : TypeOneModule (CartanDatum.typeA 2) q :=
  @TypeOneModule.mk _ _ q (RepModule (slThreeEnd a hv)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 3 → ℂ))) (by
      refine ⟨slThree_cHalf_smul a hv, eq_top_iff.2 fun u _ => ?_⟩
      obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
      rw [← Finset.univ_sum_single w, map_sum]
      exact sum_mem fun p _ => Submodule.mem_iSup_of_mem (fun i => slThreeWeight i p)
        fun i => slThree_k_single a hv i p (w p))

/-- The first basis vector has the polynomials `1 - a q⁻¹ u` and `1`. -/
theorem vectorThree_isHighestLWeightVector :
    IsHighestLWeightVector (CartanDatum.typeA 2) q (vectorThree a hv)
      (fun i => if i = 0 then 1 - Polynomial.C ((a : ℂ) * (q : ℂ)⁻¹) * X else 1)
      (RepModule.of (slThreeEnd a hv) (Pi.single 0 1)) := by
  refine ⟨(RepModule.of (slThreeEnd a hv)).map_eq_zero_iff.not.2 (by simp),
    slThree_cHalf_smul a hv _, fun i r => slThree_x_first a hv i r, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := linear_series q a
  rw [qPow_typeA_two]
  refine ⟨by fin_cases i <;> simp, fun s => PowerSeries.mk fun n =>
    if i = 0 then
      (if n = 0 then ((q ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ)) * ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n)
      else if n = 0 then 1 else 0,
    fun s n => (slThree_phi_first_series a hv s i n).trans (by rw [PowerSeries.coeff_mk]; rfl), ?_⟩
  fin_cases i
  · exact ⟨h1, h2⟩
  · have he : (PowerSeries.mk fun n : ℕ => if n = 0 then (1 : ℂ) else 0) = 1 :=
      PowerSeries.ext fun n => by simp [PowerSeries.coeff_one]
    simp [he]

/-- For `q` not a root of unity any polynomials of the vector module have the root `q a⁻¹` at the
first node. -/
theorem vectorThree_isRoot (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {π : Fin 2 → ℂ[X]}
    {u : vectorThree a hv}
    (h : IsHighestLWeightVector (CartanDatum.typeA 2) q (vectorThree a hv) π u) :
    (π 0).IsRoot ((q : ℂ) * (a : ℂ)⁻¹) := by
  obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
  obtain ⟨hne, -, hx, hpsi⟩ := h
  have he := slThree_eq_smul_first a hv fun i => hx i 0
  have hw0 : w 0 ≠ 0 := fun h0 => hne (he.trans (by rw [h0, zero_smul]; rfl))
  obtain ⟨hc0, Ψ, hΨ, hmul, -⟩ := hpsi 0
  have hΨn : ∀ n, PowerSeries.coeff n (Ψ 1) =
      if n = 0 then (q : ℂ) else ((q : ℂ) - (q⁻¹ : ℂˣ)) * (a : ℂ) ^ n := fun n => by
    have h1 : phi (CartanDatum.typeA 2) q 1 0 (((1 : ℤˣ) : ℤ) * n) •
        RepModule.of (slThreeEnd a hv) w =
          PowerSeries.coeff n (Ψ 1) • RepModule.of (slThreeEnd a hv) w := hΨ 1 n
    rw [he, smul_comm, slThree_phi_first_series, smul_smul, smul_smul, if_pos rfl] at h1
    have := smul_left_injective ℂ ((RepModule.of (slThreeEnd a hv)).map_eq_zero_iff.not.2
      (by simp)) h1
    simp only [Units.val_one, zpow_one, Int.cast_one, one_mul] at this
    rw [mul_comm] at this
    exact (mul_right_cancel₀ hw0 this).symm
  rw [qPow_typeA_two] at hmul
  set P := π 0
  have hdeg : P.natDegree = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] at h0
    rw [← Polynomial.coeff_zero_eq_eval_zero, hc0] at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hΨn] at h0
    simp at h0
    have : ((q ^ (1 : ℤ) : ℂˣ) : ℂ) = ((q ^ (P.natDegree : ℤ) : ℂˣ) : ℂ) := by simpa using h0
    exact_mod_cast (zpow_injective hq this).symm
  obtain ⟨c, hP⟩ : ∃ c, P = Polynomial.C c * X + Polynomial.C 1 :=
    ⟨P.coeff 1, by rw [← hc0]; exact Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le⟩
  have h1 := congrArg (PowerSeries.coeff 1) hmul
  rw [hdeg, hP] at h1
  simp [mul_add, ← mul_assoc, PowerSeries.coeff_succ_mul_X] at h1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hΨn, hΨn] at h1
  simp at h1
  have hc : c = -((a : ℂ) * (q : ℂ)⁻¹) := by
    apply mul_left_cancel₀ (a := (q : ℂ) * ((q : ℂ) - (q : ℂ)⁻¹))
      (mul_ne_zero q.ne_zero (by simpa using hv))
    field_simp at h1 ⊢
    linear_combination h1
  rw [hP, hc, Polynomial.IsRoot]
  simp
  field_simp
  ring

end QuantumAffineExampleModules

end QuantumGroup

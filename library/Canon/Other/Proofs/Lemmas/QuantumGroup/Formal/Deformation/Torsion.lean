import Canon.Other.Proofs.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Completeness

/-!
# Absence of torsion

A topological basis over `k[[ℏ]]` forbids `ℏ`-torsion in `U_ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.eq_zero_of_parameter_mul_eq_zero`
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- The parameter acts as `X` on the algebra over series. -/
theorem parameter_mul (x : FormalQuantumGroup a d) :
    parameter a d * x = (X : PowerSeries k) • x := by
  rw [Algebra.smul_def]
  change mk a d X * x = mk a d (scalarSeries X) * x
  rw [scalarSeries, PowerSeries.map_X]

/-- With a topological basis `ℏ x = 0` forces `x = 0`. -/
theorem eq_zero_of_parameter_mul_eq_zero {ι : Type*} {b : ι → FormalQuantumGroup a d}
    (hb : IsTopologicalBasis (k := k) b) {x : FormalQuantumGroup a d}
    (hx : parameter a d * x = 0) : x = 0 := by
  rw [parameter_mul] at hx
  obtain ⟨c, hc, -⟩ := hb.existsUnique x
  obtain ⟨c₀, -, huniq⟩ := hb.existsUnique 0
  have hXc : (fun σ ↦ X * c σ) = fun _ ↦ 0 := by
    refine (huniq _ fun N ↦ ?_).trans (huniq _ fun N ↦ ⟨∅, fun σ _ ↦ dvd_zero _, 0, by simp⟩).symm
    obtain ⟨s, hs, y, hy⟩ := hc N
    refine ⟨s, fun σ hσ ↦ dvd_mul_of_dvd_right (hs σ hσ) _, (X : PowerSeries k) • y, ?_⟩
    rw [← hx, smul_comm (X ^ N : PowerSeries k) X y, ← hy, smul_sub, Finset.smul_sum]
    simp only [mul_smul]
  have hc0 : ∀ σ, c σ = 0 := fun σ ↦ PowerSeries.ext fun n ↦ by
    simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) (congrFun hXc σ)
  refine eq_zero_of_forall_parameter_pow x fun N ↦ ?_
  obtain ⟨s, -, y, hy⟩ := hc N
  refine ⟨y, ?_⟩
  simp only [hc0, zero_smul, Finset.sum_const_zero, sub_zero] at hy
  rw [hy]
  clear hy
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ', mul_smul, ih, ← parameter_mul, pow_succ', mul_assoc]

end Canon.FormalQuantumGroup

end

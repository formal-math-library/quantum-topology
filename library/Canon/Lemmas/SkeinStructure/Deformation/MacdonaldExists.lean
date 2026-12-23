/-
The Macdonald representation for independent variables.
-/
import Canon.Lemmas.SkeinStructure.Deformation.FiniteRank
import Canon.Lemmas.SkeinStructure.Deformation.Projection
import Canon.Lemmas.SkeinStructure.Deformation.RepresentationExists
import Canon.Lemmas.SkeinStructure.Macdonald.Functions
import Canon.Lemmas.SkeinStructure.Macdonald.Independence

/-!
# The Macdonald representation exists

For `r`, `v` the images of two variables in a field of characteristic zero, the representations
in `n + 1` variables, the values of the Macdonald functions there and the limit at `t^N = 1` give
the representation of `E^≥` on symmetric functions.

## Main results

* `SkeinStructure.Deformation.alpha_ne_zero`: no `α_i` vanishes.
* `SkeinStructure.Deformation.exists_isMacdonaldRepresentation`: the existence.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall EllipticHall.HallAlgebra SymmetricFunction Macdonald

variable {K : Type*} [Field K] [CharZero K] {r v : Kˣ}
  (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K)
  (hr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
  (hv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)

include f hr hv

omit [CharZero K] in
/-- The powers of `q = r²` and of `t = v²` are not `1`. -/
theorem zpow_sq_ne_one {k : ℤ} (hk : k ≠ 0) : (r ^ 2) ^ k ≠ 1 ∧ (v ^ 2) ^ k ≠ 1 := by
  constructor <;> intro h
  · exact hk
      ((independentParameters_of_ringHom f hr hv).eq_zero (a := k) (b := 0) (by simpa using h)).1
  · have := ((independentParameters_of_ringHom f hr hv).eq_zero (a := 0) (b := 2 * k)
      (by rw [zpow_zero, one_mul, zpow_mul]; exact h)).2
    omega

/-- No `α_i` vanishes. -/
theorem alpha_ne_zero {i : ℕ} (hi : 0 < i) : alpha ((r : K) ^ 2) ((v : K) ^ 2) i ≠ 0 := by
  have h : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → (((r ^ 2) ^ a * v ^ b : Kˣ) : K) ≠ 1 := fun a b hab h => by
    have := (independentParameters_of_ringHom f hr hv).eq_zero (Units.ext h)
    omega
  simp only [alpha, ne_eq, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, Nat.cast_eq_zero, hi.ne',
    or_false, not_or]
  refine ⟨⟨fun e => h i 0 (by omega) ?_, fun e => h 0 (-2 * i) (by omega) ?_⟩,
    fun e => h (-i) (2 * i) (by omega) ?_⟩ <;>
  · rw [e]
    simp [zpow_mul, mul_pow, zpow_ofNat]

/-- **The Macdonald representation exists.** -/
theorem exists_isMacdonaldRepresentation :
    ∃ ρ, IsMacdonaldRepresentation ((r : K) ^ 2) ((v : K) ^ 2) ρ := by
  have hgen := independentParameters_of_ringHom f hr hv
  obtain ⟨P, hP, hspan, hli, hn⟩ := exists_macdonaldFamily hgen
  choose Φ hΦ using fun n => exists_finiteRankRep (n := n) f hr hv
  have hrv := FurtherTheory.algebraicIndependent_zpow
    (FurtherTheory.algebraicIndependent_variables f) two_ne_zero two_ne_zero
  rw [hr, hv, zpow_ofNat, zpow_ofNat] at hrv
  refine exists_isMacdonaldRepresentation_of_rankFamily r v hrv
    (fun i hi => alpha_ne_zero f hr hv hi) (Module.Basis.mk hli hspan.ge)
    (fun μ Q hQ => by rw [Module.Basis.mk_apply]; exact (hP μ Q).1 hQ)
    (fun n => projection K n) (fun n => ?_)
    (fun n n' hn' F hF => projection_eq_zero_of_le hn' hF)
    (fun F hF => eq_zero_of_forall_projection_eq_zero hF) (fun n μ hμ => ?_)
    (fun n μ hμ k _ => ?_) (fun n => symmetricLaurent K n)
    (fun n F i => simpleSwap_projection i F) Φ fun n x F => ?_
  · exact projection_powerSum one_pos
  · rw [Module.Basis.mk_apply]
    exact projection_eq_zero_of_isMacdonaldFunction ((hP μ _).2 rfl) hμ
  · rw [Module.Basis.mk_apply]
    exact (hn μ n hμ).2 _ fun i => simpleSwap_powerSumVars k i
  · rw [hΦ n x]
    simp [rayScalar, rayCharacter, coe_rayOperator]

end SkeinStructure.Deformation

end

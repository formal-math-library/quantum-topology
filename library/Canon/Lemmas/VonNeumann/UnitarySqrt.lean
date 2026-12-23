import Canon.Lemmas.VonNeumann.Comparison
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Signs and square roots in a von Neumann algebra

A self-adjoint operator is the product of its absolute value and a symmetry, and a unitary operator
is the square of a unitary operator. The symmetry and the square root commute with everything that
commutes with the given operator, so they lie in the von Neumann algebra that it generates.

## Main results

* `VonNeumannAlgebra.exists_sign`: the sign of a self-adjoint operator.
* `VonNeumannAlgebra.exists_unitary_sqrt`: the square root of a unitary operator.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The sign of a self-adjoint operator.** -/
theorem exists_sign {s : H →L[ℂ] H} (hs : IsSelfAdjoint s) :
    ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧ S * S = 1 ∧ S * CFC.abs s = s ∧
      ∀ T, Commute T s → Commute T S := by
  let R : Submodule ℂ H := LinearMap.range ((s⁻ : H →L[ℂ] H) : H →ₗ[ℂ] H)
  obtain ⟨q, hq⟩ : ∃ q, q = R.topologicalClosure.starProjection := ⟨_, rfl⟩
  have hqq : IsStarProjection q := hq ▸ isStarProjection_closureProj R
  have hq1 : q * s⁻ = s⁻ := by
    rw [hq]
    exact closureProj_mul_eq_self R fun ξ => ⟨ξ, rfl⟩
  have hq2 : q * s⁺ = 0 := by
    have e : s⁺ * q = 0 := by
      rw [hq]
      refine mul_closureProj_eq_zero R ?_
      rintro _ ⟨ξ, rfl⟩
      exact DFunLike.congr_fun (CFC.posPart_mul_negPart s) ξ
    have := congrArg star e
    rwa [star_mul, star_zero, hqq.isSelfAdjoint.star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg s)).star_eq] at this
  have hqT : ∀ T, Commute T s → q * T * q = T * q := fun T hT => by
    have hT' : Commute s⁻ T := by
      rw [CFC.negPart_def]
      exact hT.symm.cfcₙ_real _
    have e : (1 - q) * T * q = 0 := by
      conv_lhs => rw [hq]
      refine mul_closureProj_eq_zero R ?_
      rintro _ ⟨ξ, rfl⟩
      have e1 := DFunLike.congr_fun hT'.eq ξ
      have e2 := DFunLike.congr_fun hq1 (T ξ)
      rw [hq] at e2
      change (1 - R.topologicalClosure.starProjection) (T (s⁻ ξ)) = 0
      change s⁻ (T ξ) = T (s⁻ ξ) at e1
      rw [← e1, sub_apply, one_apply_eq_self, sub_eq_zero]
      exact e2.symm
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at e
    exact e.symm
  refine ⟨1 - 2 * q, ?_, ?_, ?_, fun T hT => ?_⟩
  · rw [IsSelfAdjoint, star_sub, star_mul, hqq.isSelfAdjoint.star_eq, star_one]
    simp [mul_two, two_mul]
  · have := hqq.isIdempotentElem.eq
    noncomm_ring
    simp [this]
  · have e := CFC.abs_sub_self s hs
    have e' : CFC.abs s = s⁺ + s⁻ := by
      rw [eq_add_of_sub_eq' e]
      nth_rw 1 [← CFC.posPart_sub_negPart s hs]
      rw [two_smul]
      abel
    rw [e', sub_mul, one_mul, mul_assoc, mul_add, hq1, hq2]
    nth_rw 4 [← CFC.posPart_sub_negPart s hs]
    rw [two_mul]
    abel
  · have e := congrArg star (hqT (star T) (by
      have := congrArg star hT.eq
      rw [star_mul, star_mul, hs.star_eq] at this
      exact this.symm))
    rw [star_mul, star_mul, star_mul, star_star, hqq.isSelfAdjoint.star_eq, ← mul_assoc,
      hqT T hT] at e
    have hTq : Commute T q := e
    exact (Commute.one_right T).sub_right ((Commute.ofNat_right T 2).mul_right hTq)

/-- **The square root of a unitary.** It commutes with everything that commutes with the unitary,
and so it lies in the von Neumann algebra that the unitary generates. -/
theorem exists_unitary_sqrt {v : H →L[ℂ] H} (hv : star v * v = 1) (hv' : v * star v = 1) :
    ∃ b : H →L[ℂ] H, star b * b = 1 ∧ b * star b = 1 ∧ b * b = v ∧
      ∀ T, Commute T v → Commute T b := by
  have hstar : ∀ T, Commute T v → Commute T (star v) := fun T hT => by
    calc T * star v = star v * (v * T) * star v := by rw [← mul_assoc, hv, one_mul]
      _ = star v * T := by rw [← hT.eq, mul_assoc, mul_assoc, hv', mul_one]
  obtain ⟨s, hs⟩ : ∃ s, s = (2⁻¹ * -Complex.I : ℂ) • (v - star v) := ⟨_, rfl⟩
  have hss : IsSelfAdjoint s := by
    rw [IsSelfAdjoint, hs, star_smul, star_sub, star_star, ← neg_sub v, smul_neg, ← neg_smul]
    congr 1
    simp
  have hsT : ∀ T, Commute T v → Commute T s := fun T hT => by
    rw [hs]
    exact (hT.sub_right (hstar T hT)).smul_right _
  obtain ⟨S, hS, hSS, hSs, hSc⟩ := exists_sign hss
  -- the cosine and the sine of half the angle
  obtain ⟨c, hc⟩ : ∃ c, c = CFC.abs ((2⁻¹ : ℂ) • (1 + v)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = CFC.abs ((2⁻¹ : ℂ) • (1 - v)) := ⟨_, rfl⟩
  have hcc : c * c = (4⁻¹ : ℂ) • (2 + v + star v) := by
    rw [hc, CFC.abs_mul_abs, star_smul, smul_mul_smul_comm, star_add, star_one, add_mul, mul_add,
      mul_add, hv, show star (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ by norm_num]
    congr 1
    rw [← one_add_one_eq_two]
    noncomm_ring
  have hdd : d * d = (4⁻¹ : ℂ) • (2 - v - star v) := by
    rw [hd, CFC.abs_mul_abs, star_smul, smul_mul_smul_comm, star_sub, star_one, sub_mul, mul_sub,
      mul_sub, hv, show star (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ by norm_num]
    congr 1
    rw [← one_add_one_eq_two]
    noncomm_ring
  have hcT : ∀ T, Commute T v → Commute T c := fun T hT => by
    have e : Commute T ((2⁻¹ : ℂ) • (1 + v)) := ((Commute.one_right T).add_right hT).smul_right _
    have e' : Commute T (star ((2⁻¹ : ℂ) • (1 + v))) := by
      rw [star_smul, star_add, star_one]
      exact ((Commute.one_right T).add_right (hstar T hT)).smul_right _
    rw [hc, CFC.abs, CFC.sqrt]
    exact ((e'.mul_right e).symm.cfcₙ_nnreal _).symm
  have hdT : ∀ T, Commute T v → Commute T d := fun T hT => by
    have e : Commute T ((2⁻¹ : ℂ) • (1 - v)) := ((Commute.one_right T).sub_right hT).smul_right _
    have e' : Commute T (star ((2⁻¹ : ℂ) • (1 - v))) := by
      rw [star_smul, star_sub, star_one]
      exact ((Commute.one_right T).sub_right (hstar T hT)).smul_right _
    rw [hd, CFC.abs, CFC.sqrt]
    exact ((e'.mul_right e).symm.cfcₙ_nnreal _).symm
  have hvv : Commute v v := Commute.refl v
  have hcd : c * d = d * c := hdT c (hcT v hvv).symm
  have hcdcd : c * d * (c * d) = (16⁻¹ : ℂ) • (2 - v * v - star v * star v) := by
    rw [mul_assoc, ← mul_assoc d, ← hcd, mul_assoc, hdd, ← mul_assoc, hcc, smul_mul_smul_comm,
      show (4⁻¹ * 4⁻¹ : ℂ) = 16⁻¹ by norm_num]
    congr 1
    have e : (2 + v + star v) * (2 - v - star v) =
        2 * 2 - v * v - star v * star v - v * star v - star v * v := by noncomm_ring
    rw [e, hv, hv', ← one_add_one_eq_two]
    noncomm_ring
  have habs : CFC.abs s = c * d + c * d := by
    have h0 : 0 ≤ c * d := by
      refine Commute.mul_nonneg ?_ ?_ hcd
      · rw [hc]
        exact CFC.abs_nonneg _
      · rw [hd]
        exact CFC.abs_nonneg _
    refine CFC.sqrt_unique ?_ (add_nonneg h0 h0)
    rw [← two_smul ℂ (c * d), smul_mul_smul_comm, hcdcd, hss.star_eq, hs, smul_mul_smul_comm,
      smul_smul, show (v - star v) * (v - star v) = -(2 - v * v - star v * star v) by
        rw [sub_mul, mul_sub, mul_sub, hv, hv', ← one_add_one_eq_two]
        noncomm_ring, smul_neg, ← neg_smul]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hSc' : S * c = c * S := ((hSc c (hsT c (hcT v hvv).symm)).symm).eq
  have hSd : S * d = d * S := ((hSc d (hsT d (hdT v hvv).symm)).symm).eq
  have hcs : star c = c := by
    rw [hc]
    exact (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg _)).star_eq
  have hds : star d = d := by
    rw [hd]
    exact (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg _)).star_eq
  have hb : star (c + Complex.I • (S * d)) = c - Complex.I • (S * d) := by
    rw [star_add, star_smul, star_mul, hcs, hds, hS.star_eq, ← hSd, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hSS' : S * d * (S * d) = d * d := by
    rw [mul_assoc, ← mul_assoc d, ← hSd, ← mul_assoc, ← mul_assoc, hSS, one_mul]
  have hcS : c * (S * d) = S * (c * d) := by rw [← mul_assoc, ← hSc', mul_assoc]
  have hSc'' : S * d * c = S * (c * d) := by rw [mul_assoc, hcd]
  have hII : ∀ x : H →L[ℂ] H, Complex.I • Complex.I • x = -x := fun x => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hone : c * c + d * d = 1 := by
    rw [hcc, hdd, ← smul_add, show 2 + v + star v + (2 - v - star v) = (4 : ℂ) • 1 by
      rw [ofNat_smul_eq_nsmul, ← one_add_one_eq_two]
      noncomm_ring, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  refine ⟨c + Complex.I • (S * d), ?_, ?_, ?_, fun T hT => ?_⟩
  · rw [hb, sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, hSS', hII, hcS, hSc'', ← hone]
    abel
  · rw [hb, add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, hSS', hII, hcS, hSc'', ← hone]
    abel
  · rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, hSS', hII, hcS, hSc'']
    have e1 : c * c - d * d = (2⁻¹ : ℂ) • (v + star v) := by
      rw [hcc, hdd, ← smul_sub, show 2 + v + star v - (2 - v - star v) = (2 : ℂ) • (v + star v) by
        rw [two_smul]
        abel, smul_smul]
      congr 1
      norm_num
    have e2 : Complex.I • (S * (c * d)) + Complex.I • (S * (c * d)) =
        (2⁻¹ : ℂ) • (v - star v) := by
      rw [← smul_add, ← mul_add, ← habs, hSs, hs, smul_smul]
      congr 1
      linear_combination -2⁻¹ * Complex.I_mul_I
    calc c * c + Complex.I • (S * (c * d)) + (Complex.I • (S * (c * d)) + -(d * d)) =
          c * c - d * d + (Complex.I • (S * (c * d)) + Complex.I • (S * (c * d))) := by abel
      _ = v := by
        rw [e1, e2, ← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
  · exact (hcT T hT).add_right (((hSc T (hsT T hT)).mul_right (hdT T hT)).smul_right _)

end VonNeumannAlgebra

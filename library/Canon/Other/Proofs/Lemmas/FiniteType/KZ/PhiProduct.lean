import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Phi

/-!
# The KZ associator of a sum of commuting pairs

If two pairs of arguments commute with each other, the solutions of the KZ equation of their sum
are the products of the solutions, and so are the associators.
-/

noncomputable section

open Set Filter Topology NormedSpace

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {n : ℕ} {A B A₁ B₁ A₂ B₂ : 𝔸}

/-- An element commuting with both arguments commutes with the associator. -/
theorem commute_phi (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {x : 𝔸}
    (hxA : Commute x A) (hxB : Commute x B) : Commute x (phi A B) := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hG := commute_kzBase h hA hB hxA hxB hm
  have hG' := commute_kzBase h hB hA hxB hxA hm
  have e := kzBase_eq_reflect_mul_phi h hA hB hm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e
  refine (isUnit_kzBase h hB hA hm).mul_left_cancel ?_
  rw [← mul_assoc, ← hG'.eq, mul_assoc, ← e, hG.eq, e, mul_assoc]

theorem kzBase_add_commuting (h : IsNilpotentSpace I n) (hA₁ : A₁ ∈ I) (hB₁ : B₁ ∈ I)
    (hA₂ : A₂ ∈ I) (hB₂ : B₂ ∈ I) (hAA : Commute A₁ A₂) (hAB : Commute A₁ B₂)
    (hBA : Commute B₁ A₂) (hBB : Commute B₁ B₂) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kzBase (A₁ + A₂) (B₁ + B₂) t = kzBase A₁ B₁ t * kzBase A₂ B₂ t := by
  have hG₁ := isTangentialSolution_kzBase h hA₁ hB₁
  have hG₂ := isTangentialSolution_kzBase h hA₂ hB₂
  refine IsTangentialSolution.eqOn (Y := fun u => kzBase A₁ B₁ u * kzBase A₂ B₂ u) h
    (I.add_mem hA₁ hA₂) (fun u _ => kzRegular_mem (I.add_mem hB₁ hB₂) u)
    (isTangentialSolution_kzBase h (I.add_mem hA₁ hA₂) (I.add_mem hB₁ hB₂)) ⟨fun u hu => ?_, ?_⟩ ht
  · refine ((hG₁.1 u hu).mul (hG₂.1 u hu)).congr_deriv ?_
    have hA' := commute_kzBase h hA₁ hB₁ hAA.symm hBA.symm hu
    have hB' := commute_kzBase h hA₁ hB₁ hAB.symm hBB.symm hu
    have hc : Commute (poleCoeff A₂ (kzRegular B₂) u) (kzBase A₁ B₁ u) :=
      (hA'.smul_left _).add_left (hB'.smul_left _)
    rw [← mul_assoc (kzBase A₁ B₁ u), ← hc.eq]
    simp only [poleCoeff, kzRegular, add_mul, smul_add, mul_assoc]
    abel
  · have := hG₁.2.mul hG₂.2
    rw [mul_one] at this
    refine this.congr' (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun u hu => ?_)
    have hneg : logExp (-(A₁ + A₂)) u = logExp (-A₁) u * logExp (-A₂) u := by
      let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
      rw [logExp, neg_add, smul_add]
      exact exp_add_of_commute ((hAA.neg_left.neg_right.smul_left _).smul_right _)
    have hc : Commute (logExp (-A₂) u) (kzBase A₁ B₁ u) :=
      (((commute_kzBase h hA₁ hB₁ hAA.symm hBA.symm hu).neg_left.smul_left _).symm).exp_right.symm
    simp only [hneg, mul_assoc]
    rw [← mul_assoc (logExp (-A₂) u), hc.eq, mul_assoc]

/-- The associator of a sum of commuting pairs is the product of the associators. -/
theorem phi_add_commuting (h : IsNilpotentSpace I n) (hA₁ : A₁ ∈ I) (hB₁ : B₁ ∈ I)
    (hA₂ : A₂ ∈ I) (hB₂ : B₂ ∈ I) (hAA : Commute A₁ A₂) (hAB : Commute A₁ B₂)
    (hBA : Commute B₁ A₂) (hBB : Commute B₁ B₂) :
    phi (A₁ + A₂) (B₁ + B₂) = phi A₁ B₁ * phi A₂ B₂ := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hS := fun {a b : 𝔸} (ha : a ∈ I) (hb : b ∈ I) => I.add_mem ha hb
  have e1 := kzBase_eq_reflect_mul_phi h hA₁ hB₁ hm
  have e2 := kzBase_eq_reflect_mul_phi h hA₂ hB₂ hm
  have e := kzBase_eq_reflect_mul_phi h (hS hA₁ hA₂) (hS hB₁ hB₂) hm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e1 e2 e
  have hc : Commute (kzBase B₂ A₂ (1 / 2)) (phi A₁ B₁) :=
    commute_phi h hA₁ hB₁ (commute_kzBase h hB₂ hA₂ hAB hAA hm).symm
      (commute_kzBase h hB₂ hA₂ hBB hBA hm).symm
  refine (isUnit_kzBase h (hS hB₁ hB₂) (hS hA₁ hA₂) hm).mul_left_cancel ?_
  rw [← e, kzBase_add_commuting h hA₁ hB₁ hA₂ hB₂ hAA hAB hBA hBB hm,
    kzBase_add_commuting h hB₁ hA₁ hB₂ hA₂ hBB hBA hAB hAA hm, e1, e2]
  simp only [mul_assoc]
  rw [← mul_assoc (kzBase B₂ A₂ (1 / 2)) (phi A₁ B₁), hc.eq, mul_assoc]

end Canon.NilpotentODE

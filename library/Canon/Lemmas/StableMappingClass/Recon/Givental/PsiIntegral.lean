/-
The integrals of the powers of a cotangent class in genus zero.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws

/-!
# The powers of a cotangent class in genus zero

With `ψ = p^*ψ + D` for the section `s` at the first point, `s^*ψ = 0` as `s^*D = -ψ` and
`p ∘ s = id`.  So `ψ^(k+1) = p^*ψ^(k+1) + D · p^*ψ^k`, the first summand vanishes for degree
reasons and the integral of the second is that of `ψ^k`.

## Main results

* `StableMappingClass.Recon.integral_psiClass_zero_pow`: the integral of `ψ₁^k` over
  `M(0, k + 3)` is one.
* `StableMappingClass.Recon.integral_psiClass_zero_pow_ne_zero`: it is not zero.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- A class of a degree above the dimension vanishes. -/
theorem eq_zero_of_isPureDegree_gt (hM : M.IsDeligneMumford) {g n d : ℕ} (h : 2 < 2 * g + n)
    {x : ComplexCohomology (M.space g n)} (hx : IsPureDegree d x)
    (hd : 2 * (3 * g + n - 3) < d) : x = 0 := by
  refine eq_zero_of_integral_mul hM h fun y => ?_
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero, map_zero]
  | of l b =>
    exact (integralFacts_of_isDeligneMumford hM).eq_zero h (hx.mul ⟨b, rfl⟩) (by omega)
  | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]

/-- **The integral of `ψ₁^k` over `M(0, k + 3)` is one.** -/
theorem integral_psiClass_zero_pow (hM : M.IsDeligneMumford) (hG : ForgetFacts M)
    (pt : M.space 0 3) : ∀ k, M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k) = 1
  | 0 => by
    rw [pow_zero]
    exact (integralFacts_of_isDeligneMumford hM).integral_one
  | k + 1 => by
    have := subsingleton_space_zero_three hM
    have h : 2 < 2 * 0 + (k + 3) := by omega
    obtain ⟨D, hD, hψD⟩ := exists_sectionClass hM h (0 : Fin (k + 3)) pt
    have hs := forget_comp_sectionMap hM h (0 : Fin (k + 3)) pt
    have hsp : ∀ z : ComplexCohomology (M.space 0 (k + 3)),
        ComplexCohomology.pullback (sectionMap M (0 : Fin (k + 3)) pt)
          (ComplexCohomology.pullback (M.forget h) z) = z := fun z => by
      rw [singularCohomologyRingMap_map, hs, singularCohomologyRingMap_id]
      rfl
    set ψ := M.psiClass (g := 0) (0 : Fin (k + 3)).castSucc with hψ
    set y := ComplexCohomology.pullback (M.forget h) (M.psiClass (0 : Fin (k + 3))) with hy
    have hψy : ψ = y + D := hG.psiClass_castSucc 0 (k + 2) h 0 pt D hD
    have hDψ : D * ψ = 0 := by
      refine mul_eq_zero_of_pullback_eq_zero
        (fun a ha => eq_zero_of_integral_mul hM (by omega) ha) hD ?_
      rw [hψy, map_add, hy, hsp, hψD, neg_add_cancel]
    have hψDy : ∀ j, ψ * (D * y ^ j) = 0 := fun j => by
      rw [← mul_assoc, (commute_psiClass M _ D).eq, hDψ, zero_mul]
    have hpow : ∀ j, ψ ^ (j + 1) = y ^ (j + 1) + D * y ^ j := by
      intro j
      induction j with
      | zero => rw [pow_one, pow_one, pow_zero, mul_one, hψy]
      | succ j ih =>
        rw [pow_succ' ψ, ih, mul_add, hψDy, add_zero, hψy, add_mul, ← pow_succ']
    have htop : M.psiClass (g := 0) (0 : Fin (k + 3)) ^ (k + 1) = 0 :=
      eq_zero_of_isPureDegree_gt hM h (IsPureDegree.pow (⟨_, rfl⟩ : IsPureDegree 2 _) _)
        (by omega)
    have h0 : y ^ (k + 1) = 0 := by rw [hy, ← map_pow, htop, map_zero]
    show M.integral 0 (k + 1 + 3) (ψ ^ (k + 1)) = 1
    rw [hpow, h0, zero_add, hD, one_mul, hy, map_pow, hsp]
    exact integral_psiClass_zero_pow hM hG pt k

/-- **The integral of `ψ₁^k` over `M(0, k + 3)` is not zero.** -/
theorem integral_psiClass_zero_pow_ne_zero (hM : M.IsDeligneMumford) (hG : ForgetFacts M)
    (k : ℕ) : M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k) ≠ 0 := by
  obtain ⟨e, -⟩ := id hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  rw [integral_psiClass_zero_pow hM hG ((e 0 3).symm (StableNodalCurve.Moduli.mk B)) k]
  exact one_ne_zero

end StableMappingClass.Recon

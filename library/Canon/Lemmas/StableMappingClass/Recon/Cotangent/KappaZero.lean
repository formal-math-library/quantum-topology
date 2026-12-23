/-
The class `κ₀` is the number `2g - 2 + n`.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaGluing
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# The class `κ₀`

`κ₀` has degree zero, so it is constant along paths.  On `M(0, 3)` it is the integral of one
cotangent class over `M(0, 4)`, which is one, and elsewhere every point is joined to the boundary,
where `κ₀` is the sum of the classes of the smaller spaces, as `2g - 2 + n` is.

## Main results

* `StableMappingClass.Recon.kappaClass_zero_eq`: `κ₀ = (2g - 2 + n) · 1`.
* `StableMappingClass.Recon.exists_kappaClass_zero_eq_smul_one`: without points it is a non-zero
  multiple of one in genus at least two.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- The value of `κ₀` on `M(0, 3)` is one. -/
theorem valueAt_kappaClass_zero_zero_three (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (hR : RelabelFacts M) (x : M.space 0 3) :
    ComplexCohomology.valueAt x (kappaClass M 0 0 3) = 1 := by
  have := subsingleton_space_zero_three hM
  have h := isPushforward_kappaClass (j := 0) M (show 2 < 2 * 0 + 3 by omega)
    (exists_isPushforward_space hM (by omega) _ _ _) 1
  rw [mul_one, map_one, mul_one, zero_add, pow_one, eq_valueAt_smul_one x (kappaClass M 0 0 3),
    map_smul, (integralFacts_of_isDeligneMumford hM).integral_one, smul_eq_mul, mul_one] at h
  rw [h, show M.psiClass (g := 0) (Fin.last 3) = ComplexCohomology.pullback
      (M.relabel (g := 0) (Equiv.swap (0 : Fin 4) (Fin.last 3))).hom (M.psiClass (0 : Fin 4)) by
    rw [hF.relabel 0 4 (by omega), Equiv.symm_swap, Equiv.swap_apply_left],
    hR.integral_relabel 0 4 (by omega), ← pow_one (M.psiClass (0 : Fin 4))]
  exact integral_psiClass_zero_pow hM hG x 1

/-- **`κ₀ = (2g - 2 + n) · 1`.** -/
theorem kappaClass_zero_eq (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
    (hB : GluingBaseChange M) {g n : ℕ} (h : 2 < 2 * g + n) :
    kappaClass M 0 g n = (2 * (g : ℂ) - 2 + n) • 1 := by
  have hR : RelabelFacts M := relabelFacts_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
      ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β :=
    fun g n h α => exists_isPushforward_space hM h _ _ α
  induction hN : 3 * g + n using Nat.strong_induction_on generalizing g n with
  | _ N ih =>
    subst hN
    refine eq_of_valueAt_eq ?_ (by rw [map_smul, ComplexCohomology.degreeZero_one]) fun x => ?_
    · obtain ⟨a, ha⟩ := isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul 0 g n
      rw [ha]
      exact (ComplexCohomology.degreeZero_of _ a).trans (if_pos rfl)
    rw [map_smul, valueAt_unit, smul_eq_mul, mul_one]
    by_cases h3 : 3 * g + n = 3
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      rw [valueAt_kappaClass_zero_zero_three hM hF hG hR x]
      norm_num
    obtain ⟨y, hy, hyx⟩ := H.exists_boundary_joined g n (by omega) x
    rw [← valueAt_congr hyx]
    simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hy
    rcases hy with ⟨g₁, n₁, g₂, n₂, hg, hn, σ, p, rfl⟩ | ⟨g', hg, σ, p, rfl⟩
    · have hs₁ : 2 < 2 * g₁ + (n₁ + 1) := H.stable_of_nonempty g₁ (n₁ + 1) ⟨p.1⟩
      have hs₂ : 2 < 2 * g₂ + (n₂ + 1) := H.stable_of_nonempty g₂ (n₂ + 1) ⟨p.2⟩
      show ComplexCohomology.valueAt ((M.relabel σ).hom ((M.glueSep hg hn).hom p)) _ = _
      rw [← valueAt_pullback (M.relabel σ).hom,
        pullback_relabel_kappaClass hpush H.eq_zero_of_integral_mul hF hR 0 h σ,
        ← valueAt_pullback (M.glueSep hg hn).hom,
        pullback_glueSep_kappaClass hpush hF hB 0 hg hn hs₁ hs₂,
        ih _ (by omega) hs₁ rfl, ih _ (by omega) hs₂ rfl]
      simp only [map_add, map_smul, map_one, valueAt_unit, smul_eq_mul, mul_one]
      subst hg hn
      push_cast
      ring
    · have hs : 2 < 2 * g' + (n + 2) := H.stable_of_nonempty g' (n + 2) ⟨p⟩
      show ComplexCohomology.valueAt ((M.relabel σ).hom ((M.glueNonsep hg).hom p)) _ = _
      rw [← valueAt_pullback (M.relabel σ).hom,
        pullback_relabel_kappaClass hpush H.eq_zero_of_integral_mul hF hR 0 h σ,
        ← valueAt_pullback (M.glueNonsep hg).hom,
        pullback_glueNonsep_kappaClass hpush H.eq_zero_of_integral_mul hF hB 0 hg hs,
        ih _ (by omega) hs rfl, map_smul, valueAt_unit, smul_eq_mul, mul_one]
      subst hg
      push_cast
      ring

/-- **Without points `κ₀` is a non-zero multiple of one** in genus at least two. -/
theorem exists_kappaClass_zero_eq_smul_one (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (hB : GluingBaseChange M) {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℂ, c ≠ 0 ∧ kappaClass M 0 g 0 = c • 1 := by
  refine ⟨((2 * g - 2 : ℕ) : ℂ), Nat.cast_ne_zero.2 (by omega), ?_⟩
  rw [kappaClass_zero_eq hM hF hG hB (n := 0) (by omega), Nat.cast_sub (by omega)]
  simp

end StableMappingClass.Recon

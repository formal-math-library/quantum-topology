/-
The class `κ₀` with a single point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFacts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFibreValue.Section
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.GluingBaseChange

/-!
# The class `κ₀` with a single point

In genus zero each further point adds one to `κ₀`, by base change along forgetting, which holds
with at least one point.  Non-separating gluing with a point keeps it.  So with a point
`κ₀ = (2g - 2 + n) · 1`, before any fact about forgetting the only point is known.

## Main results

* `kappaClass_zero_genus_zero`, `kappaClass_zero_succ`.
* `kappaClass_zero_one`: `κ₀ = (2g - 1) · 1` with one point in genus at least two.
-/

open AlgebraicTopology DirectSum ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- `κ₀` is a scalar. -/
theorem exists_kappaClass_zero_eq_smul (hM : M.IsDeligneMumford) {g n : ℕ}
    (h : 2 < 2 * g + n) : ∃ μ : ℂ, kappaClass M 0 g n = μ • 1 := by
  obtain ⟨μ, hμ⟩ := exists_isPushforward_forget_smul_one hM h (M.psi (g := g) (Fin.last n))
  exact ⟨μ, (eq_kappaClass M h (fun _ => eq_zero_of_integral_mul hM h)
    (by rw [zero_add, pow_one]; exact hμ)).symm⟩

/-- **`κ₀ = k + 1` on the spheres with `k + 3` points.** -/
theorem kappaClass_zero_genus_zero (hM : M.IsDeligneMumford) (k : ℕ) :
    kappaClass M 0 0 (k + 3) = ((k : ℂ) + 1) • 1 := by
  have := subsingleton_space_zero_three hM
  have hR := relabelFacts_of_isDeligneMumford hM
  have hF := psiGluingFacts_of_isDeligneMumford hM
  have hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0 := fun _ _ hs _ => eq_zero_of_integral_mul hM hs
  have hκ : ∀ {n : ℕ} (h : 2 < 2 * 0 + n),
      IsPushforward (M.forget h) (M.integral 0 (n + 1)) (M.integral 0 n)
        (M.psiClass (Fin.last n)) (kappaClass M 0 0 n) := fun {n} h => by
    have h1 := isPushforward_kappaClass (j := 0) M h (exists_isPushforward_space hM h _ _ _)
    rwa [zero_add, pow_one] at h1
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := (connectedSpace_space hM (by omega)).toNonempty
  induction k with
  | zero =>
    have h3 : 2 < 2 * 0 + 3 := by omega
    obtain ⟨μ, hμ⟩ := exists_kappaClass_zero_eq_smul hM h3
    obtain ⟨D, hD, -⟩ := exists_sectionClass hM h3 (0 : Fin 3) pt
    have h1 := hκ h3 1
    rw [hμ, smul_mul_assoc, one_mul, map_smul,
      (integralFacts_of_isDeligneMumford hM).integral_one, map_one, mul_one, smul_eq_mul, mul_one,
      show M.psiClass (g := 0) (Fin.last 3) = ComplexCohomology.pullback
          (M.relabel (g := 0) (Equiv.swap (0 : Fin 3).castSucc (Fin.last 3))).hom
          (M.psiClass (0 : Fin 3).castSucc) by
        rw [hF.relabel 0 4 (by omega), Equiv.symm_swap, Equiv.swap_apply_left],
      hR.integral_relabel 0 4 (by omega), psiClass_castSucc_zero_four hM 0 pt D hD] at h1
    have h2 := hD 1
    rw [mul_one, map_one, mul_one, (integralFacts_of_isDeligneMumford hM).integral_one] at h2
    rw [hμ, h1, h2, Nat.cast_zero, zero_add (1 : ℂ)]
  | succ k ih =>
    have h : 2 < 2 * 0 + (k + 2 + 1) := by omega
    have h' : 2 < 2 * 0 + (k + 2 + 2) := by omega
    obtain ⟨D, hD, -⟩ := exists_sectionClass hM h' (Fin.last (k + 3)) pt
    have hy : ComplexCohomology.pullback (forgetPenultimate M h') (M.psiClass (Fin.last (k + 3))) =
        M.psiClass (Fin.last (k + 4)) - D := by
      rw [forgetPenultimate, ← singularCohomologyRingMap_map,
        eq_sub_of_add_eq (psiClass_castSucc_eq hM 0 (k + 3) h' (Fin.last (k + 3)) pt D hD).symm,
        map_sub, hF.relabel 0 (k + 3 + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left,
        pullback_relabel_sectionClass_last hR h' (hpair 0 (k + 3 + 2) (by omega)) pt hD]
    have h1 := isPushforward_pullback_forget hM 0 (k + 2 + 1) h h'
      (exists_forget_forgetPenultimate_value_succ hM h h') _ _ (hκ h)
    rw [hy, ih, map_smul, map_one] at h1
    have h2 : IsPushforward (M.forget h') (M.integral 0 (k + 3 + 2)) (M.integral 0 (k + 3 + 1))
        D 1 := isPushforward_forget_sectionClass hM h' _ pt hD
    have h3 := IsPushforward.unique (hpair 0 (k + 3 + 1) (by omega)) h1
      (IsPushforward.sub (hκ h') h2)
    rw [eq_sub_iff_add_eq] at h3
    rw [← h3, Nat.cast_succ, add_smul ((k : ℂ) + 1), one_smul]

/-- **`κ₀ = 2g - 2 + n` with at least one point.** -/
theorem kappaClass_zero_succ (hM : M.IsDeligneMumford) :
    ∀ g m : ℕ, 3 < 2 * g + (m + 1) →
      kappaClass M 0 g (m + 1) = (2 * (g : ℂ) - 1 + m) • 1
  | 0, m, h => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [kappaClass_zero_genus_zero hM k]
    push_cast
    ring_nf
  | g + 1, m, h => by
    have hs : 2 < 2 * (g + 1) + (m + 1) := by omega
    have hs' : 2 < 2 * g + (m + 1 + 2) := by omega
    obtain ⟨μ, hμ⟩ := exists_kappaClass_zero_eq_smul hM hs
    have h0 := isPushforward_kappaClass (j := 0) M hs (exists_isPushforward_space hM hs _ _ _)
    rw [zero_add, pow_one, hμ] at h0
    have h1 := isNonsepBaseChange_succ_of_sectionBaseChange hM
      (sectionBaseChange_of_isDeligneMumford hM) g m (by omega) (g + 1) rfl hs hs' _ _ h0
    rw [pullback_glueNonsepNew_psiClass_last (psiGluingFacts_of_isDeligneMumford hM) rfl hs',
      map_smul, map_one] at h1
    have h2 := isPushforward_kappaClass (j := 0) M hs' (exists_isPushforward_space hM hs' _ _ _)
    rw [zero_add, pow_one, kappaClass_zero_succ hM g (m + 2) (by omega)] at h2
    have h3 := IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs') h1 h2
    obtain ⟨x⟩ := (connectedSpace_space hM hs').toNonempty
    have h4 := congrArg (ComplexCohomology.valueAt x) h3
    rw [map_smul, map_smul, valueAt_unit, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h4
    rw [hμ, h4]
    push_cast
    ring_nf

/-- **`κ₀ = 2g - 1` with one point** in genus at least two. -/
theorem kappaClass_zero_one (hM : M.IsDeligneMumford) {g : ℕ} (hg : 2 ≤ g) :
    kappaClass M 0 g 1 = (2 * (g : ℂ) - 1) • 1 := by
  rw [kappaClass_zero_succ hM g 0 (by omega), Nat.cast_zero, add_zero]

end StableMappingClass.Recon

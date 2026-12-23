/-
Forgetting a point of a push-forward along a separating gluing.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Product
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaGluing

/-!
# Forgetting a point of a push-forward along a separating gluing

Push-forward by forgetting followed by pull-back along a separating gluing is the sum over the
sides of the point.  By duality, pull-back by forgetting of a push-forward along the gluing is the
sum of the push-forwards of the pull-backs with the point on either side.

## Main definitions

* `StableMappingClass.Recon.ForgetSepBaseChange M`: base change of forgetting and gluing.

## Main results

* `pullback_forget_eq_add`: the dual base change.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- **Base change of forgetting and separating gluing**: the push-forward by forgetting, pulled
back along the gluing, is the sum of the push-forwards on either side of the point. -/
def ForgetSepBaseChange : Prop :=
  ∀ g₁ n₁ g₂ n₂ (hs : 2 < 2 * (g₁ + g₂) + (n₁ + n₂)) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) α β c₁ c₂,
    IsPushforward (M.forget hs) (M.integral (g₁ + g₂) (n₁ + n₂ + 1))
      (M.integral (g₁ + g₂) (n₁ + n₂)) α β →
    IsPushforward ((M.forget hs₁).prodMap (ContinuousMap.id _))
      (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (glueSepLeft M rfl rfl) α) c₁ →
    IsPushforward ((ContinuousMap.id _).prodMap (M.forget hs₂))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (glueSepRight M rfl rfl) α) c₂ →
    ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
      (rfl : n₁ + n₂ = n₁ + n₂)).hom β = c₁ + c₂

variable {M} {g₁ n₁ g₂ n₂ : ℕ}

/-- **Forgetting the point of a push-forward**: the push-forwards with the point on either
side. -/
theorem pullback_forget_eq_add (hM : M.IsDeligneMumford) (hB : ForgetSepBaseChange M)
    (hs : 2 < 2 * (g₁ + g₂) + (n₁ + n₂)) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1))
    {y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    {β : ComplexCohomology (M.space (g₁ + g₂) (n₁ + n₂))}
    {βl βr : ComplexCohomology (M.space (g₁ + g₂) (n₁ + n₂ + 1))}
    (hβ : IsPushforward (M.glueSep rfl rfl).hom (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (M.integral (g₁ + g₂) (n₁ + n₂)) y β)
    (hl : IsPushforward (glueSepLeft M rfl rfl) (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1))
      (M.integral (g₁ + g₂) (n₁ + n₂ + 1))
      (ComplexCohomology.pullback ((M.forget hs₁).prodMap (ContinuousMap.id _)) y) βl)
    (hr : IsPushforward (glueSepRight M rfl rfl) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2))
      (M.integral (g₁ + g₂) (n₁ + n₂ + 1))
      (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (M.forget hs₂)) y) βr) :
    ComplexCohomology.pullback (M.forget hs) β = βl + βr := by
  have hodd := fun {g n : ℕ} (h : 2 < 2 * g + n) => integral_eq_zero_of_odd hM h
  have podd := pairIntegral_of_odd_space hM
  refine sub_eq_zero.1 (eq_zero_of_integral_mul hM (by omega) fun c => ?_)
  obtain ⟨pc, hpc⟩ := exists_isPushforward_space hM hs (M.forget hs) (M.integral _ _) c
  obtain ⟨P₁, hP₁⟩ := exists_linearPush_pair hM (n₁ := n₁ + 1) hs₁ (n₂ := n₂ + 1) hs₂
    ((M.forget hs₁).prodMap (ContinuousMap.id _)) (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1))
  obtain ⟨P₂, hP₂⟩ := exists_linearPush_pair hM (n₁ := n₁ + 1) hs₁ (n₂ := n₂ + 1) hs₂
    ((ContinuousMap.id _).prodMap (M.forget hs₂)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2))
  have key := hB g₁ n₁ g₂ n₂ hs hs₁ hs₂ c pc _ _ hpc (hP₁ _) (hP₂ _)
  rw [sub_mul, map_sub, sub_eq_zero,
    ← IsPushforward.apply_mul_left (hodd (by omega)) (hodd hs) hpc β, hβ, key, mul_add, map_add,
    add_mul, map_add, hl, hr,
    IsPushforward.apply_mul_left (podd _ _ _ _ (by omega) hs₂) (podd _ _ _ _ hs₁ hs₂) (hP₁ _) y,
    IsPushforward.apply_mul_left (podd _ _ _ _ hs₁ (by omega)) (podd _ _ _ _ hs₁ hs₂) (hP₂ _) y]

end StableMappingClass.Recon

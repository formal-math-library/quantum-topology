/-
Base change along forgetting many points.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree

/-!
# Base change along forgetting many points

Push-forward by forgetting the last point commutes with pullback by forgetting the `m` points
before it, so a pullback of `κ_j` by forgetting `m` points is the push-forward of a pullback of
`ψ^(j+1)`.  Forgetting a point has a class of degree two pushing forward to one, the class of a
section.

## Main definitions

* `StableMappingClass.Recon.forgetMiddle h m`: the map forgetting the `m` points before the last.

## Main results

* `StableMappingClass.Recon.isPushforward_forgetMiddle`: the iterated base change.
* `StableMappingClass.Recon.isPushforward_forgetMiddle_kappaClass`: its case of the classes `κ`.
* `StableMappingClass.Recon.exists_isPushforward_forget_one`: a class pushing forward to one.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- The map forgetting the `m` points before the last. -/
def forgetMiddle (M : ModuliIntersectionData.{1}) {g n : ℕ} (h : 2 < 2 * g + n) :
    ∀ m, C(M.space g (n + m + 1), M.space g (n + 1))
  | 0 => ContinuousMap.id _
  | m + 1 => (forgetMiddle M h m).comp (forgetPenultimate M (n := n + m) (by omega))

/-- **Push-forward by forgetting the last point commutes with forgetting many others.** -/
theorem isPushforward_forgetMiddle (hG : ForgetFacts M) (h : 2 < 2 * g + n)
    {α : ComplexCohomology (M.space g (n + 1))} {β : ComplexCohomology (M.space g n)}
    (hαβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β) (m : ℕ)
    (hm : 2 < 2 * g + (n + m)) :
    IsPushforward (M.forget hm) (M.integral g (n + m + 1)) (M.integral g (n + m))
      (ComplexCohomology.pullback (forgetMiddle M h m) α)
      (ComplexCohomology.pullback (M.forgetMany h m) β) := by
  induction m with
  | zero =>
    have e : ∀ k (x : ComplexCohomology (M.space g k)),
        ComplexCohomology.pullback (ContinuousMap.id (M.space g k)) x = x :=
      fun k => AlgHom.congr_fun (singularCohomologyRingMap_id ℂ)
    rw [forgetMiddle, ModuliIntersectionData.forgetMany]
    exact (e n β).symm ▸ (e (n + 1) α).symm ▸ hαβ
  | succ m ih =>
    have hm' : 2 < 2 * g + (n + m) := by omega
    rw [forgetMiddle, ModuliIntersectionData.forgetMany, ← singularCohomologyRingMap_map,
      ← singularCohomologyRingMap_map]
    exact hG.baseChange g (n + m) hm' hm _ _ (ih hm')

/-- **A pullback of `κ_j` by forgetting many points is a push-forward.** -/
theorem isPushforward_forgetMiddle_kappaClass (hG : ForgetFacts M)
    (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
      ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
    (h : 2 < 2 * g + n) (j m : ℕ) (hm : 2 < 2 * g + (n + m)) :
    IsPushforward (M.forget hm) (M.integral g (n + m + 1)) (M.integral g (n + m))
      (ComplexCohomology.pullback (forgetMiddle M h m) (M.psiClass (Fin.last n) ^ (j + 1)))
      (ComplexCohomology.pullback (M.forgetMany h m) (kappaClass M j g n)) :=
  isPushforward_forgetMiddle hG h (isPushforward_kappaClass M h (hpush g n h _)) m hm

/-- **Forgetting a point has a class of degree two pushing forward to one.** -/
theorem exists_isPushforward_forget_one (H : IntegralFacts M) (hM : M.IsDeligneMumford)
    (hG : ForgetFacts M) (pt : M.space 0 3)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0)
    {g m : ℕ} (h : 2 < 2 * g + (m + 1)) :
    ∃ e : singularCohomologyB ℂ (M.space g (m + 2)) ℂ 2,
      IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
        (ComplexCohomology.of 2 e) 1 := by
  obtain ⟨D, hD, -⟩ := exists_sectionClass hM h 0 pt
  obtain ⟨e, he⟩ := isPureDegree_of_isPushforward (b := 2) (by omega)
    (H.integral_of g (m + 1) h) (H.integral_of g (m + 2) (by omega))
    (hpair g (m + 2) (by omega)) isPureDegree_one hD
  refine ⟨e, ?_⟩
  have h1 := isPushforward_mul_section (hG.forget_sectionMap g m h 0 pt) hD 1
  rwa [mul_one, map_one, he] at h1

end StableMappingClass.Recon

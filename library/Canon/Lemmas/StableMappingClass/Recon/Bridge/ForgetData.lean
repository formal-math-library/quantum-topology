/-
Forgetting points on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetBase
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SectionSupport

/-!
# Forgetting points on Deligne–Mumford data

Deligne–Mumford data have push-forwards, perfect pairings, a three-pointed sphere and section
classes vanishing on the smooth curves, so the statements about forgetting points need only the
laws of forgetting and of the cotangent classes.

## Main results

* `StableMappingClass.Recon.isPushforward_forgetMiddle_kappa`: the pullbacks of `κ_j` are
  push-forwards.
* `StableMappingClass.Recon.exists_isPushforward_forget_unit`: a class pushing forward to one.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ} (hM : M.IsDeligneMumford)
include hM

/-- There is a three-pointed sphere among the points of the data. -/
theorem nonempty_space_zero_three : Nonempty (M.space 0 3) := by
  obtain ⟨e, -⟩ := hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  exact ⟨(e 0 3).symm (StableNodalCurve.Moduli.mk B)⟩

/-- The pullbacks of `κ_j` by forgetting points are push-forwards. -/
theorem isPushforward_forgetMiddle_kappa (hG : ForgetFacts M) (h : 2 < 2 * g + n) (j m : ℕ)
    (hm : 2 < 2 * g + (n + m)) :
    IsPushforward (M.forget hm) (M.integral g (n + m + 1)) (M.integral g (n + m))
      (ComplexCohomology.pullback (forgetMiddle M h m) (M.psiClass (Fin.last n) ^ (j + 1)))
      (ComplexCohomology.pullback (M.forgetMany h m) (kappaClass M j g n)) :=
  isPushforward_forgetMiddle_kappaClass hG
    (fun _ _ hs α => exists_isPushforward_space hM hs _ _ α) h j m hm

/-- Forgetting a point has a class of degree two pushing forward to one. -/
theorem exists_isPushforward_forget_unit (hG : ForgetFacts M) {m : ℕ}
    (h : 2 < 2 * g + (m + 1)) :
    ∃ e : singularCohomologyB ℂ (M.space g (m + 2)) ℂ 2,
      IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
        (ComplexCohomology.of 2 e) 1 :=
  let ⟨pt⟩ := nonempty_space_zero_three hM
  exists_isPushforward_forget_one (integralFacts_of_isDeligneMumford hM) hM hG pt
    (intersectionFacts_of_isDeligneMumford hM).eq_zero_of_integral_mul h

end StableMappingClass.Recon

/-
Classes of the moduli spaces of curves that are taken by choice are the only ones.
-/
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Values

/-!
# The choices behind `κ_j` and the three-point numbers

The class `κ_j` is some push-forward of a power of `ψ`, and the number `Ω_{0,3}(u, w, x)` is read at
some point of `M(0, 3)`.  On the Deligne–Mumford spaces there is one push-forward only, and the
number is the same at every point.

## Main results

* `Supplements.kappa_eq_iff`: `κ_j` is the only push-forward.
* `Supplements.threePoint_eq_valueAt`: the three-point number, at any point.
-/

open ModuliIntersectionData

namespace Supplements

variable {M : ModuliIntersectionData.{1}}

/-- On the Deligne–Mumford spaces the class `κ_j` is the push-forward of `ψ ^ (j + 1)` at the
forgotten point, and no other class is one. -/
theorem kappa_eq_iff (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n) (j : ℕ)
    {κ : ComplexCohomology (M.space g n)} :
    M.kappa h j = κ ↔ IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) κ := by
  have e := existsUnique_isPushforward hM h (M.forget h) (M.integral g (n + 1))
    (M.psiClass (Fin.last n) ^ (j + 1))
  obtain ⟨β, hβ, -⟩ := id e
  have hκ := M.isPushforward_kappa h j β hβ
  exact ⟨fun h' => h' ▸ hκ, fun h' => e.unique hκ h'⟩

/-- The three-point number of a cohomological field theory is the value of its class at any point
of `M(0, 3)`. -/
theorem threePoint_eq_valueAt {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : UnitalCohFT M V) (v : Fin 3 → V) (p : M.space 0 3) :
    F.threePoint v = ComplexCohomology.valueAt p (F.omega 0 3 v) := by
  have hp := (StableMappingClass.Recon.intersectionFacts_of_isDeligneMumford
    F.isDeligneMumford).pathConnectedSpace_zero_three
  rw [UnitalCohFT.threePoint, dif_pos hp, LinearMap.compMultilinearMap_apply]
  exact StableMappingClass.Moduli.valueAt_congr (PathConnectedSpace.joined _ _) _

end Supplements

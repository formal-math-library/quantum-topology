/-
Existence of the Deligne–Mumford intersection data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Atlases
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact

/-!
# Existence of the Deligne–Mumford intersection data

The spaces of stable curves are compact and Hausdorff with orbifold charts at all curves, and
forgetting is continuous, the smooth curves being dense.  So they form intersection data of the
Deligne–Mumford spaces.

## Main results

* `exists_moduliIntersectionData_isDeligneMumford`.
-/

noncomputable section

namespace StableMappingClass.Moduli

/-- **The Deligne–Mumford intersection data exist.** -/
theorem exists_moduliIntersectionData_isDeligneMumford :
    ∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford :=
  exists_isDeligneMumford_of_charts t2Space compactSpace_moduli
    (fun _ _ h => continuous_forgetClass_moduli h)
    fun _ _ h C =>
      (exists_orbifoldChart h C).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

end StableMappingClass.Moduli

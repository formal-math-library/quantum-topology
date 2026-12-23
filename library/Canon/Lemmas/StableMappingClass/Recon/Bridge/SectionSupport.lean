/-
The classes of the sections vanish on the smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Section

/-!
# The classes of the sections on the smooth curves

A section of the forgetful map glues on a sphere, so its values lie in the boundary and its class
restricts to zero on the smooth curves.

## Main results

* `StableMappingClass.Recon.sectionMap_mem_boundary`: the values.
* `StableMappingClass.Recon.pullback_smoothInclusion_sectionClass`: the restriction.
-/

open ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g m : ℕ}

/-- The section takes its values in the boundary. -/
theorem sectionMap_mem_boundary (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)) :
    sectionMap M i pt x ∈ M.toModularGluingData.boundary g (m + 2) := by
  refine Or.inl ?_
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨g, m, 0, 2, Nat.add_zero g, rfl, Equiv.swap i.castSucc (Fin.last m).castSucc,
    (M.relabel (Equiv.swap i (Fin.last m)) x, pt), rfl⟩

/-- **The class of a section restricts to zero on the smooth curves.** -/
theorem pullback_smoothInclusion_sectionClass (hM : M.IsDeligneMumford)
    (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
    {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    ComplexCohomology.pullback (smoothInclusion M g (m + 2)) D = 0 :=
  have := compactSpace_space hM g (m + 1)
  pullback_smoothInclusion_eq_zero_of_mem_boundary hM (by omega) (by omega)
    (sectionMap_mem_boundary i pt) hD

end StableMappingClass.Recon

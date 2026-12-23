/-
Limits of ultrafilters of smooth stable curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BranchValues
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Limit

/-!
# Limits of ultrafilters of smooth curves

Along an ultrafilter of smooth stable curves with covers of the plane of bounded degree the
branch values form a cluster tree, and the bodies of the tree form the limit.

## Main results

* `StableMappingClass.Moduli.exists_nodal_limit`: every ultrafilter of smooth stable curves has a
  nodal limit.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- **Limits of smooth curves.**  An ultrafilter of smooth stable curves eventually is nearly within
one nodal curve of the genus `g`, by maps holomorphic on the collars. -/
theorem exists_nodal_limit (l : Ultrafilter (StableNodalCurve g n))
    (hl : ∀ᶠ D : StableNodalCurve g n in l, D.nodes = 0) :
    ∃ (C : NodalCurve n)
      (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim C.branch C.mark) z ∧
      (∑ᶠ K : ConnectedComponents C.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
          g + Nat.card (ConnectedComponents C.carrier) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
        ∃ h : C.carrier → D.carrier, IsNearlyWithinBy z r ε D h ∧
          ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z s).symm '' ring r (1 / 2)) := by
  obtain ⟨l', rfl, d, m, lab, z, f, P, hm, hz, hf, hlab⟩ := exists_branch_values l hl
  obtain ⟨C, z', hz', hg, hlim⟩ := hf.exists_nodalLimit hz hm lab hlab
  exact ⟨C, z', hz', hg, fun r hr ε hε => eventually_map.2 (hlim r hr ε hε)⟩

end StableMappingClass.Moduli

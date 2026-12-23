/-
Complexifications of compact groups as those of groups of unitary matrices.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Complexifications and groups of unitary matrices

## Main results

* `Supplements.exists_unitarySubgroup`: a compact group with a faithful unitary representation has
  the same complexification as a group of unitary matrices.
-/

open HopfAlgebra FurtherProofs.CompactFactors

namespace Supplements

/-- If a compact group has a faithful unitary representation, then its complexification is that of a
group of unitary matrices. -/
theorem exists_unitarySubgroup {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [SimplyConnectedSpace G] {n : ℕ} {ρ : G →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : Continuous ρ)
    (hinj : Function.Injective ρ) {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
    {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    ∃ (K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (κ : K →* WithConv (A →ₐ[ℂ] ℂ)),
      CompactSpace K ∧ SimplyConnectedSpace K ∧ IsComplexification κ := by
  let e₀ : G ≃* ρ.range := MonoidHom.ofInjective hinj
  have hc : Continuous e₀ := hρ.subtype_mk _
  let e : G ≃ₜ ρ.range := Continuous.homeoOfEquivCompactToT2 (f := e₀.toEquiv) hc
  have hs (g) : e₀.symm (e₀ g) = g := e₀.symm_apply_apply g
  refine ⟨ρ.range, ι.comp e₀.symm.toMonoidHom, e.compactSpace,
    e.symm.toHomotopyEquiv.simplyConnectedSpace, fun f f' h => hι.injective (funext fun g => ?_),
    Set.ext fun f => ⟨?_, fun hf => ?_⟩⟩
  · have h1 : (ι (e₀.symm (e₀ g))).ofConv f = (ι (e₀.symm (e₀ g))).ofConv f' := congrFun h (e₀ g)
    rwa [hs] at h1
  · rintro ⟨a, rfl⟩
    exact isRepresentativeFunction_comp (hι.range_eq.subset ⟨a, rfl⟩)
      (q := e₀.symm.toMonoidHom) e.symm.continuous
  · obtain ⟨a, ha⟩ := hι.range_eq.superset (isRepresentativeFunction_comp hf
      (q := e₀.toMonoidHom) hc)
    exact ⟨a, funext fun k => (congrFun ha (e₀.symm k)).trans (congrArg f (e₀.apply_symm_apply k))⟩

end Supplements

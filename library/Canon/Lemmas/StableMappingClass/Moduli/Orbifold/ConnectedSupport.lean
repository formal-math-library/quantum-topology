/-
Classes of top degree with compact support in a connected open set of a compact orbifold.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.TopDegree

/-!
# Classes of top degree with connected support

On a connected open set of a compact orbifold the classes of top degree with compact support are
known by their integral: a cocycle with support in the set and integral zero kills the cycles
relative to the complement of the set.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.killsRelCycles_of_integral_eq_zero`
-/

open AlgebraicTopology Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] {weight : X → ℕ}
  {chart : X → OrbifoldChart d X}

/-- **A class of top degree with compact support in a connected open set and integral zero** kills
the cycles relative to the complement of that set. -/
theorem IsOrbifoldAtlas.killsRelCycles_of_integral_eq_zero (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) {K W : Set X} (hW : IsOpen W) (hWc : IsConnected W) (hK : IsClosed K)
    (hKW : K ⊆ W) {χ : singularCocyclesB ℂ X ℂ (2 * d)} (hχ : IsVanishingOn χ.1 Kᶜ)
    (h0 : h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk χ)) = 0) :
    KillsRelCycles W univ χ.1 := by
  have : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x W hW hx =>
      (Recon.isOpen_pathComponentIn h hW x).mem_nhds (mem_pathComponentIn_self hx)
  obtain ⟨x₀, -, hj⟩ := hW.isConnected_iff_isPathConnected.1 hWc
  refine Recon.killsRelCycles_of_joinedIn h hd hW (fun y hy => hj hy) hK.isCompact hKW
    ⟨hχ.mono fun x hx => hx.2, fun σ _ => congrFun (mem_singularCocycles_iff.1 χ.2) σ⟩ ?_
  rw [integral, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_zero] at h0
  exact h0.resolve_left (inv_ne_zero (Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero))

end StableMappingClass.Moduli

/-
A local diffeomorphism from the hyperbolic plane onto an orientable surface whose covering
transformations are isometries uniformises the surface.
-/
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Lemmas.Teichmuller.PlaneOrientation
import Canon.Teichmuller.Uniformization
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Covering transformations and Fuchsian groups

Let `p` be a local diffeomorphism from the upper half-plane onto an orientable surface, such that
any two points with the same image are exchanged by an isometry `γ` with `p ∘ γ = p`.  These
isometries preserve the orientation, so they are Möbius transformations; they form a discrete
group, and `p` is the quotient map of its action.

* `Teichmuller.exists_isUniformization_of_deck`: such a map uniformises the surface.
-/

open UpperHalfPlane Topology
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

attribute [local instance] isManifold_real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {p : ℍ → S}

/-- A local diffeomorphism `p` from the upper half-plane onto an orientable surface uniformises it
if any two points with the same image are exchanged by an isometry `γ` with `p ∘ γ = p`. -/
theorem exists_isUniformization_of_deck (hS : Manifold.IsOrientableB (𝓡 2) S)
    (hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (hs : Function.Surjective p)
    (hdeck : ∀ z w : ℍ, p z = p w → ∃ γ : ℍ ≃ᵢ ℍ, γ z = w ∧ ∀ u, p (γ u) = p u) :
    ∃ Δ : Subgroup SL(2, ℝ), IsUniformization Δ p := by
  obtain ⟨o⟩ := hS
  let Δ : Subgroup SL(2, ℝ) :=
    { carrier := {g | ∀ u, p (g • u) = p u}
      mul_mem' := fun {a b} ha hb u => by rw [mul_smul, ha, hb]
      one_mem' := fun u => by rw [one_smul]
      inv_mem' := fun {a} ha u => by rw [← ha, smul_inv_smul] }
  refine ⟨Δ, discreteTopology_of_wandering Δ fun z => ?_,
    hl.isLocalHomeomorph.isOpenMap.isQuotientMap hl.contMDiff.continuous hs,
    hl.isLocalHomeomorph, fun z w => ⟨fun h => ?_, fun ⟨g, hg, h⟩ => h ▸ (hg z).symm⟩⟩
  · obtain ⟨e, hz, he⟩ := hl.isLocalHomeomorph z
    exact ⟨e.source, e.open_source.mem_nhds hz, fun g u hu hgu =>
      e.injOn hgu hu (he ▸ g.2 u)⟩
  · obtain ⟨γ, hγ, hp⟩ := hdeck z w h
    obtain ⟨M, hM | hM⟩ := exists_eq_smul_or_smul_mirror γ.isometry
    · exact ⟨M, fun u => hM u ▸ hp u, hM z ▸ hγ⟩
    · have hJ : ∀ u, p (((M : GL (Fin 2) ℝ) * J) • u) = p u := fun u => by
        rw [mul_smul, show J • u = mirror u from
          UpperHalfPlane.ext (by rw [coe_J_smul]; apply Complex.ext <;> simp [mirror])]
        exact hM u ▸ hp u
      have h1 := det_pos_of_comp_smul o (hl.contMDiff.of_le (by simp))
        (fun z => ((hl z).mfderivToContinuousLinearEquiv (by simp)).bijective) hJ
      exact absurd h1 (by simp)

end Teichmuller

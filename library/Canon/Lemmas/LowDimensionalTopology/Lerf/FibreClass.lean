/-
The class of a fibration over the circle.
-/
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.FibredOverCircle
import Mathlib.GroupTheory.Finiteness

/-!
# The class of a fibration over the circle

A connected space that is fibred over the circle with connected compact surface fibre has a
homomorphism of its fundamental group onto `ℤ` with finitely generated kernel, the group of the
fibre.

## Main results

* `LowDimensionalTopology.exists_surjective_fg_ker_of_isFibredOverCircle`
-/

open Bundle Topology
open Topology.CircleBundle

namespace LowDimensionalTopology

/-- A space that is fibred over the circle has a class onto `ℤ` with finitely generated
kernel. -/
theorem exists_surjective_fg_ker_of_isFibredOverCircle {N : Type} [TopologicalSpace N]
    [LocallyPathConnectedSpace N] (h : Manifold3.IsFibredOverCircle N)
    (x₀ : N) :
    ∃ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, Function.Surjective φ ∧ φ.ker.FG := by
  obtain ⟨f, F, _, hcpt, hman, hconn, htriv⟩ := h
  have htriv' : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := fun b => by
    obtain ⟨e, hb⟩ := htriv b
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hb).symm, hb⟩
  obtain ⟨e, hb⟩ := htriv (f x₀)
  let θ : ↥(f ⁻¹' {f x₀}) ≃ₜ F := e.preimageSingletonHomeomorph hb
  have hFc : IsConnected (f ⁻¹' {f x₀}) :=
    isConnected_iff_connectedSpace.2 (θ.symm.surjective.connectedSpace θ.symm.continuous)
  obtain ⟨Φ, mon, hΦ⟩ := exists_isUnwrapping f htriv' x₀
  let φ : FundamentalGroup N x₀ →* Multiplicative ℤ :=
    (Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)
  refine ⟨φ, ?_, ?_⟩
  · have hx : (mon ^ (1 : ℤ)) ⟨x₀, rfl⟩ ∈
        connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀})) := by
      have : ConnectedSpace ↥(f ⁻¹' {f x₀}) := isConnected_iff_connectedSpace.1 hFc
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    obtain ⟨γ, hγ⟩ := (hΦ.zpow_apply_mem_connectedComponent_iff 1).1 hx
    intro n
    refine ⟨γ ^ n.toAdd, ?_⟩
    rw [map_zpow]
    show (Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ)) ^ n.toAdd = n
    rw [hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  · obtain ⟨-, hker⟩ := injective_map_component_and_range_eq_ker f (φ := φ) hΦ fun _ => rfl
    rw [← hker]
    have hx₀ : x₀ ∈ f ⁻¹' {f x₀} := rfl
    have hC : connectedComponentIn (f ⁻¹' {f x₀}) x₀ = f ⁻¹' {f x₀} :=
      hFc.isPreconnected.connectedComponentIn hx₀
    let η : ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) ≃ₜ F :=
      (Homeomorph.setCongr hC).trans θ
    have hman' := hman.of_homeomorph η.symm
    have := η.symm.compactSpace
    have := η.symm.surjective.connectedSpace η.symm.continuous
    have := hman'.locallyPathConnectedSpace
    have := hman'.t2Space
    have := hman'.pathConnectedSpace
    have : Group.FG (FundamentalGroup ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀)
        ⟨x₀, mem_connectedComponentIn hx₀⟩) :=
      SemilocallySimplyConnected.fundamentalGroup_fg hman'.semilocallySimplyConnected _
    exact (Group.fg_iff_subgroup_fg _).1 inferInstance

end LowDimensionalTopology

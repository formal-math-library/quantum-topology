import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.ComponentSteps
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Base

/-!
# Rigidity of sides and of their components

Rigidity passes along homeomorphisms of compact sides, so it is a property of the set, and a
proper side is rigid when its components are.

## Main results

* `Canon.Chartwise.IsCompactSide.apply_eq_zero_iff_of_homeomorph`
* `Canon.Chartwise.IsPeripherallyRigid.of_side_homeomorph`
* `Canon.Chartwise.IsPeripherallyRigid.of_hasComponentsWith`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h k k₁ : N → ℝ}

/-- A homeomorphism of compact sides carries edge to edge, by invariance of domain. -/
theorem IsCompactSide.apply_eq_zero_iff_of_homeomorph (hh : IsCompactSide h) (hk : IsCompactSide k)
    (Φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x}) (x : {x // 0 ≤ h x}) :
    k (Φ x).1 = 0 ↔ h x.1 = 0 := by
  have key : ∀ {f g : N → ℝ}, IsCompactSide f → IsCompactSide g →
      ∀ (Ψ : {x // 0 ≤ f x} ≃ₜ {x // 0 ≤ g x}) x, 0 < f x.1 → 0 < g (Ψ x).1 :=
    fun {f g} hf hg Ψ x hx => hg.interior_eq.le
      (mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3)) (A := {y | 0 ≤ f y})
        (B := {y | 0 ≤ g y}) Ψ
        (hf.interior_eq.ge hx))
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact le_antisymm (not_lt.1 fun hp => (key hh hk Φ x hp).ne' hx) x.2
  · refine le_antisymm (not_lt.1 fun hp => ?_) (Φ x).2
    have := key hk hh Φ.symm (Φ x) hp
    rw [Φ.symm_apply_apply] at this
    exact this.ne' hx

/-- A homeomorphism of compact sides carries rigidity: it carries edge to edge by invariance of
domain. -/
theorem IsPeripherallyRigid.of_side_homeomorph (hk : IsCompactSide k) (hh : IsCompactSide h)
    (hr : IsPeripherallyRigid M k) (Φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x}) :
    IsPeripherallyRigid M h := by
  exact hr.of_homeomorph Φ (hh.apply_eq_zero_iff_of_homeomorph hk Φ)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A proper compact side is rigid when the sides that its components are, are rigid. -/
theorem IsPeripherallyRigid.of_hasComponentsWith [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [ConnectedSpace N] (hk : IsCompactSide k)
    (hne : {x | 0 ≤ k x} ≠ univ) (hr : HasComponentsWith (IsPeripherallyRigid M) k) :
    IsPeripherallyRigid M k := by
  refine .of_components hk hne fun x hx => ?_
  have := hk.locallyPathConnectedSpace
  obtain ⟨k', hk', hk0, -, hke⟩ := hk.exists_component hx
  exact ⟨k', hk0, hke, hr x hx k' hk' hk0⟩

end Canon.Chartwise

end

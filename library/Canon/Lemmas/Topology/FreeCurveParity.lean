/-
The fibres of a function on a curve with a free action of a finite group.
-/
import Canon.Lemmas.Topology.CurveParity
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Covering.Quotient

/-!
# The fibres of an invariant function on a curve

A finite group acts freely on a curve and keeps a function.  Then the quotient is a curve, too, and
the function descends to it.  So the numbers of points in two fibres agree modulo twice the order of
the group.

## Main result

* `Topology.ncard_fibre_modEq_of_free`
-/

open Filter Set

namespace Topology

/-- **The fibres of an invariant function** on a curve with a free action of a finite group. -/
theorem ncard_fibre_modEq_of_free {Z : Type*} [TopologicalSpace Z] [T2Space Z] {Γ : Type*}
    [Group Γ] [Finite Γ] [MulAction Γ Z] [ContinuousConstSMul Γ Z]
    (hΓ : ∀ (g : Γ) (z : Z), g • z = z → g = 1)
    (hZ : ∀ z : Z, ∃ φ : OpenPartialHomeomorph ℝ Z, z ∈ φ.target) {τ : Z → ℝ}
    (hτ : Continuous τ) (hτΓ : ∀ (g : Γ) (z : Z), τ (g • z) = τ z) {a b : ℝ} (hab : a < b)
    (hC : IsCompact (τ ⁻¹' Icc a b))
    (hend : ∀ z, τ z = a ∨ τ z = b → ∃ φ : OpenPartialHomeomorph ℝ Z, ∃ s ∈ φ.source, φ s = z ∧
      (IsIncreasingAt (τ ∘ φ) s ∨ IsIncreasingAt (-(τ ∘ φ)) s)) :
    (τ ⁻¹' {a}).ncard ≡ (τ ⁻¹' {b}).ncard [MOD 2 * Nat.card Γ] := by
  have : LocallyCompactSpace Z := by
    choose φ hφ using hZ
    let : ChartedSpace ℝ Z := ⟨range fun z => (φ z).symm, fun z => (φ z).symm, hφ, mem_range_self⟩
    exact ChartedSpace.locallyCompactSpace ℝ Z
  have : IsCancelSMul Γ Z := isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ
  let p : Z → Quotient (MulAction.orbitRel Γ Z) := Quotient.mk _
  have hp : IsQuotientCoveringMap p Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  -- charts of the quotient
  have h1 {z : Z} {φ : OpenPartialHomeomorph ℝ Z} {s : ℝ} (hs : s ∈ φ.source) (hz : φ s = z) :
      ∃ ψ : OpenPartialHomeomorph ℝ (Quotient (MulAction.orbitRel Γ Z)),
        s ∈ ψ.source ∧ ⇑ψ = p ∘ φ := by
    obtain ⟨e, he, hpe⟩ := hp.isCoveringMap.isLocalHomeomorph z
    exact ⟨φ.trans e, ⟨hs, by rwa [← hz] at he⟩, by rw [hpe]; rfl⟩
  -- the function on the quotient
  let σ : Quotient (MulAction.orbitRel Γ Z) → ℝ := Quotient.lift τ fun _ _ ⟨g, hg⟩ => hg ▸ hτΓ g _
  have hσ (y : ℝ) : (τ ⁻¹' {y}).ncard = (σ ⁻¹' {y}).ncard * Nat.card Γ := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    exact Nat.card_congr (((Equiv.sigmaSubtypeFiberEquivSubtype p (p := (· ∈ τ ⁻¹' {y}))
      (q := (· ∈ σ ⁻¹' {y})) fun _ => Iff.rfl).symm.trans (Equiv.sigmaCongrRight fun x =>
        hp.fiberEquivGroup ⟨_, (hp.surjective x).choose_spec⟩)).trans (Equiv.sigmaEquivProd _ _))
  obtain ⟨-, -, h⟩ := ncard_fibre_modEq (τ := σ) (fun y => by
    obtain ⟨z, rfl⟩ := hp.surjective y
    obtain ⟨φ, hφ⟩ := hZ z
    obtain ⟨ψ, hψ, hψφ⟩ := h1 (φ.map_target hφ) (φ.right_inv hφ)
    refine ⟨ψ, ?_⟩
    have h2 := ψ.map_source hψ
    rwa [hψφ, Function.comp_apply, φ.right_inv hφ] at h2) (hτ.quotient_lift _) hab (by
      rw [← hp.surjective.image_preimage (σ ⁻¹' Icc a b)]
      exact hC.image hp.continuous) fun y hy => by
        obtain ⟨z, rfl⟩ := hp.surjective y
        obtain ⟨φ, s, hs, hz, h⟩ := hend z hy
        obtain ⟨ψ, hψ, hψφ⟩ := h1 hs hz
        refine ⟨ψ, s, hψ, by rw [hψφ, Function.comp_apply, hz], ?_⟩
        rwa [hψφ]
  rw [hσ, hσ]
  exact h.mul_right' _

end Topology

/-
Diffeomorphisms from injective maps with smooth local inverses.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Diffeomorphisms from smooth local inverses

## Main result

* `Manifold.exists_diffeomorph_of_inverse`: a smooth map that over an open set is injective and has
  smooth local inverses is there a diffeomorphism.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- A smooth map that over an open set is injective and has smooth local inverses is there a
diffeomorphism. -/
theorem exists_diffeomorph_of_inverse {β : C → Y} (hβ : ContMDiff I J ∞ β) {D : Opens Y}
    (hinj : InjOn β (β ⁻¹' D))
    (hD : ∀ y ∈ D, ∃ ℓ : Y → C, ∀ᶠ y' in 𝓝 y, ContMDiffAt J I ∞ ℓ y' ∧ β (ℓ y') = y') :
    ∃ Φ : (⟨β ⁻¹' D, D.isOpen.preimage hβ.continuous⟩ : Opens C) ≃ₘ⟮I, J⟯ D,
      ∀ x, (Φ x : Y) = β x := by
  have hbij : Function.Bijective fun x : β ⁻¹' (D : Set Y) => (⟨β x, x.2⟩ : D) := by
    refine ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hD y y.2
    have h := hℓ.self_of_nhds.2
    exact ⟨⟨ℓ y, by rw [mem_preimage, h]; exact y.2⟩, Subtype.ext h⟩
  set e := Equiv.ofBijective _ hbij
  refine ⟨⟨e, ?_, ?_⟩, fun x => rfl⟩
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact hβ.comp contMDiff_subtype_val
  · rw [← ContMDiff.subtypeVal_comp_iff]
    intro y
    obtain ⟨ℓ, hℓ⟩ := hD y y.2
    refine (contMDiffAt_subtype_iff.2 hℓ.self_of_nhds.1).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually hℓ] with y' hy'
    have h3 : e.symm y' = ⟨ℓ y', by rw [mem_preimage, hy'.2]; exact y'.2⟩ :=
      e.symm_apply_eq.2 (Subtype.ext hy'.2.symm)
    exact congrArg Subtype.val h3

end Manifold

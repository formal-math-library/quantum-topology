/-
A compact simply connected Lie group as a simply connected compact form.
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.WittenVolume.Semisimple
import Canon.Lie.CompactForm

/-!
# Compact simply connected Lie groups as matrix groups

A compact connected simply connected Lie group is isomorphic, as a topological group, to a group
of unitary matrices whose complexified Lie algebra has nondegenerate Killing form.

## Main results

* `LowDimensionalTopology.Witten.exists_compactModel`
-/

open Function
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LowDimensionalTopology.Witten

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Type*) [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

include E in
/-- A compact simply connected Lie group is a simply connected compact form of a semisimple Lie
algebra of matrices. -/
theorem exists_compactModel :
    ∃ (n : ℕ) (K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (e : G ≃ₜ* K)
      (L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)),
      LieAlgebra.IsKilling ℂ L ∧ CompactSpace K ∧
      LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
        (KTheory.matrixSubmonoid K) (L.incl : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) ∧
      ∀ X, X ∈ Gauge.lieAlgebra (KTheory.matrixSubmonoid K) ↔
        X ∈ Gauge.lieAlgebra (MonoidHom.mrange
          (((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp K.subtype).comp
            e.toMulEquiv.toMonoidHom)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  obtain ⟨L, hL, hK⟩ := WittenVolume.exists_isKilling_span_lieAlgebra hι hinj hu
  let f : G →* Matrix.unitaryGroup (Fin n) ℂ := ι.codRestrict _ hu
  have hfc : Continuous f := hι.subtype_mk _
  have hfi : Injective f := fun a b h => hinj (congrArg Subtype.val h)
  let e₀ : G ≃* f.range := MonoidHom.ofInjective hfi
  have he₀ : Continuous e₀ := hfc.subtype_mk _
  let h₀ : G ≃ₜ f.range := he₀.homeoOfEquivCompactToT2 (f := e₀.toEquiv)
  let e : G ≃ₜ* f.range :=
    { e₀ with
      continuous_toFun := he₀
      continuous_invFun := h₀.symm.continuous }
  have hM : KTheory.matrixSubmonoid f.range = MonoidHom.mrange ι := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, ⟨a, rfl⟩, rfl⟩
  refine ⟨n, f.range, e, L, hK, h₀.compactSpace, ?_, fun X => by rw [hM]; rfl⟩
  rw [hM]
  have hr : Bijective ι.mrangeRestrict :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), ι.mrangeRestrict_surjective⟩
  have hrc : Continuous ι.mrangeRestrict := hι.subtype_mk _
  let h₁ : G ≃ₜ MonoidHom.mrange ι :=
    hrc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hr)
  exact
    { isUnit := by
        rintro _ ⟨a, rfl⟩
        exact (Group.isUnit a).map ι
      isCompact := by
        rw [MonoidHom.coe_mrange]
        exact isCompact_range hι
      simplyConnectedSpace := (h₁.symm.toHomotopyEquiv).simplyConnectedSpace
      map_lie := fun _ _ => rfl
      injective := Subtype.val_injective
      range_eq := (show LinearMap.range (L.incl : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) = L.toSubmodule
        from SetLike.coe_injective Subtype.range_coe).trans hL }

end LowDimensionalTopology.Witten

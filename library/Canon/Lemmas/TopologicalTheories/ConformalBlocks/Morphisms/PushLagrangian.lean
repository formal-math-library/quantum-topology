/-
Images of Lagrangian subgroups under diffeomorphisms of marked surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.ImageForms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.LinearAlgebra.LagrangianSummand

/-!
# Images of Lagrangian subgroups

A diffeomorphism of marked surfaces carries the summands of the components to one another and
respects the cup product pairings, so it carries Lagrangian subgroups to Lagrangian subgroups.

## Main results

* `FarTopology.ConformalBlocks.isCupLagrangian_push`.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage.isFrameExponent`: frame exponents on an image.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface}

/-- A pull-back carries the classes of a component to those of the component over it. -/
theorem pullClass_mem_componentClasses (φ : Morphism.MarkedDiffeo S T) {x : S.surface.carrier}
    {a : singularCohomologyB ℤ T.surface.carrier ℤ 1}
    (ha : a ∈ T.surface.componentClasses (φ.1 x)) :
    pullClass φ a ∈ S.surface.componentClasses x := by
  have hmaps : ∀ y ∈ (connectedComponent x)ᶜ, φ.1 y ∈ (connectedComponent (φ.1 x))ᶜ := by
    intro y hy hφy
    refine hy ?_
    have h := φ.1.symm.continuous.image_connectedComponent_subset (φ.1 x) ⟨_, hφy, rfl⟩
    rwa [φ.1.symm_apply_apply, φ.1.symm_apply_apply] at h
  let ψ : C(↥(connectedComponent x)ᶜ, ↥(connectedComponent (φ.1 x))ᶜ) :=
    ⟨fun y => ⟨φ.1 y, hmaps y y.2⟩,
      (φ.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine LinearMap.mem_ker.2 ?_
  rw [← LinearMap.comp_apply, pullClass, ← singularCohomologyB.map_comp,
    show (⟨φ.1, φ.1.continuous⟩ : C(S.surface.carrier, T.surface.carrier)).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent x)ᶜ, S.surface.carrier)) =
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponent (φ.1 x))ᶜ, T.surface.carrier)).comp ψ from rfl,
    singularCohomologyB.map_comp, LinearMap.comp_apply, LinearMap.mem_ker.1 ha, map_zero]

/-- **A diffeomorphism of marked surfaces carries Lagrangian subgroups to Lagrangian
subgroups.** -/
theorem isCupLagrangian_push (q : Quot (Morphism.Isotopic (S₁ := S) (S₂ := T)))
    {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) : T.surface.IsCupLagrangian (Morphism.push q L) := by
  induction q using Quot.ind with | mk φ => ?_
  obtain ⟨β, hβ, hsup, hlag⟩ := hL
  set ψ : Morphism.MarkedDiffeo T S := ⟨φ.1.symm, φ.2.symm⟩
  have hφψ : ∀ a, pullClass φ (pullClass ψ a) = a := pullClass_pullClass_symm φ
  have hψφ : ∀ a, pullClass ψ (pullClass φ a) = a := pullClass_pullClass_symm ψ
  have hiso := ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1) hβ
    T.isCupPairing_cupForm φ.1 φ.2.1
  refine ⟨T.cupForm, T.isCupPairing_cupForm, le_antisymm (fun a ha => ?_)
    (iSup_le fun _ => inf_le_left), fun y => ?_⟩
  · have h : pullClass φ a ∈ L := ha
    rw [hsup] at h
    have h' := Submodule.mem_map_of_mem (f := pullClass ψ) h
    rw [hψφ, Submodule.map_iSup] at h'
    refine (iSup_le fun x => ?_ : ⨆ x, Submodule.map (pullClass ψ)
      (L ⊓ S.surface.componentClasses x) ≤ _) h'
    refine le_iSup_of_le (φ.1 x) ?_
    rintro _ ⟨b, ⟨hb, hbx⟩, rfl⟩
    refine ⟨(congrArg (· ∈ L) (hφψ b)).mpr hb, pullClass_mem_componentClasses ψ ?_⟩
    exact (congrArg (fun z => b ∈ S.surface.componentClasses z)
      (φ.1.symm_apply_apply x)).mpr hbx
  · obtain ⟨x, rfl⟩ := φ.1.surjective y
    have hx := hlag x
    rw [LinearMap.BilinForm.isLagrangianB_restrict_comap_iff] at hx ⊢
    refine ⟨fun a ha b hb => ?_, fun M hM hle hMiso a ha => ?_⟩
    · exact (hiso a b).symm.trans (hx.1 _ ⟨ha.1, pullClass_mem_componentClasses φ ha.2⟩ _
        ⟨hb.1, pullClass_mem_componentClasses φ hb.2⟩)
    · refine hx.2 (M.map (pullClass φ)) ?_ ?_ ?_ ⟨a, ha, rfl⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact pullClass_mem_componentClasses φ (hM hb)
      · rintro b ⟨hb, hbx⟩
        refine ⟨pullClass ψ b, hle ⟨(congrArg (· ∈ L) (hφψ b)).mpr hb,
          pullClass_mem_componentClasses ψ ?_⟩, hφψ b⟩
        exact (congrArg (fun z => b ∈ S.surface.componentClasses z)
          (φ.1.symm_apply_apply x)).mpr hbx
      · rintro _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩
        exact (hiso b d).trans (hMiso b hb d hd)

variable {m : ℕ} {φ : Morphism.MarkedDiffeo S T} {c : PointedCurve S m} {c' : PointedCurve T m}

/-- **Frame exponents are the same on an image**, for the carried subgroups. -/
theorem PointedCurve.IsImage.isFrameExponent (h : IsImage φ c c')
    {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {Λ : ℂ}
    (hΛ : letI := c.complexStructure.chartedSpace; IsFrameExponent S.surface L L' Λ) :
    letI := c'.complexStructure.chartedSpace
    IsFrameExponent T.surface (Morphism.push (Quot.mk _ φ) L)
      (Morphism.push (Quot.mk _ φ) L') Λ := by
  obtain ⟨n, R, hR, -⟩ := hΛ.2.2.2
  rw [hΛ.eq_frameExponent hR]
  exact (h.isPeriodRatio hR).isFrameExponent c'.complexStructure (isCupLagrangian_push _ hΛ.2.1)
    (isCupLagrangian_push _ hΛ.2.2.1)

end FarTopology.ConformalBlocks

end

/-
Composites and isotopies of mapping cylinders of spin surfaces.
-/
import Canon.Lemmas.Bordism.MappingCylinderMap
import Canon.Lemmas.SpinTQFT.Rigid.CanonicalMaps

/-!
# Composites and isotopies of spin mapping cylinders

The mapping cylinders of spin surfaces compose: if two diffeomorphisms carry spin structures to
spin structures, so does their composite, and a gluing of their mapping cylinders is, as a
bordism, the mapping cylinder of the composite, the incoming diffeomorphism being applied first.
Isotopic diffeomorphisms have mapping cylinders in one class of bordisms.

## Main results

* `BordismB.ExtendedSpinBordism.exists_isMappingCylinder_trans`
* `BordismB.ExtendedSpinBordism.mk_toBordismB_of_isGluing_mappingCylinder`
* `BordismB.ExtendedSpinBordism.IsMappingCylinder.mk_toBordismB_eq_of_isotopic`
* `BordismB.IsProductSpin.eq`: a cylinder structure is the product of one structure at most.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB

/-- A spin structure of a cylinder is the product of at most one spin structure. -/
theorem IsProductSpin.eq {m : ℕ} {M : ClosedOrientedManifold m}
    {σ σ' : RigidSpinStructure M.orientation} {q : RigidSpinStructure (cylinder M).orientation}
    (h : IsProductSpin σ q) (h' : IsProductSpin σ' q) : σ = σ' :=
  RigidSpinStructure.transport_injective <| PathTransport.ext' fun γ =>
    (h.toFun_cylinderFrame γ (Path.refl (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1))).symm.trans
      (h'.toFun_cylinderFrame γ _)

end BordismB

namespace BordismB.ExtendedSpinBordism

open ClosedOrientedManifold

variable {S T U : ExtendedSpinSurface}
  {f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier}
  {g : T.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.toExtendedSurface.surface.carrier}
  {hf : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation f}
  {hg : T.toExtendedSurface.surface.orientation.Preserves U.toExtendedSurface.surface.orientation g}

/-- The bordism of a mapping cylinder is in the class of the diffeomorphism. -/
theorem IsMappingCylinder.mk_toBordismB {W : ExtendedSpinBordism S T} (h : W.IsMappingCylinder f hf) :
    Hom.mk W.toExtendedBordismB.toBordismB = Hom.ofDiffeo f hf := by
  obtain ⟨q, h₀, h₁, -, rfl⟩ := h
  exact ExtendedTQFTB.mk_mappingCylinder_toBordismB hf

/-- If two diffeomorphisms carry the spin structures to one another, their composite, the first
one applied first, has a mapping cylinder. -/
theorem exists_isMappingCylinder_trans
    (hf : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation f)
    (hg : T.toExtendedSurface.surface.orientation.Preserves
      U.toExtendedSurface.surface.orientation g)
    (hS : S.spin.IsPullback f T.spin Set.univ)
    (hT : T.spin.IsPullback g U.spin Set.univ) :
    ∃ (hfg : S.toExtendedSurface.surface.orientation.Preserves
        U.toExtendedSurface.surface.orientation (f.trans g)) (W : ExtendedSpinBordism S U),
      W.IsMappingCylinder (f.trans g) hfg := by
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡 2) (𝓡 2) 1 g := g.contMDiff.of_le (by simp)
  have hfg : S.toExtendedSurface.surface.orientation.Preserves
      U.toExtendedSurface.surface.orientation (f.trans g) :=
    hg.comp hf (hd.mdifferentiable one_ne_zero) (hc.mdifferentiable one_ne_zero)
  have h := RigidSpinStructure.IsPullback.comp_univ hf hg hc hd hS hT
  exact ⟨hfg, exists_isMappingCylinder_of_isPullback _ hfg h⟩

/-- A gluing of the mapping cylinders of `f` and `g` is, as a bordism, the mapping cylinder of
`g ∘ f`. -/
theorem mk_toBordismB_of_isGluing_mappingCylinder {W₁ : ExtendedSpinBordism S T} {W₂ : ExtendedSpinBordism T U}
    {X : ExtendedSpinBordism S U} {j₁ j₂} (h₁ : W₁.IsMappingCylinder f hf)
    (h₂ : W₂.IsMappingCylinder g hg) (h : W₁.IsGluing W₂ X j₁ j₂)
    (hfg : S.toExtendedSurface.surface.orientation.Preserves
      U.toExtendedSurface.surface.orientation (f.trans g)) :
    Hom.mk X.toExtendedBordismB.toBordismB =
      Hom.mk (ExtendedBordismB.mappingCylinder (f.trans g) hfg).toBordismB := by
  rw [ExtendedTQFTB.mk_mappingCylinder_toBordismB hfg, ← Hom.mk_comp_mk_eq_of_isGluing h.1.1,
    h₁.mk_toBordismB, h₂.mk_toBordismB]
  exact Hom.ofDiffeo_comp_ofDiffeo f hf g hg

/-- Mapping cylinders of isotopic diffeomorphisms are in one class of bordisms. -/
theorem IsMappingCylinder.mk_toBordismB_eq_of_isotopic
    {F G : OrientedDiffeo S.toExtendedSurface.surface T.toExtendedSurface.surface}
    {W W' : ExtendedSpinBordism S T} (h : W.IsMappingCylinder F.1 F.2) (h' : W'.IsMappingCylinder G.1 G.2)
    (hi : F.Isotopic G) :
    Hom.mk W.toExtendedBordismB.toBordismB = Hom.mk W'.toExtendedBordismB.toBordismB := by
  rw [h.mk_toBordismB, h'.mk_toBordismB]
  exact hi.ofDiffeo_eq

end BordismB.ExtendedSpinBordism

end

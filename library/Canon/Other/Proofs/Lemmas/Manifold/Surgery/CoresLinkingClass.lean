import Canon.Other.Proofs.Lemmas.Manifold.Link.CoresLinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider

/-!
# Linking vectors and homology classes in a surgery

The linking numbers of a cycle off the new cores with the components, modulo the columns of the
linking matrix, depend only on the homology class of the cycle in the result of the surgery.

## Main results

* `Canon.SpatialFramedLink.exists_coresLinking_hom`
-/

noncomputable section

open Set Topology Matrix
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- The inclusion of the complement of the new cores. -/
def coresInclusion (σ : Fin F.numComponents → ℝ × ℂ → M) : C(↥(tubeCores σ)ᶜ, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The class in a surgery of a cycle off the new cores determines its linking numbers with the
components modulo the linking matrix. -/
theorem exists_coresLinking_hom [PathConnectedSpace M]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    ∃ f : singularHomology 1 M →+
        (Fin F.numComponents → ℤ) ⧸ F.linkingMatrix.mulVecLin.range.toAddSubgroup,
      ∀ z : singularCycles ↥(tubeCores σ)ᶜ 0,
        f (singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z)) =
          QuotientAddGroup.mk fun i => evalChain (g.coresLinkingCocycle i) z.1 := by
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  set w₀ := F.toLink.farPoint
  set x₀ := g.exteriorMap w₀
  obtain ⟨φ, hφ, hker, hφγ⟩ := exists_homologyPresentation hτ g w₀
  let R := F.linkingMatrix.mulVecLin.range.toAddSubgroup
  have hR : R = φ.ker := AddSubgroup.ext fun x => (hker x).symm
  let e : ((Fin F.numComponents → ℤ) ⧸ R) ≃+ singularHomology 1 M :=
    ((QuotientAddGroup.quotientAddEquivOfEq hR).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)).trans
      (AddEquiv.ofBijective (hurewiczHom x₀) EulerSpider.bijective_hurewiczHom)
  refine ⟨e.symm.toAddMonoidHom, fun z => ?_⟩
  let h : C(↥(tubeCores σ)ᶜ, ↥(F.toLink.sphereImage)ᶜ) := g.exteriorHomeomorph.symm
  obtain ⟨a, ha⟩ := (EulerSpider.bijective_hurewiczHom (x := w₀)).surjective
    (singularHomologyMap 1 h (cycleClass _ 0 z))
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass γ = a := congrArg Additive.ofMul hγ
  have hlk : (fun i => evalChain (g.coresLinkingCocycle i) z.1) =
      (F.toLink.angleHom w₀ γ).toAdd := by
    funext i
    rw [← g.coresLinkingEquiv_cycleClass i z]
    show F.toLink.linkingEquiv (singularHomologyMap 1 h (cycleClass _ 0 z)) i = _
    rw [← ha]
    show F.toLink.abelianAngles F.toLink.farPoint
      ((Hurewicz.hurewiczIso F.toLink.farPoint).toLinearEquiv.symm (hurewiczHom w₀ _)) i = _
    rw [show hurewiczHom w₀ (abelianizedClass γ) =
        (Hurewicz.hurewiczIso F.toLink.farPoint).toLinearEquiv (abelianizedClass γ) from by
      rw [hurewiczHom_eq_toHomology]; rfl, LinearEquiv.symm_apply_apply]
    rfl
  have hincl : (coresInclusion σ).comp (g.exteriorHomeomorph : C(↥(F.toLink.sphereImage)ᶜ, _)) =
      g.exteriorMap := ContinuousMap.ext fun q => g.coe_exteriorHomeomorph q
  have hclass : singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z) =
      hurewiczHom x₀ (abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ)) := by
    have hback : singularHomologyMap 1 (g.exteriorHomeomorph : C(↥(F.toLink.sphereImage)ᶜ, _))
        (singularHomologyMap 1 h (cycleClass _ 0 z)) = cycleClass _ 0 z := by
      rw [← singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
        singularHomologyMap_id]
    rw [← hback, ← ha, ← singularHomologyMap_comp, hincl]
    induction γ using Quotient.inductionOn with
    | h p => exact singularHomologyMap_loopCycleClass g.exteriorMap p
  rw [hlk, hclass]
  refine e.injective ?_
  rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  exact (congrArg (hurewiczHom x₀) (hφγ γ)).symm

end Canon.SpatialFramedLink

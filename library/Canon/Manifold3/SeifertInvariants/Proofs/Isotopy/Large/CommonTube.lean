/-
Two fibrations with a common regular tube are isotopic.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.BaseArcs
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.PositionFrames
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.LevelPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.SolidTorus
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.SolidTorusRigidity
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityCommonFibre
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityExterior

/-!
# Fibrations with a common tube

Outside a common regular tube a fibration whose symbol is not excluded is unique up to isotopy.
Only the outside of the tube matters: the complement of the core is irreducible and the fibre on
the edge is injective on its group, also when the manifold is reducible or the fibre has finite
order.  So this serves small bases as well as large ones.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_isCommonTube`
* `Manifold3.SeifertIsotopy.isotopicTo_of_isotopic_core`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {S S' : SeifertFibration M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- The core of a tube of a regular fibre is that fibre. -/
theorem range_core_eq_fibre {φ : ℂ × Circle → M} {p : ℤ} (hφ : S.IsTube p 1 φ) :
    range (fun z => φ (0, z)) = S.fibreMk ⁻¹' {S.fibreMk (φ (0, 1))} := by
  ext x
  rw [mem_preimage, mem_singleton_iff, S.fibreMk_eq_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact S.fibres.symm ((hφ.rel_iff _ _).2 ⟨z, congrArg φ (by simp [tubeAct])⟩)
  · intro h
    obtain ⟨θ, hθ⟩ := (hφ.rel_iff _ _).1 (S.fibres.symm h)
    exact ⟨θ, (hθ.trans (congrArg φ (by simp [tubeAct]))).symm⟩

/-- **Fibrations with a common tube are isotopic**, if the symbol of one is not excluded. -/
theorem isotopicTo_of_isCommonTube {o : Manifold.Orientation (𝓡 3) M} {J : SeifertSymbol}
    (hS : S.HasInvariants o J) (he : ¬J.IsIsotopyExcluded)
    {T : S.FibredTube} {T' : S'.FibredTube} (hc : IsCommonTube T T') : S.IsotopicTo S' := by
  obtain ⟨φ, hφ, hφ', hT⟩ := hc.extend
  obtain ⟨A, hA⟩ := exists_radialSystem (T := T') (hc.p_eq ▸ hφ')
    fun a => hc.toFun_eq ▸ hT a
  obtain ⟨B, hB, hd⟩ := exists_radialSystem_disjoint hc hφ hT A
  let C : Set M := S.fibreMk ⁻¹' {S.fibreMk (φ (0, 1))}ᶜ
  have hC : (range fun z => φ (0, z))ᶜ = C := by rw [range_core_eq_fibre hφ]; rfl
  have hirr : Manifold3.IsIrreducible ↥(range fun z => φ (0, z))ᶜ := by
    rw [hC]
    exact SeifertFibration.isIrreducible_compl_fibre hS he _
  have hloop : Injective (FundamentalGroup.map (rimLoop hφ.isOpenEmbedding T.p) 1) := by
    let γ : C(Circle, C) := ⟨fun z => ⟨(rimLoop hφ.isOpenEmbedding T.p z : M), hC.subset
      (rimLoop hφ.isOpenEmbedding T.p z).2⟩,
      (continuous_subtype_val.comp (rimLoop hφ.isOpenEmbedding T.p).continuous).subtype_mk _⟩
    have hγ : Injective (FundamentalGroup.map γ 1) :=
      SeifertFibration.injective_map_compl_fibre hS _ γ
        (fun z w h => (radialPoint_inj one_pos one_pos
          (hφ.isOpenEmbedding.injective (congrArg Subtype.val h))).2.2)
        (hφ.mem_regularPart _)
        fun θ => (hφ.rel_iff _ _).2 ⟨θ, congrArg φ (by simp [tubeAct, radialPoint])⟩
    let i : C(↥(range fun z => φ (0, z))ᶜ, C) :=
      ⟨inclusion hC.subset, continuous_inclusion hC.subset⟩
    exact Canon.fundamentalGroup_map_injective_of_comp (g := i) hγ
  obtain ⟨h, hh, hpos⟩ := exists_isEssentialPosition o hc hφ hφ' hT hirr hloop A B hA hB hd
  obtain ⟨h', hh', hlev⟩ := exists_isLevelPosition hc A B h hh hpos
  exact (isotopicTo_of_isLevelPosition (fun V ι _ c h₁ h₂ h₃ => exists_verticalAnnuli V ι c h₁ h₂ h₃)
    (fun W S₁ h => exists_isIsotopicToIdRel_rel_iff_of_boundary W S₁ h) hc A B hh' hlev).symm

/-- **Fibrations with one fibre after an isotopy are isotopic**, if the symbol of one is not
excluded. -/
theorem isotopicTo_of_isotopic_core {o : Manifold.Orientation (𝓡 3) M} {J : SeifertSymbol}
    (hS : S.HasInvariants o J) (he : ¬J.IsIsotopyExcluded) (V : S.FibredTube)
    (V' : S'.FibredTube) {h : M ≃ₜ M} (hh : Homeomorph.IsotopicThrough ⊤ h 1)
    (him : h '' V.core = V'.core) : S.IsotopicTo S' :=
  isotopicTo_of_image_core hS he (fun hc => (isotopicTo_of_isCommonTube hS he hc).symm) V V' hh him

end Manifold3.SeifertIsotopy

import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Fibre.Layer
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Fibre.LayerLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.StructureSheaf
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# A layer on a chart which is a product

Let `j : U × B → P` be an open immersion with `U` of dimension `n₁`. The functions of dimension
`n₁ + n₂` restrict to `O_{n₁} ⊠ O_{n₂}`. So when a module `T` restricts to `F ⊠ G`, over a product
`C × D` in the chart the parities of the two factors add, and a class of `T` of the least degree
which does not vanish on the chart reaches the classes with supports there when the generators of
the lines of the factors do. This applies to twisted products on the charts of slice data.

## Main results

* `SatakeTheory.nonempty_restrict_structureModuleOfDim_iso`: `j^* O_n = O_{n₁} ⊠ O_{n₂}`.
* `SatakeTheory.subsingleton_ext_chartLayer`: parities add over a layer of a chart.
* `SatakeTheory.reaches_chartLayer`: a class of least degree reaches over a layer of a chart.
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Abelian DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake SheafOfModules

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt smooth_prod

variable {k : Type u} [Field k] {U B P : Over (Spec (CommRingCat.of k))}
  [Smooth U.hom] [Smooth B.hom] [Smooth P.hom] (j : U ⨯ B ⟶ P) [IsOpenImmersion j.left]
  {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) (hU : dimensionLocus U n₁ = ⊤)

include hn hU in
/-- On an embedded product with first factor of pure dimension the parts of constant dimension
are those of the second factor. -/
theorem preimage_dimensionLocus_product :
    j.left ⁻¹' (dimensionLocus P n : Set P.left) =
      (prod.fst : U ⨯ B ⟶ U).left ⁻¹' dimensionLocus U n₁ ∩
        (prod.snd : U ⨯ B ⟶ B).left ⁻¹' dimensionLocus B n₂ := by
  ext z
  have h₁ : (prod.fst : U ⨯ B ⟶ U).left z ∈ dimensionLocus U n₁ := hU ▸ trivial
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := B) ((prod.snd : U ⨯ B ⟶ B).left z)
  obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := P) (j.left z)
  have hu : m' = n₁ + m :=
    dimensionLocus_unique (preimage_dimensionLocus_le j m' hm') (mem_dimensionLocus_prod h₁ hm)
  refine ⟨fun h => ⟨h₁, ?_⟩, fun h => ?_⟩
  · obtain rfl : m = n₂ := by have := dimensionLocus_unique h hm'; omega
    exact hm
  · obtain rfl : m' = n := by have := dimensionLocus_unique h.2 hm; omega
    exact hm'

variable [CharZero k]

include hn hU in
/-- **The functions of one dimension on an embedded product.** -/
theorem nonempty_restrict_structureModuleOfDim_iso :
    Nonempty ((restrictDModules j).obj (structureModuleOfDim P n) ≅
      ((externalProduct U B).obj (structureModuleOfDim U n₁)).obj
        (structureModuleOfDim B n₂)) := by
  obtain ⟨e⟩ := nonempty_restrict_structureModule_externalProduct_iso j
  let hW := (dimensionLocus P n).isOpen.isLocallyClosed
  let hW' := hW.preimage j.left.continuous
  obtain ⟨b⟩ := nonempty_boxExtendByZeroIso (dimensionLocus U n₁).isOpen.isLocallyClosed
    (dimensionLocus B n₂).isOpen.isLocallyClosed hW' (preimage_dimensionLocus_product j hn hU)
  exact ⟨(restrictDModules j).mapIso (extendByZeroOpenIso _ (structureModule P)) ≪≫
    (restrictExtendByZeroIso j hW hW' rfl).app _ ≪≫
    (zeroExtension hW').mapIso e ≪≫
    b.symm.app (structureModule U, structureModule B) ≪≫
    ((externalProduct U B).mapIso (extendByZeroOpenIso _ (structureModule U)).symm).app _ ≪≫
    ((externalProduct U B).obj _).mapIso (extendByZeroOpenIso _ (structureModule B)).symm⟩

variable [QuasiCompact U.hom] [QuasiCompact B.hom] [IsSeparated U.hom] [IsSeparated B.hom]
  {F : SheafOfModules.{u} (differentialOperatorSheaf U)} (hF : IsCoherentDModule F)
  {G : SheafOfModules.{u} (differentialOperatorSheaf B)} (hG : IsCoherentDModule G)
  {T : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (θT : (restrictDModules j).obj T ≅ ((externalProduct U B).obj F).obj G)
  {C : Set U.left} (hC : IsLocallyClosed C) {D : Set B.left} (hD : IsLocallyClosed D)
  {Z : Set P.left} (hZ : IsLocallyClosed Z) (hrange : Z ⊆ Set.range j.left)
  (hjZ : j.left ⁻¹' Z = (prod.fst : U ⨯ B ⟶ U).left ⁻¹' C ∩ (prod.snd : U ⨯ B ⟶ B).left ⁻¹' D)

include hn hU hF hG θT hrange hjZ in
/-- **Parities add over a layer of a chart which is a product.** -/
theorem subsingleton_ext_chartLayer {e₁ e₂ : ℕ}
    (h₁ : ∀ q, Odd (q + e₁) →
      Subsingleton (Ext ((zeroExtension hC).obj F) (structureModuleOfDim U n₁) q))
    (h₂ : ∀ q, Odd (q + e₂) →
      Subsingleton (Ext ((zeroExtension hD).obj G) (structureModuleOfDim B n₂) q))
    {q : ℕ} (hodd : Odd (q + (e₁ + e₂))) :
    Subsingleton (Ext ((zeroExtension hZ).obj T) (structureModuleOfDim P n) q) := by
  obtain ⟨θY⟩ := nonempty_restrict_structureModuleOfDim_iso j hn hU
  exact subsingleton_ext_layer j hC hD hZ hrange hjZ θT θY
    (isHolonomicDModule_structureModuleOfDim n₁).isQuasicoherent
    (isHolonomicDModule_structureModuleOfDim n₂).isQuasicoherent hF hG h₁ h₂ hodd

include hn hU hF hG θT hrange hjZ in
/-- **A class of the least degree which does not vanish on a chart reaches over a layer of it**
when the generators of the lines of the two factors do. -/
theorem reaches_chartLayer {i i' p : ℕ} (hp : i + i' = p)
    {α : Ext (structureModuleOfDim U n₁) F i} {β : Ext (structureModuleOfDim B n₂) G i'}
    (hα : ∀ a, ∃ c : k, c • α = a) (hβ : ∀ b, ∃ c : k, c • β = b)
    (hα₀ : ∀ q < i, Subsingleton (Ext (structureModuleOfDim U n₁) F q))
    (hβ₀ : ∀ q < i', Subsingleton (Ext (structureModuleOfDim B n₂) G q))
    (hαr : Reaches hC α (structureModuleOfDim U n₁))
    (hβr : Reaches hD β (structureModuleOfDim B n₂))
    (hαs : ∀ q < i, Subsingleton
      (Ext ((zeroExtension hC).obj (structureModuleOfDim U n₁)) (structureModuleOfDim U n₁) q))
    (hβs : ∀ q < i', Subsingleton
      (Ext ((zeroExtension hD).obj (structureModuleOfDim B n₂)) (structureModuleOfDim B n₂) q))
    (v : Ext (structureModuleOfDim P n) T p)
    (hv : v.mapExactFunctor (restrictDModules j) ≠ 0) :
    Reaches hZ v (structureModuleOfDim P n) := by
  obtain ⟨θY⟩ := nonempty_restrict_structureModuleOfDim_iso j hn hU
  have hO₁ := isHolonomicDModule_structureModuleOfDim (X := U) n₁
  have hO₂ := isHolonomicDModule_structureModuleOfDim (X := B) n₂
  obtain ⟨θ, hθ⟩ := exists_iso_pairing_of_line hO₁.isCoherent hO₂.isCoherent
    hF.isQuasicoherent hG.isQuasicoherent j θY θT hp hα₀ hβ₀ hα hβ hv
  exact fun q r hqr => surjective_restrictedClass_layer j hC hD hZ hrange hjZ
    θ θY θY hO₁.isQuasicoherent hO₂.isQuasicoherent hO₁.isCoherent hO₂.isCoherent hp hθ hαr hαs hβr
        hβs hqr

end SatakePackage.SatakeTheory

end

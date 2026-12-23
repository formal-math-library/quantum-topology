import Canon.Lemmas.Algebra.Homology.KFlatLocal
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.FlatPullback
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.QuasiIso

/-!
# Inverse images of K-flat complexes of quasi-coherent sheaves

On an affine open of the source lying over an affine open of the target, the sections of the
inverse image of a complex with quasi-coherent terms are the base change of its sections. As
K-flatness is local, inverse images of K-flat complexes of quasi-coherent sheaves are such, and
inverse image preserves quasi-isomorphisms between them.

## Main results

* `Scheme.Modules.nonempty_sectionsExtendIso`: sections as an extension of scalars;
* `Scheme.isKFlat_sections_of_basicOpens`: K-flatness of sections is local;
* `Scheme.isKFlatQuasicoherent_pullback`, `Scheme.quasiIso_pullback`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {X Y : Scheme.{u}}

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme

section Comparison

variable (F : Y.Modules ⥤ X.Modules) {U : Y.Opens} {V : X.Opens} {φ : Γ(Y, U) →+* Γ(X, V)}
  (u : ∀ M : Y.Modules, Γ(M, U) →+ Γ(F.obj M, V))
  (hsmul : ∀ M r x, u M (r • x) = φ r • u M x)
  (hnat : ∀ {M N : Y.Modules} (a : M ⟶ N) x, u N (a.app U x) = (F.map a).app V (u M x))

/-- A natural semilinear map on sections, as a transformation to restricted sections. -/
def sectionsSemilinearNatTrans :
    openModuleSections U ⟶ (F ⋙ openModuleSections V) ⋙ ModuleCat.restrictScalars φ where
  app M := ModuleCat.ofHom (X := (openModuleSections U).obj M)
    (Y := (ModuleCat.restrictScalars φ).obj ((openModuleSections V).obj (F.obj M)))
    { toFun := fun x ↦ u M x
      map_add' := fun x y ↦ map_add (u M) x y
      map_smul' := fun r x ↦ hsmul M r x }
  naturality M N a := by
    ext x
    exact hnat a x

/-- The comparison from extended sections given by a natural semilinear map on sections. -/
def sectionsComparison :
    openModuleSections U ⋙ ModuleCat.extendScalars φ ⟶ F ⋙ openModuleSections V :=
  Functor.whiskerRight (sectionsSemilinearNatTrans F u hsmul hnat) (ModuleCat.extendScalars φ) ≫
    Functor.whiskerLeft (F ⋙ openModuleSections V) (ModuleCat.extendRestrictScalarsAdj φ).counit

/-- The comparison is invertible at a module where the map is a base change. -/
theorem isIso_sectionsComparison_app {M : Y.Modules} (hM : φ.IsBaseChangeMap (u M)) :
    IsIso ((sectionsComparison F u hsmul hnat).app M) :=
  (ConcreteCategory.isIso_iff_bijective _).2 <|
    (ModuleCat.isBaseChangeMap_tmul φ ((openModuleSections U).obj M)).bijective_of_comp hM
      ((sectionsComparison F u hsmul hnat).app M).hom fun x ↦
      congr($(((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).apply_symm_apply
        ((sectionsSemilinearNatTrans F u hsmul hnat).app M)) x)

variable [F.Additive]

include u hsmul hnat in
/-- Where a natural semilinear map on sections is a base change in each degree, the complex of
sections is the extension of scalars. -/
theorem nonempty_sectionsExtendIso (K : CochainComplex Y.Modules ℤ)
    (hK : ∀ n, φ.IsBaseChangeMap (u (K.X n))) :
    Nonempty (CochainComplex.extend φ (sectionsComplex K U) ≅
      sectionsComplex ((F.mapHomologicalComplex _).obj K) V) := by
  let α := (NatTrans.mapHomologicalComplex (sectionsComparison F u hsmul hnat)
    (ComplexShape.up ℤ)).app K
  have (n : ℤ) : IsIso (α.f n) := isIso_sectionsComparison_app F u hsmul hnat (hK n)
  have : IsIso α := HomologicalComplex.Hom.isIso_of_components α
  exact ⟨asIso α⟩

include u hsmul hnat in
/-- Where a natural semilinear map on sections is a base change in each degree, a map with
quasi-isomorphic sections between K-flat complexes of sections keeps this property. -/
theorem quasiIso_moduleSections_map {K L : CochainComplex Y.Modules ℤ} (a : K ⟶ L)
    (hK : ∀ n, φ.IsBaseChangeMap (u (K.X n))) (hL : ∀ n, φ.IsBaseChangeMap (u (L.X n)))
    (hK' : (sectionsComplex K U).IsKFlat) (hL' : (sectionsComplex L U).IsKFlat)
    [QuasiIso (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map a)] :
    QuasiIso (((openModuleSections V).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a)) := by
  let α := NatTrans.mapHomologicalComplex (sectionsComparison F u hsmul hnat) (ComplexShape.up ℤ)
  have (M : CochainComplex Y.Modules ℤ) (hM : ∀ n, φ.IsBaseChangeMap (u (M.X n))) :
      IsIso (α.app M) := by
    have (n : ℤ) : IsIso ((α.app M).f n) :=
      isIso_sectionsComparison_app F u hsmul hnat (hM n)
    exact HomologicalComplex.Hom.isIso_of_components (α.app M)
  have h₁ := this K hK
  have h₂ := this L hL
  have := hK'.quasiIso_extendScalars φ hL'
    (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map a)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (asIso (α.app K)) (asIso (α.app L)) (α.naturality a).symm)).1 this

end Comparison

end Scheme.Modules

namespace Scheme

open _root_.AlgebraicGeometry.Scheme

/-- Sections over an affine open form a K-flat complex if they do over basic opens covering it. -/
theorem isKFlat_sections_of_basicOpens (K : CochainComplex X.Modules ℤ)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)) {V : X.Opens}
    (hV : IsAffineOpen V) (s : Set Γ(X, V)) (hs : Ideal.span s = ⊤)
    (h : ∀ g ∈ s, (sectionsComplex K (X.basicOpen g)).IsKFlat) :
    (sectionsComplex K V).IsKFlat := by
  refine CochainComplex.IsKFlat.of_forall_away (fun g : s ↦ Γ(X, X.basicOpen g.1))
    (fun g ↦ (X.presheaf.map (homOfLE (X.basicOpen_le g.1)).op).hom) (fun g ↦ g.1)
    (fun g ↦ hV.isLocalization_basicOpen g.1) (by rwa [Subtype.range_coe]) fun g ↦ ?_
  obtain ⟨e⟩ := Modules.nonempty_sectionsExtendIso (𝟭 X.Modules)
    (fun M ↦ (M.presheaf.map (homOfLE (X.basicOpen_le g.1)).op).hom)
    (fun M r x ↦ M.map_smul (homOfLE (X.basicOpen_le g.1)) r x)
    (fun a x ↦ res_app a (X.basicOpen_le g.1) x) K
    fun n ↦ have : (K.X n).IsQuasicoherent := hK n;
      isBaseChangeMap_res _ hV (hV.basicOpen g.1) (X.basicOpen_le g.1)
  exact (h g.1 g.2).of_iso e.symm

variable (f : X ⟶ Y)

instance : (Modules.pullback f).Additive := (pullbackPushforwardAdjunction f).left_adjoint_additive

/-- Every point of an affine open of the source has a basic open neighbourhood over an affine
open of the target. -/
theorem exists_basicOpen_le_preimage {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hx : x ∈ V) :
    ∃ g : Γ(X, V), x ∈ X.basicOpen g ∧
      ∃ U : Y.Opens, IsAffineOpen U ∧ X.basicOpen g ≤ f ⁻¹ᵁ U := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨g, hle, hxg⟩ := hV.exists_basicOpen_le ⟨x, (show x ∈ f ⁻¹ᵁ U from hxU)⟩ hx
  exact ⟨g, hxg, U, hU, hle⟩

/-- The inverse image of a K-flat complex of quasi-coherent sheaves is one. -/
theorem isKFlatQuasicoherent_pullback {K : CochainComplex Y.Modules ℤ}
    (hK : isKFlatQuasicoherent Y K) :
    isKFlatQuasicoherent X (((Modules.pullback f).mapHomologicalComplex _).obj K) := by
  refine ⟨fun n ↦ have : (K.X n).IsQuasicoherent := hK.1 n;
    isQuasicoherent_pullback_obj f (K.X n), fun V hV ↦ ?_⟩
  refine isKFlat_sections_of_basicOpens _ (fun n ↦ have : (K.X n).IsQuasicoherent := hK.1 n;
    isQuasicoherent_pullback_obj f (K.X n)) hV
    {g | ∃ U : Y.Opens, IsAffineOpen U ∧ X.basicOpen g ≤ f ⁻¹ᵁ U}
    (hV.self_le_iSup_basicOpen_iff.1 fun x hx ↦ ?_) fun g ⟨U, hU, hgU⟩ ↦ ?_
  · obtain ⟨g, hxg, hg⟩ := exists_basicOpen_le_preimage f hV hx
    exact Opens.mem_iSup.2 ⟨⟨g, hg⟩, hxg⟩
  · obtain ⟨e⟩ := Modules.nonempty_sectionsExtendIso (Modules.pullback f)
      (fun M ↦ pullbackSectionHom f M hgU)
      (fun M r x ↦ pullbackSection_smul M hgU r x)
      (fun a x ↦ (pullbackSection_naturality a hgU x).symm) K
      fun n ↦ have : (K.X n).IsQuasicoherent := hK.1 n;
        isBaseChangeMap_pullbackSection f _ hU (hV.basicOpen g) hgU
    exact ((hK.2 U hU).extendScalars _).of_iso e

/-- A quasi-isomorphism of complexes with quasi-coherent terms is one on sections over each affine
open. -/
theorem quasiIso_moduleSections {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n))
    [QuasiIso φ] {W : X.Opens} (hW : IsAffineOpen W) :
    QuasiIso (((openModuleSections W).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let ψ : liftQuasicoherent K hK ⟶ liftQuasicoherent L hL :=
    { f := fun n ↦ (qcProp X).homMk (φ.f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext (φ.comm i j) }
  have : QuasiIso (((qcProp X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) := ‹QuasiIso φ›
  have : QuasiIso ψ :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology ψ (qcProp X).ι).1 this
  have := preservesHomology_affineSections hW
  have : QuasiIso (((forget₂ (ModuleCat.{u} Γ(X, W)) Ab).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (((openModuleSections W).mapHomologicalComplex _).map φ)) :=
    (inferInstance : QuasiIso
      (((affineSections W).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ))
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{u} Γ(X, W)) Ab)).1 this

/-- Inverse image preserves quasi-isomorphisms of K-flat complexes of quasi-coherent sheaves. -/
theorem quasiIso_pullback {K L : CochainComplex Y.Modules ℤ} (hK : isKFlatQuasicoherent Y K)
    (hL : isKFlatQuasicoherent Y L) (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let F := (Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  have hqK := (isKFlatQuasicoherent_pullback f hK).1
  have hqL := (isKFlatQuasicoherent_pullback f hL).1
  let ψ : liftQuasicoherent (F.obj K) hqK ⟶ liftQuasicoherent (F.obj L) hqL :=
    { f := fun n ↦ (qcProp X).homMk ((F.map φ).f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext ((F.map φ).comm i j) }
  have : QuasiIso ψ := by
    refine quasiIso_of_affineSections (fun U : Y.affineOpens ↦ f ⁻¹ᵁ U.1)
      (by rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]) ψ ?_
    rintro W hW ⟨⟨U, hU⟩, hWU⟩
    have := quasiIso_moduleSections φ hK.1 hL.1 hU
    have := Modules.quasiIso_moduleSections_map (Modules.pullback f)
      (fun M ↦ pullbackSectionHom f M hWU)
      (fun M r x ↦ pullbackSection_smul M hWU r x)
      (fun a x ↦ (pullbackSection_naturality a hWU x).symm) φ
      (fun n ↦ have : (K.X n).IsQuasicoherent := hK.1 n;
        isBaseChangeMap_pullbackSection f _ hU hW hWU)
      (fun n ↦ have : (L.X n).IsQuasicoherent := hL.1 n;
        isBaseChangeMap_pullbackSection f _ hU hW hWU) (hK.2 U hU) (hL.2 U hU)
    exact (inferInstance : QuasiIso (((forget₂ (ModuleCat.{u} Γ(X, W)) Ab).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (((openModuleSections W).mapHomologicalComplex _).map (F.map φ))))
  exact (inferInstance :
    QuasiIso (((qcProp X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ))

end Scheme

end SatakeTheory.RankOne.AlgebraicGeometry

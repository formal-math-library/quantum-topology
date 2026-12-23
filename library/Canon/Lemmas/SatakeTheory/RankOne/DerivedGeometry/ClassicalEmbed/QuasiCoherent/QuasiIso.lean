import Canon.Lemmas.Algebra.Homology.KFlatTotal
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ComplexResolution
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnKFlat
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.KFlat

/-!
# Quasi-isomorphisms of complexes of quasi-coherent sheaves, tested on affine opens

A map of complexes with quasi-coherent terms is a quasi-isomorphism if it is one on sections over
every affine open.  On a separated scheme the direct image from an affine open of the sheaves of
complexes of modules preserves quasi-isomorphisms, and finite totalisations of K-flat complexes
of quasi-coherent sheaves are K-flat.

## Main results

* `AlgebraicGeometry.Scheme.quasiIso_of_moduleSections`;
* `AlgebraicGeometry.IsAffineOpen.quasiIso_moduleOn`;
* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_total`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {X : Scheme.{u}}

/-- A complex with quasi-coherent terms, as a complex in the category of quasi-coherent
modules. -/
def Scheme.liftQuasicoherent (K : CochainComplex X.Modules ℤ)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)) :
    CochainComplex (qcProp X).FullSubcategory ℤ where
  X n := ⟨K.X n, hK n⟩
  d i j := (qcProp X).homMk (K.d i j)
  shape i j h := InducedCategory.hom_ext (K.shape i j h)
  d_comp_d' i j k _ _ := InducedCategory.hom_ext (K.d_comp_d i j k)

/-- A map of complexes with quasi-coherent terms is a quasi-isomorphism if it is one on sections
over the affine opens inside the members of an open cover. -/
theorem Scheme.quasiIso_of_moduleSections_of_cover {κ : Type*} (U : κ → X.Opens)
    (hU : ⨆ i, U i = ⊤) {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n))
    (h : ∀ W, IsAffineOpen W → (∃ i, W ≤ U i) →
      QuasiIso (((openModuleSections W).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) :
    QuasiIso φ := by
  let ψ : liftQuasicoherent K hK ⟶ liftQuasicoherent L hL :=
    { f := fun n ↦ (qcProp X).homMk (φ.f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext (φ.comm i j) }
  have : QuasiIso ψ := by
    refine quasiIso_of_affineSections U hU ψ fun W hW hi ↦ ?_
    have := h W hW hi
    exact (inferInstance : QuasiIso (((forget₂ (ModuleCat.{u} Γ(X, W)) Ab).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (((openModuleSections W).mapHomologicalComplex _).map φ)))
  exact (inferInstance :
    QuasiIso (((qcProp X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ))

/-- A map of complexes with quasi-coherent terms is a quasi-isomorphism if it is one on sections
over every affine open. -/
theorem Scheme.quasiIso_of_moduleSections {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n))
    (h : ∀ W, IsAffineOpen W →
      QuasiIso (((openModuleSections W).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) :
    QuasiIso φ :=
  quasiIso_of_moduleSections_of_cover (fun W : X.affineOpens ↦ W.1) (iSup_affineOpens_eq_top X) φ
    hK hL fun W hW _ ↦ h W hW

/-- The ring map to the functions on an affine open of a spectrum is flat. -/
lemma flat_specToOpen {R : CommRingCat.{u}} {U : (Spec R).Opens} (hU : IsAffineOpen U) :
    (specToOpen U).hom.Flat := by
  rw [CommRingCat.hom_comp]
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv))
    (Scheme.flat_presheaf_map (isAffineOpen_top (Spec R)) hU le_top)

variable {W V : X.Opens} (hW : IsAffineOpen W)

/-- Isomorphic functors turn the same maps of complexes into quasi-isomorphisms. -/
private theorem quasiIso_map_of_iso {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [CategoryWithHomology D] {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : QuasiIso ((F.mapHomologicalComplex _).map f)) :
    QuasiIso ((G.mapHomologicalComplex _).map f) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk ((NatIso.mapHomologicalComplex e _).app K)
    ((NatIso.mapHomologicalComplex e _).app L)
    ((NatIso.mapHomologicalComplex e _).hom.naturality f).symm)).1 h

/-- On a separated scheme, the functor of modules of modules on an affine open preserves
quasi-isomorphisms, on sections over affine opens. -/
theorem IsAffineOpen.quasiIso_sections_moduleOn [X.IsSeparated]
    {K L : CochainComplex (ModuleCat.{u} Γ(X, W)) ℤ} (f : K ⟶ L) [QuasiIso f]
    (hV : IsAffineOpen V) :
    QuasiIso (((hW.moduleOn ⋙ openModuleSections V).mapHomologicalComplex _).map f) := by
  let F := ModuleCat.restrictScalars.{u} (hW.fromSpec.app V).hom
  let E := ModuleCat.extendScalars.{u, u, u} (hW.chartRing V).hom
  have : PreservesFiniteLimits E :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (flat_specToOpen (hW.isAffineOpen_fromSpec_preimage hV))
  have : PreservesColimitsOfSize.{u, u} E :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (hW.chartRing V).hom).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits E := PreservesColimitsOfSize.preservesFiniteColimits E
  have : E.PreservesHomology := inferInstance
  have : QuasiIso (((E ⋙ F).mapHomologicalComplex (.up ℤ)).map f) :=
    inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
      ((E.mapHomologicalComplex (.up ℤ)).map f)))
  exact quasiIso_map_of_iso (hW.moduleOnSectionsIso hV) f this

/-- On a separated scheme, the functor of modules of modules on an affine open preserves
quasi-isomorphisms. -/
theorem IsAffineOpen.quasiIso_moduleOn [X.IsSeparated]
    {K L : CochainComplex (ModuleCat.{u} Γ(X, W)) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((hW.moduleOn.mapHomologicalComplex _).map f) :=
  Scheme.quasiIso_of_moduleSections _ (fun n ↦ hW.isQuasicoherent_moduleOn (K.X n))
    (fun n ↦ hW.isQuasicoherent_moduleOn (L.X n)) fun _ hV ↦ hW.quasiIso_sections_moduleOn f hV

/-- The total alternating complex of a finite system of K-flat complexes of quasi-coherent
sheaves is one. -/
theorem Scheme.isKFlatQuasicoherent_total {ι : Type u} [LinearOrder ι] [Fintype ι]
    {U : Finset (Finset ι)} (hU : AlternatingCech.IsUpperFamily U)
    (G : Finset ι ⥤ CochainComplex X.Modules ℤ)
    (hG : ∀ s ∈ U, Scheme.isKFlatQuasicoherent X (G.obj s)) :
    Scheme.isKFlatQuasicoherent X ((AlternatingCech.totalFunctor hU).obj G) := by
  refine ⟨fun n ↦ ?_, fun V hV ↦ ?_⟩
  · have (s : U) : ((G.obj s.1).X (n + 1 - (s.1.card : ℤ))).IsQuasicoherent := (hG s.1 s.2).1 _
    exact isQuasicoherent_pi fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))
  · exact (AlternatingCech.isKFlat_total hU
      (G ⋙ (openModuleSections V).mapHomologicalComplex (ComplexShape.up ℤ))
      fun s hs ↦ (hG s hs).2 V hV).of_iso (AlternatingCech.mapTotalIso (openModuleSections V) hU
        G).symm

end SatakeTheory.RankOne.AlgebraicGeometry

import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.DerivedPullback

/-!
# Derived pullback and pushforward of infinity-categories of quasi-coherent complexes

Localisations of K-flat complexes of quasi-coherent sheaves at the quasi-isomorphisms are
localisations of all complexes of quasi-coherent sheaves, through the K-flat replacement.  For a
morphism of quasi-compact separated schemes the map induced by the inverse image has a right
adjoint, which sends a complex to the direct image of its Čech resolution.

## Main definitions and results

* `AlgebraicGeometry.Scheme.kFlatPullback`: inverse image of K-flat complexes.
* `AlgebraicGeometry.Scheme.Modules.toKFlat`, `AlgebraicGeometry.Scheme.Modules.ofKFlat`.
* `AlgebraicGeometry.Scheme.Modules.isLocalizationAt_nerveMap_toKFlat`: the comparison.
* `AlgebraicGeometry.Scheme.Modules.exists_derivedAdjunction`: the adjunction.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits TopologicalSpace Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- The inverse image of K-flat complexes of quasi-coherent sheaves. -/
def kFlatPullback (f : X ⟶ Y) :
    (isKFlatQuasicoherent Y).FullSubcategory ⥤ (isKFlatQuasicoherent X).FullSubcategory :=
  (isKFlatQuasicoherent X).lift
    ((isKFlatQuasicoherent Y).ι ⋙ (Modules.pullback f).mapHomologicalComplex (.up ℤ))
    fun K ↦ isKFlatQuasicoherent_pullback f K.property

variable (X) in
/-- The quasi-isomorphisms of K-flat complexes of quasi-coherent sheaves. -/
abbrev kFlatQuasiIso : MorphismProperty (isKFlatQuasicoherent X).FullSubcategory :=
  (HomologicalComplex.quasiIso X.Modules (.up ℤ)).inverseImage (isKFlatQuasicoherent X).ι

namespace Modules

open _root_.AlgebraicGeometry.Scheme.Modules

variable [X.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens}
  (hU : ∀ i, IsAffineOpen (U i))

variable (X) in
/-- A K-flat complex of quasi-coherent sheaves as a complex of quasi-coherent modules. -/
def ofKFlat : (isKFlatQuasicoherent X).FullSubcategory ⥤
    CochainComplex (qcProp X).FullSubcategory ℤ :=
  (qcKFlatEquivalence X).inverse ⋙ (qcKFlat X).ι

/-- The K-flat replacement of a complex of quasi-coherent modules. -/
def toKFlat : CochainComplex (qcProp X).FullSubcategory ℤ ⥤
    (isKFlatQuasicoherent X).FullSubcategory :=
  (qcKFlat X).lift (kFlatReplacement hU) (qcKFlat_kFlatReplacement hU) ⋙
    (qcKFlatEquivalence X).functor

omit [LinearOrder ι] [Fintype ι] [X.IsSeparated] in
/-- A map of K-flat complexes is a quasi-isomorphism when it is one of quasi-coherent complexes. -/
theorem kFlatQuasiIso_of_quasiIso {K L : (qcKFlat X).FullSubcategory} (φ : K ⟶ L)
    (h : QuasiIso φ.hom) : kFlatQuasiIso X ((qcKFlatEquivalence X).functor.map φ) :=
  (quasiIso_qc_iff φ.hom).1 h

/-- A localisation of K-flat complexes at the quasi-isomorphisms, after K-flat replacement, is a
localisation of all complexes of quasi-coherent modules. -/
theorem isLocalizationAt_nerveMap_toKFlat (hcov : ⨆ i, U i = ⊤) {D : SSet.{u + 1}}
    [Quasicategory D] {loc : nerve (isKFlatQuasicoherent X).FullSubcategory ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) loc) :
    IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)))
      (nerveMap (toKFlat hU) ≫ loc) :=
  isLocalizationAt_nerveMap_lift_comp (qcKFlatEquivalence X) (qcKFlat_kFlatReplacement hU)
    (qcKFlat_sectionsReplacement hU) (toSectionsReplacement hU) (kFlatReplacementToSections hU)
    (T := HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ))
    (fun _ _ φ hφ ↦ have : QuasiIso φ := hφ; quasiIso_map_kFlatReplacement hU hcov φ)
    (fun _ _ φ hφ ↦ kFlatQuasiIso_of_quasiIso φ hφ)
    (fun _ _ φ hφ ↦ (quasiIso_qc_iff ((qcKFlatEquivalence X).inverse.map φ).hom).2 hφ)
    (quasiIso_toSectionsReplacement hU hcov) (quasiIso_kFlatReplacementToSections hU) hloc

/-- A K-flat complex is equivalent to its K-flat replacement in any localisation. -/
theorem kFlat_roundTrip (hcov : ⨆ i, U i = ⊤) {D : SSet.QCat.{u + 1}}
    {loc : nerveQCat (isKFlatQuasicoherent X).FullSubcategory ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) loc.hom) :
    AreNaturallyEquivalent loc.hom (nerveMap (ofKFlat X) ≫ nerveMap (toKFlat hU) ≫ loc.hom) :=
  have := D.property
  areNaturallyEquivalent_replacement (qcKFlatEquivalence X) (qcKFlat_kFlatReplacement hU)
    (qcKFlat_sectionsReplacement hU) (toSectionsReplacement hU) (kFlatReplacementToSections hU)
    (T := HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ))
    (fun _ _ φ hφ ↦ kFlatQuasiIso_of_quasiIso φ hφ)
    (quasiIso_toSectionsReplacement hU hcov) (quasiIso_kFlatReplacementToSections hU) hloc

/-- A restriction of the left adjoint made by a replacement, on abstract categories. -/
theorem areNaturallyEquivalent_of_restrict_replacement {A B A₀ B₀ : Type (u + 1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} A₀] [Category.{u} B₀]
    {DA DB : SSet.{u + 1}} [Quasicategory DA] [Quasicategory DB] {iA : nerve A ⟶ DA}
    {iB : nerve B ⟶ DB} {locA : nerve A₀ ⟶ DA} {locB : nerve B₀ ⟶ DB} {L : DA ⟶ DB}
    {R M : A ⥤ A} (τ : R ⟶ M) (l : A ⥤ B)
    (hL : AreNaturallyEquivalent (iA ≫ L) (nerveMap (R ⋙ l) ≫ iB))
    (sA : A₀ ⥤ A) (hA : AreNaturallyEquivalent locA (nerveMap sA ≫ iA))
    (sB : B₀ ⥤ B) (hB : AreNaturallyEquivalent locB (nerveMap sB ≫ iB))
    {S : MorphismProperty B} (hiB : IsLocalizationAt (nerveEdges S) iB)
    (P : A₀ ⥤ B₀) (θ' : P ⋙ sB ⟶ (sA ⋙ M) ⋙ l)
    (hθ : ∀ a, S (l.map (τ.app (sA.obj a)))) (hθ' : ∀ a, S (θ'.app a)) :
    AreNaturallyEquivalent (locA ≫ L) (nerveMap P ≫ locB) :=
  areNaturallyEquivalent_of_restrict hL sA hA sB hB hiB P
    (Functor.whiskerRight (Functor.whiskerLeft sA τ) l) θ' hθ hθ'

/-- A transformation from the identity, between composites. -/
def whiskerFromId {A C D : Type*} [Category* A] [Category* C] [Category* D] (F : A ⥤ C) {S : C ⥤ C}
    (τ : 𝟭 C ⟶ S) (P : C ⥤ D) : F ⋙ P ⟶ (F ⋙ S) ⋙ P where
  app K := P.map (τ.app (F.obj K))
  naturality _ _ φ := (P.map_comp _ _).symm.trans
    ((congrArg P.map (τ.naturality (F.map φ))).trans (P.map_comp _ _))

omit [X.IsSeparated] in
/-- Inverse image preserves quasi-isomorphisms between K-flat replacements. -/
lemma quasiIso_qcPullback_app (f : X ⟶ Y)
    {R S : CochainComplex (qcProp Y).FullSubcategory ℤ ⥤
      CochainComplex (qcProp Y).FullSubcategory ℤ}
    (τ : R ⟶ S) (K : CochainComplex (qcProp Y).FullSubcategory ℤ) (hR : qcKFlat Y (R.obj K))
    (hS : qcKFlat Y (S.obj K)) (h : QuasiIso (τ.app K)) :
    QuasiIso (((qcPullback f).mapHomologicalComplex (.up ℤ)).map (τ.app K)) :=
  quasiIso_qcPullback_map f (τ.app K) hR hS

section Adjunction

variable [Y.IsSeparated] {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = ⊤) (hUcov : ⨆ i, U i = ⊤)
  (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] {ι' : Type} [LinearOrder ι'] [Fintype ι']
  (U' : ι' → X.Opens) [∀ s : Finset ι', QuasiCompact (s.inf U').ι]
  (hUf : ∀ s : Finset ι', s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U' ⊓ f ⁻¹ᵁ W))
  (hU'cov : ⨆ i, U' i = ⊤)

/-- The inverse image of a K-flat complex maps to that of the Čech complex of its sections. -/
def pullbackSectionsTrans : kFlatPullback f ⋙ ofKFlat X ⟶
    (ofKFlat Y ⋙ sectionsReplacement hV) ⋙ (qcPullback f).mapHomologicalComplex (.up ℤ) :=
  whiskerFromId (ofKFlat Y) (toSectionsReplacement hV)
    ((qcPullback f).mapHomologicalComplex (.up ℤ))

include hVcov hUcov hUf hU'cov in
/-- **The derived adjunction.**  On localisations of K-flat complexes of quasi-coherent sheaves
the map induced by the inverse image is left adjoint to the map induced by the direct image of
the Čech resolution. -/
theorem exists_derivedAdjunction {DX DY : SSet.QCat.{u + 1}}
    {locX : nerveQCat (isKFlatQuasicoherent X).FullSubcategory ⟶ DX}
    {locY : nerveQCat (isKFlatQuasicoherent Y).FullSubcategory ⟶ DY}
    (hlocX : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) locX.hom)
    (hlocY : IsLocalizationAt (nerveEdges (kFlatQuasiIso Y)) locY.hom) :
    ∃ (L : DY ⟶ DX) (R : DX ⟶ DY),
      AreNaturallyEquivalent (locY.hom ≫ L.hom) (nerveMap (kFlatPullback f) ≫ locX.hom) ∧
      AreNaturallyEquivalent ((nerveMap (toKFlat hU) ≫ locX.hom) ≫ R.hom)
        (nerveMap (cechFunctor U' ⋙ (qcPushforward f).mapHomologicalComplex (.up ℤ)) ≫
          nerveMap (toKFlat hV) ≫ locY.hom) ∧
      Nonempty (InfinityCat.Adjunction L R) := by
  have := DX.property
  have := DY.property
  let WX := HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)
  let WY := HomologicalComplex.quasiIso (qcProp Y).FullSubcategory (.up ℤ)
  let lf := (qcPullback f).mapHomologicalComplex (.up ℤ)
  let rf := (qcPushforward f).mapHomologicalComplex (.up ℤ)
  let iX : nerveQCat (CochainComplex (qcProp X).FullSubcategory ℤ) ⟶ DX :=
    ObjectProperty.homMk (nerveMap (toKFlat hU) ≫ locX.hom)
  let iY : nerveQCat (CochainComplex (qcProp Y).FullSubcategory ℤ) ⟶ DY :=
    ObjectProperty.homMk (nerveMap (toKFlat hV) ≫ locY.hom)
  have hiX : IsLocalizationAt (nerveEdges WX) iX.hom :=
    isLocalizationAt_nerveMap_toKFlat hU hUcov hlocX
  have hiY : IsLocalizationAt (nerveEdges WY) iY.hom :=
    isLocalizationAt_nerveMap_toKFlat hV hVcov hlocY
  obtain ⟨L, R, hL, hR, hadj⟩ := exists_adjunction_of_replacements hiY hiX
    (qcPullbackPushforwardAdjunction f).mapComplexes (toSectionsReplacement hV)
    (kFlatReplacementToSections hV) (cechUnit U')
    (quasiIso_toSectionsReplacement hV hVcov) (quasiIso_kFlatReplacementToSections hV)
    (quasiIso_cechUnit_app U' hU'cov)
    (fun K K' φ hφ ↦ by
      have : QuasiIso φ := hφ
      have := quasiIso_map_kFlatReplacement hV hVcov φ
      exact quasiIso_qcPullback_map f _ (qcKFlat_kFlatReplacement hV _)
        (qcKFlat_kFlatReplacement hV _))
    (fun K K' φ hφ ↦ by
      have : QuasiIso φ := hφ
      exact (HomologicalComplex.mem_quasiIso_iff _).2
        (quasiIso_map_cechFunctor_pushforward f U' hUf φ))
    (quasiIso_qcPullback_toSectionsReplacement f hV hVcov)
    (fun K ↦ quasiIso_qcPullback_app f (kFlatReplacementToSections hV) _
      (qcKFlat_kFlatReplacement hV _)
      (qcKFlat_sectionsReplacement hV _ (qcKFlat_kFlatReplacement hV _))
      (quasiIso_kFlatReplacementToSections hV _))
    (fun K ↦ (HomologicalComplex.mem_quasiIso_iff _).2
      (quasiIso_map_cechUnit_pushforward f U' K))
  refine ⟨L, R, ?_, hR, hadj⟩
  refine areNaturallyEquivalent_of_restrict_replacement (kFlatReplacementToSections hV) lf hL
    (ofKFlat Y) (kFlat_roundTrip hV hVcov hlocY)
    (ofKFlat X) (kFlat_roundTrip hU hUcov hlocX) hiX (kFlatPullback f)
    (pullbackSectionsTrans hV f) (fun K ↦ ?_)
    (fun K ↦ quasiIso_qcPullback_toSectionsReplacement f hV hVcov ((ofKFlat Y).obj K))
  exact quasiIso_qcPullback_app f (kFlatReplacementToSections hV) _
    (qcKFlat_kFlatReplacement hV _)
    (qcKFlat_sectionsReplacement hV _ ((qcKFlatEquivalence Y).inverse.obj K).property)
    (quasiIso_kFlatReplacementToSections hV _)

end Adjunction

end Modules

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

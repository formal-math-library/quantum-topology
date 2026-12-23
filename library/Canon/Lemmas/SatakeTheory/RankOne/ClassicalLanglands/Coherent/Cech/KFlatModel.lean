import Canon.Lemmas.CategoryTheory.Functor.LeftDeformation
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.PullbackReplacement

/-!
# K-flat complexes see the derived category of quasi-coherent modules

On a separated scheme with a finite affine cover the Čech complexes of semifree resolutions and of
sections give endofunctors `R` and `S` of complexes of quasi-coherent modules with natural
quasi-isomorphisms `R K ⟶ S K ⟵ K`, where `R K` is K-flat and `S` keeps K-flatness. So the
localization of K-flat complexes of quasi-coherent sheaves at the quasi-isomorphisms is the derived
category of quasi-coherent modules.

## Main definitions and results

* `Scheme.Modules.qcKFlat`, `Scheme.Modules.kFlatReplacement`,
  `Scheme.Modules.sectionsReplacement`;
* `Scheme.Modules.isLocalization_qcKFlat_ι_comp_Q`;
* `Scheme.Modules.kFlatToDerived` and `Scheme.Modules.isLocalization_kFlatToDerived`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

variable (X) in
/-- A complex of quasi-coherent modules is K-flat if its complex of modules is. -/
def qcKFlat : ObjectProperty (CochainComplex (qcProp X).FullSubcategory ℤ) :=
  fun K ↦ isKFlatQuasicoherent X (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj K)

/-- A quasi-isomorphism of complexes of quasi-coherent modules is one of complexes of modules. -/
lemma quasiIso_qc_iff {K L : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ QuasiIso (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ) :=
  (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ (qcProp X).ι).symm

variable (X) in
/-- A complex of quasi-coherent modules, as a complex with quasi-coherent terms. -/
def toQuasicoherentTerms : CochainComplex (qcProp X).FullSubcategory ℤ ⥤
    (X.hasQuasicoherentTerms).FullSubcategory :=
  X.hasQuasicoherentTerms.lift ((qcProp X).ι.mapHomologicalComplex (.up ℤ))
    fun K n ↦ (K.X n).property

variable (X) in
/-- A complex with quasi-coherent terms, as a complex of quasi-coherent modules, functorially. -/
def fromQuasicoherentTerms : (X.hasQuasicoherentTerms).FullSubcategory ⥤
    CochainComplex (qcProp X).FullSubcategory ℤ where
  obj K := liftQuasicoherent K.obj K.property
  map φ :=
    { f := fun n ↦ (qcProp X).homMk (φ.hom.f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext (φ.hom.comm i j) }

/-- A natural map of complexes with quasi-coherent terms, as a natural map of functors on complexes
of quasi-coherent modules. -/
def liftTrans {F G : (X.hasQuasicoherentTerms).FullSubcategory ⥤ CochainComplex X.Modules ℤ}
    {hF : ∀ K, X.hasQuasicoherentTerms (F.obj K)} {hG : ∀ K, X.hasQuasicoherentTerms (G.obj K)}
    (η : F ⟶ G) : toQuasicoherentTerms X ⋙ X.hasQuasicoherentTerms.lift F hF ⋙
        fromQuasicoherentTerms X ⟶
      toQuasicoherentTerms X ⋙ X.hasQuasicoherentTerms.lift G hG ⋙ fromQuasicoherentTerms X where
  app K :=
    { f := fun n ↦ (qcProp X).homMk ((η.app ((toQuasicoherentTerms X).obj K)).f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext
        ((η.app ((toQuasicoherentTerms X).obj K)).comm i j) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n ↦ InducedCategory.hom_ext
    congr($(η.naturality ((toQuasicoherentTerms X).map φ)).f n)

/-- A natural map from complexes with quasi-coherent terms, as a natural map from the identity of
complexes of quasi-coherent modules. -/
def liftTransFromId {G : (X.hasQuasicoherentTerms).FullSubcategory ⥤ CochainComplex X.Modules ℤ}
    {hG : ∀ K, X.hasQuasicoherentTerms (G.obj K)} (η : X.hasQuasicoherentTerms.ι ⟶ G) :
    𝟭 _ ⟶
      toQuasicoherentTerms X ⋙ X.hasQuasicoherentTerms.lift G hG ⋙ fromQuasicoherentTerms X where
  app K :=
    { f := fun n ↦ (qcProp X).homMk ((η.app ((toQuasicoherentTerms X).obj K)).f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext
        ((η.app ((toQuasicoherentTerms X).obj K)).comm i j) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n ↦ InducedCategory.hom_ext
    congr($(η.naturality ((toQuasicoherentTerms X).map φ)).f n)

/-- The lifted map is a quasi-isomorphism where the map is. -/
lemma quasiIso_liftTrans
    {F G : (X.hasQuasicoherentTerms).FullSubcategory ⥤ CochainComplex X.Modules ℤ}
    {hF : ∀ K, X.hasQuasicoherentTerms (F.obj K)} {hG : ∀ K, X.hasQuasicoherentTerms (G.obj K)}
    (η : F ⟶ G) (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    (h : QuasiIso (η.app ((toQuasicoherentTerms X).obj K))) :
    QuasiIso ((liftTrans (hF := hF) (hG := hG) η).app K) :=
  (quasiIso_qc_iff _).2 (h :)

variable [X.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens}
  (hU : ∀ i, IsAffineOpen (U i))

/-- The K-flat replacement `R K`: the Čech complex of semifree resolutions of the sections. -/
def kFlatReplacement : CochainComplex (qcProp X).FullSubcategory ℤ ⥤
    CochainComplex (qcProp X).FullSubcategory ℤ :=
  toQuasicoherentTerms X ⋙ X.hasQuasicoherentTerms.lift (Scheme.cechResolution hU)
    (fun K ↦ (isKFlatQuasicoherent_cechResolution hU K).1) ⋙ fromQuasicoherentTerms X

/-- The middle of the zigzag `S K`: the Čech complex of the sections. -/
def sectionsReplacement : CochainComplex (qcProp X).FullSubcategory ℤ ⥤
    CochainComplex (qcProp X).FullSubcategory ℤ :=
  toQuasicoherentTerms X ⋙ X.hasQuasicoherentTerms.lift (Scheme.cechSections hU)
    (hasQuasicoherentTerms_cechSections hU) ⋙ fromQuasicoherentTerms X

/-- The natural map from the K-flat replacement to the Čech complex of sections. -/
def kFlatReplacementToSections : kFlatReplacement hU ⟶ sectionsReplacement hU :=
  liftTrans (resolutionToCechSections hU)

/-- The natural map from a complex to the Čech complex of its sections. -/
def toSectionsReplacement : 𝟭 _ ⟶ sectionsReplacement hU :=
  liftTransFromId (toCechSections hU)

/-- The replacement is K-flat. -/
lemma qcKFlat_kFlatReplacement (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    qcKFlat X ((kFlatReplacement hU).obj K) :=
  isKFlatQuasicoherent_cechResolution hU ((toQuasicoherentTerms X).obj K)

/-- The Čech complex of sections of a K-flat complex is K-flat. -/
lemma qcKFlat_sectionsReplacement (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    (hK : qcKFlat X K) : qcKFlat X ((sectionsReplacement hU).obj K) :=
  isKFlatQuasicoherent_cechSections hU ((toQuasicoherentTerms X).obj K) hK

/-- The replacement is quasi-isomorphic to the Čech complex of sections. -/
lemma quasiIso_kFlatReplacementToSections (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso ((kFlatReplacementToSections hU).app K) :=
  quasiIso_liftTrans _ K (quasiIso_resolutionToCechSections hU _)

/-- For a cover, a complex is quasi-isomorphic to the Čech complex of its sections. -/
lemma quasiIso_toSectionsReplacement (hcov : ⨆ i, U i = ⊤)
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso ((toSectionsReplacement hU).app K) :=
  (quasiIso_qc_iff _).2 (quasiIso_toCechSections hU hcov ((toQuasicoherentTerms X).obj K) :)

/-- For a cover, the replacement preserves quasi-isomorphisms. -/
lemma quasiIso_map_kFlatReplacement (hcov : ⨆ i, U i = ⊤)
    {K L : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((kFlatReplacement hU).map φ) := by
  have := quasiIso_toSectionsReplacement hU hcov K
  have := quasiIso_toSectionsReplacement hU hcov L
  have := quasiIso_kFlatReplacementToSections hU K
  have := quasiIso_kFlatReplacementToSections hU L
  have : QuasiIso ((sectionsReplacement hU).map φ) := by
    rw [← quasiIso_iff_comp_left ((toSectionsReplacement hU).app K),
      ← (toSectionsReplacement hU).naturality φ]
    exact quasiIso_comp φ _
  rw [← quasiIso_iff_comp_right _ ((kFlatReplacementToSections hU).app L),
    (kFlatReplacementToSections hU).naturality φ]
  exact quasiIso_comp _ _

section

variable [HasDerivedCategory.{w} (qcProp X).FullSubcategory]

omit [X.IsSeparated] in
/-- K-flat complexes see the derived category: localized at the quasi-isomorphisms they are it. -/
theorem isLocalization_qcKFlat_ι_comp_Q [X.IsSeparated] [CompactSpace X] :
    ((qcKFlat X).ι ⋙ DerivedCategory.Q).IsLocalization
      ((HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)).inverseImage
        (qcKFlat X).ι) := by
  obtain ⟨n, V, hV, hcov⟩ := exists_finite_affine_cover X
  let V' : ULift.{u} (Fin n) → X.Opens := fun i ↦ V i.down
  have hcov' : ⨆ i, V' i = ⊤ := top_le_iff.1 (hcov ▸ iSup_le fun i ↦ le_iSup V' ⟨i⟩)
  let hV' : ∀ i, IsAffineOpen (V' i) := fun i ↦ hV i.down
  exact Functor.isLocalization_ι_comp_of_zigzag (qcKFlat_kFlatReplacement hV')
    (qcKFlat_sectionsReplacement hV') (quasiIso_kFlatReplacementToSections hV')
    (quasiIso_toSectionsReplacement hV' hcov')

variable (X) in
/-- A K-flat complex of quasi-coherent sheaves as an object of the derived category. -/
def kFlatToDerived :
    (isKFlatQuasicoherent X).FullSubcategory ⥤ DerivedCategory (qcProp X).FullSubcategory :=
  X.hasQuasicoherentTerms.lift (isKFlatQuasicoherent X).ι (fun K ↦ K.property.1) ⋙
    fromQuasicoherentTerms X ⋙ DerivedCategory.Q

variable (X) in
/-- The two presentations of K-flat complexes of quasi-coherent sheaves agree. -/
def qcKFlatEquivalence :
    (qcKFlat X).FullSubcategory ≌ (isKFlatQuasicoherent X).FullSubcategory where
  functor := (isKFlatQuasicoherent X).lift
    ((qcKFlat X).ι ⋙ (qcProp X).ι.mapHomologicalComplex (.up ℤ)) fun K ↦ K.property
  inverse := (qcKFlat X).lift (X.hasQuasicoherentTerms.lift (isKFlatQuasicoherent X).ι
    (fun K ↦ K.property.1) ⋙ fromQuasicoherentTerms X) fun K ↦ K.property
  unitIso := Iso.refl _
  counitIso := Iso.refl _

omit [X.IsSeparated] in
/-- The derived category of quasi-coherent modules is the localization of K-flat complexes of
quasi-coherent sheaves at the quasi-isomorphisms. -/
theorem isLocalization_kFlatToDerived [X.IsSeparated] [CompactSpace X] :
    (kFlatToDerived X).IsLocalization
      ((HomologicalComplex.quasiIso X.Modules (.up ℤ)).inverseImage
        (isKFlatQuasicoherent X).ι) := by
  have := isLocalization_qcKFlat_ι_comp_Q (X := X)
  refine Functor.IsLocalization.of_equivalence_source ((qcKFlat X).ι ⋙ DerivedCategory.Q)
    ((HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)).inverseImage
      (qcKFlat X).ι) _ _ (qcKFlatEquivalence X) (fun _ _ φ hφ ↦ ?_) (fun _ _ φ hφ ↦ ?_)
    (Iso.refl _)
  · exact MorphismProperty.le_isoClosure _ _ ((quasiIso_qc_iff _).1 hφ :)
  · exact Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)) _
      ((quasiIso_qc_iff ((fromQuasicoherentTerms X).map
        ((X.hasQuasicoherentTerms.lift (isKFlatQuasicoherent X).ι
          (fun K ↦ K.property.1)).map φ))).2 hφ)

end

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

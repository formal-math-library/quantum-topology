import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.CechReplacement

/-!
# Functorial K-flat resolutions of complexes of quasi-coherent D-modules

On a smooth separated quasi-compact scheme over a field of characteristic zero there are
endofunctors `R` and `S` of complexes of quasi-coherent D-modules with natural quasi-isomorphisms
`R K ⟶ S K ⟵ K`, with `R K` K-flat over `O` and `S` keeping K-flatness.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.fromKFlat`, with `DerivedGeometry.SmoothCrystals.fromKFlatIso`;
* `DerivedGeometry.SmoothCrystals.exists_kFlatResolution_zigzag`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Lift

variable {E : Type*} [Category E]
  (F : E ⥤ CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
  (h : ∀ e n, isQuasicoherentDModule X ((F.obj e).X n))

/-- A functor to complexes with quasi-coherent terms, as one to complexes of quasi-coherent
D-modules. -/
def liftDModuleComplex : E ⥤ CochainComplex (DModule X) ℤ where
  obj e :=
    { X := fun n ↦ ⟨(F.obj e).X n, h e n⟩
      d := fun i j ↦ (isQuasicoherentDModule X).homMk ((F.obj e).d i j)
      shape := fun i j hij ↦ InducedCategory.hom_ext ((F.obj e).shape i j hij)
      d_comp_d' := fun i j l _ _ ↦ InducedCategory.hom_ext ((F.obj e).d_comp_d i j l) }
  map φ :=
    { f := fun n ↦ (isQuasicoherentDModule X).homMk ((F.map φ).f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext ((F.map φ).comm i j) }
  map_id e := HomologicalComplex.hom_ext _ _ fun n ↦
    InducedCategory.hom_ext congr(($(F.map_id e)).f n)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun n ↦
    InducedCategory.hom_ext congr(($(F.map_comp φ ψ)).f n)

/-- The lift followed by the inclusion is the functor. -/
def liftDModuleComplexIso :
    liftDModuleComplex F h ⋙ (isQuasicoherentDModule X).ι.mapHomologicalComplex
      (ComplexShape.up ℤ) ≅ F :=
  NatIso.ofComponents fun e ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)

end Lift

variable (X) in
/-- A complex of D-modules with K-flat underlying complex, as a complex of quasi-coherent
D-modules. -/
def fromKFlat : (isKFlatDModuleComplex X).FullSubcategory ⥤ CochainComplex (DModule X) ℤ :=
  liftDModuleComplex (isKFlatDModuleComplex X).ι fun K n ↦ K.property.1 n

variable (X) in
/-- Seen among all complexes of sheaves of D-modules it is the inclusion. -/
def fromKFlatIso :
    fromKFlat X ⋙ (isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (isKFlatDModuleComplex X).ι :=
  liftDModuleComplexIso _ _

variable (X) in
/-- The inclusion of the complexes of quasi-coherent D-modules. -/
abbrev qcInclusion : CochainComplex (DModule X) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  (isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)

variable (X) in
/-- The quasi-isomorphisms of complexes of quasi-coherent D-modules, detected in all sheaves of
D-modules. -/
abbrev qcQuasiIso : MorphismProperty (CochainComplex (DModule X) ℤ) :=
  (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).inverseImage (qcInclusion X)

section Maps

variable {A C : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {hA : ∀ K : CochainComplex (DModule X) ℤ,
    isKFlatDModuleComplex X (A.obj ((qcInclusion X).obj K))}
  {hC : ∀ (K : CochainComplex (DModule X) ℤ) n,
    isQuasicoherentDModule X ((C.obj ((qcInclusion X).obj K)).X n)}

/-- A natural map out of the complexes, among complexes of quasi-coherent D-modules. -/
def toLift (β : 𝟭 _ ⟶ C) : 𝟭 _ ⟶ liftDModuleComplex (qcInclusion X ⋙ C) hC where
  app K :=
    { f := fun n ↦ (isQuasicoherentDModule X).homMk ((β.app ((qcInclusion X).obj K)).f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext
        ((β.app ((qcInclusion X).obj K)).comm i j) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n ↦ InducedCategory.hom_ext
    congr(($(β.naturality ((qcInclusion X).map φ))).f n)

/-- A natural map out of complexes with K-flat underlying complexes, among complexes of
quasi-coherent D-modules. -/
def fromKFlatToLift (β : A ⟶ C) :
    (isKFlatDModuleComplex X).lift (qcInclusion X ⋙ A) hA ⋙ fromKFlat X ⟶
      liftDModuleComplex (qcInclusion X ⋙ C) hC where
  app K :=
    { f := fun n ↦ (isQuasicoherentDModule X).homMk ((β.app ((qcInclusion X).obj K)).f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext
        ((β.app ((qcInclusion X).obj K)).comm i j) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n ↦ InducedCategory.hom_ext
    congr(($(β.naturality ((qcInclusion X).map φ))).f n)

omit [CharZero k] in
lemma qcQuasiIso_toLift (β : 𝟭 _ ⟶ C) {K : CochainComplex (DModule X) ℤ}
    (hβ : QuasiIso (β.app ((qcInclusion X).obj K))) :
    qcQuasiIso X ((toLift (hC := hC) β).app K) := hβ

omit [CharZero k] in
lemma qcQuasiIso_fromKFlatToLift (β : A ⟶ C) {K : CochainComplex (DModule X) ℤ}
    (hβ : QuasiIso (β.app ((qcInclusion X).obj K))) :
    qcQuasiIso X ((fromKFlatToLift (hA := hA) (hC := hC) β).app K) := hβ

omit [CharZero k] in
lemma isKFlatDModuleComplex_lift {K : CochainComplex (DModule X) ℤ}
    (hK : isKFlatDModuleComplex X (C.obj ((qcInclusion X).obj K))) :
    isKFlatDModuleComplex X
      ((qcInclusion X).obj ((liftDModuleComplex (qcInclusion X ⋙ C) hC).obj K)) := hK

end Maps

variable [X.left.IsSeparated] [Smooth X.hom]

/-- **Functorial K-flat resolutions.** Complexes of quasi-coherent D-modules are joined to
complexes with K-flat underlying complexes by a natural zigzag of quasi-isomorphisms, whose middle
keeps K-flatness. -/
theorem exists_kFlatResolution_zigzag [CompactSpace X.left] :
    ∃ (R : CochainComplex (DModule X) ℤ ⥤ (isKFlatDModuleComplex X).FullSubcategory)
      (S : CochainComplex (DModule X) ℤ ⥤ CochainComplex (DModule X) ℤ)
      (r : R ⋙ fromKFlat X ⟶ S) (t : 𝟭 _ ⟶ S),
      (∀ K, isKFlatDModuleComplex X ((qcInclusion X).obj K) →
        isKFlatDModuleComplex X ((qcInclusion X).obj (S.obj K))) ∧
      (∀ K, qcQuasiIso X (r.app K)) ∧ ∀ K, qcQuasiIso X (t.app K) := by
  obtain ⟨n, V, hV, hcov⟩ := Scheme.exists_finite_affine_cover X.left
  let V' : ULift.{u} (Fin n) → X.left.Opens := fun i ↦ V i.down
  have hcov' : ⨆ i, V' i = ⊤ := top_le_iff.1 (hcov ▸ iSup_le fun i ↦ le_iSup V' ⟨i⟩)
  have hU : ∀ i, IsAffineOpen (V' i) := fun i ↦ hV i.down
  have hA (K : CochainComplex (DModule X) ℤ) :
      isKFlatDModuleComplex X ((cechFreeResolution V').obj ((qcInclusion X).obj K)) :=
    isKFlatDModuleComplex_cechFreeResolution hU _
  have hC (K : CochainComplex (DModule X) ℤ) (m : ℤ) :
      isQuasicoherentDModule X (((cechExtension V').obj ((qcInclusion X).obj K)).X m) :=
    isQuasicoherentDModule_cechExtension hU _ (fun j ↦ (K.X j).property) m
  exact ⟨(isKFlatDModuleComplex X).lift (qcInclusion X ⋙ cechFreeResolution V') hA,
    liftDModuleComplex (qcInclusion X ⋙ cechExtension V') hC,
    fromKFlatToLift (freeResolutionToExtension V'), toLift (toCechExtension V'),
    fun K hK ↦ isKFlatDModuleComplex_lift (isKFlatDModuleComplex_cechExtension hU _ hK),
    fun K ↦ qcQuasiIso_fromKFlatToLift _
      (quasiIso_freeResolutionToExtension hU _ fun j ↦ (K.X j).property),
    fun K ↦ qcQuasiIso_toLift _
      (quasiIso_toCechExtension hU _ hcov' fun j ↦ (K.X j).property)⟩

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end

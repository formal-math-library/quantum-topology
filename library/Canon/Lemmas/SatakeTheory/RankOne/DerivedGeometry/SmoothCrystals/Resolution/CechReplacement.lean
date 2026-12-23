import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.AffineResolution

/-!
# The Čech complexes of resolutions of D-modules

For finitely many affine opens covering a smooth separated scheme over a field of characteristic
zero, the Čech complex of the resolutions on the intersections maps quasi-isomorphically to the
Čech complex of the extensions of a complex of quasi-coherent D-modules, which receives the
complex by a quasi-isomorphism. The first is K-flat over `O`, and so is the second if the complex
is.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.cechFreeResolution`,
  `DerivedGeometry.SmoothCrystals.cechExtension`;
* `DerivedGeometry.SmoothCrystals.isKFlatDModuleComplex_cechFreeResolution`;
* `DerivedGeometry.SmoothCrystals.quasiIso_freeResolutionToExtension`,
  `DerivedGeometry.SmoothCrystals.quasiIso_toCechExtension`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Limits Opposite
  TopologicalSpace ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands CochainComplex

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {ι : Type u} (U : ι → Opens X)

/-- The intersections of a family of opens, contravariantly in the set of indices. -/
def intersectionFunctor : Finset ι ⥤ (Opens X)ᵒᵖ where
  obj s := op (s.inf U)
  map f := (homOfLE (Finset.inf_mono f.le)).op

/-- A functor of an open and a complex, as a diagram on the intersections of a family. -/
def intersectionDiagram
    (B : (Opens X)ᵒᵖ × CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ) :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      Finset ι ⥤ CochainComplex (SheafOfModules.{u} R) ℤ :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ (intersectionFunctor U).prod (𝟭 _) ⋙ B)

variable (R) in
/-- The augmentations on the intersections of a family. -/
def intersectionAugmentation :
    intersectionDiagram U (freeResolutionBifunctor R) ⟶
      intersectionDiagram U (extensionBifunctor R) :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ (freeResolutionAugmentation R)))

/-- The map of a complex to its extension from an open. -/
def toExtensionComplex (W : Opens X) (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    K ⟶ (extensionBifunctor R).obj (op W, K) where
  f n := (extendFromOpenUnit W R).app (K.X n)
  comm' i j _ := ((extendFromOpenUnit W R).naturality (K.d i j)).symm

lemma toExtensionComplex_naturality (W : Opens X) {K L : CochainComplex (SheafOfModules.{u} R) ℤ}
    (φ : K ⟶ L) : φ ≫ toExtensionComplex W L =
      toExtensionComplex W K ≫
        (extensionBifunctor R).map ((𝟙 (op W), φ) : (op W, K) ⟶ (op W, L)) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ (unit_extensionHom (le_refl W) (φ.f n)).symm

variable [LinearOrder ι] [Fintype ι]

/-- Natural maps of complexes to their values of a diagram on the whole space, followed by the
augmentation of the Čech complex of its intersections. -/
def toCechDiagram
    (B : (Opens X)ᵒᵖ × CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ)
    (η : ∀ K, K ⟶ B.obj (op ((∅ : Finset ι).inf U), K))
    (hη : ∀ (K L : CochainComplex (SheafOfModules.{u} R) ℤ) (φ : K ⟶ L), φ ≫ η L =
      η K ≫ B.map ((𝟙 (op ((∅ : Finset ι).inf U)), φ) :
        (op ((∅ : Finset ι).inf U), K) ⟶ (op ((∅ : Finset ι).inf U), L))) :
    𝟭 _ ⟶ intersectionDiagram U B ⋙ AlternatingCech.cech ι _ where
  app K := η K ≫ AlternatingCech.augmentation ((intersectionDiagram U B).obj K)
  naturality K L φ :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ AlternatingCech.augmentation
      ((intersectionDiagram U B).obj L)) (hη K L φ))).trans
      (((Category.assoc _ _ _).trans (congrArg (η K ≫ ·)
        (AlternatingCech.augmentation_naturality ((intersectionDiagram U B).map φ)).symm)).trans
        (Category.assoc _ _ _).symm)

/-- The map is a quasi-isomorphism after a functor on the terms if both of its factors are. -/
lemma quasiIso_map_toCechDiagram_app
    (B : (Opens X)ᵒᵖ × CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ)
    (η : ∀ K, K ⟶ B.obj (op ((∅ : Finset ι).inf U), K)) (hη)
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : SheafOfModules.{u} R ⥤ C) (G : C ⥤ D) [F.Additive] [G.Additive]
    (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (h : IsIso (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).map (η K)))
    (h' : QuasiIso (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (AlternatingCech.augmentation ((intersectionDiagram U B).obj K)))) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((toCechDiagram U B η hη).app K))) := by
  let Φ := (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)
  let a := AlternatingCech.augmentation ((intersectionDiagram U B).obj K)
  have e : Φ.map ((toCechDiagram U B η hη).app K) = Φ.map (η K) ≫ Φ.map a :=
    Functor.map_comp Φ (η K) _
  change QuasiIso (Φ.map ((toCechDiagram U B η hη).app K))
  rw [e]
  exact @quasiIso_comp _ _ _ _ _ _ _ _ (Φ.map (η K)) (Φ.map a) _ _ _ (quasiIso_of_isIso _) h'

end SatakeTheory.RankOne.ClassicalLanglands

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {ι : Type u} [LinearOrder ι] [Fintype ι] (U : ι → X.left.Opens)

/-- The Čech complex of the resolutions on the intersections. -/
def cechFreeResolution : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  intersectionDiagram U (freeResolutionBifunctor (differentialOperatorSheaf X)) ⋙
    AlternatingCech.cech ι _

/-- The Čech complex of the extensions from the intersections. -/
def cechExtension : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  intersectionDiagram U (extensionBifunctor (differentialOperatorSheaf X)) ⋙
    AlternatingCech.cech ι _

/-- The natural map from the Čech complex of the resolutions to that of the extensions. -/
def freeResolutionToExtension : cechFreeResolution U ⟶ cechExtension U :=
  Functor.whiskerRight (intersectionAugmentation _ U) (AlternatingCech.cech ι _)

/-- The natural map from a complex to the Čech complex of its extensions. -/
def toCechExtension : 𝟭 _ ⟶ cechExtension U :=
  toCechDiagram U (extensionBifunctor (differentialOperatorSheaf X))
    (toExtensionComplex ((∅ : Finset ι).inf U))
    fun _ _ φ ↦ toExtensionComplex_naturality ((∅ : Finset ι).inf U) φ

omit [CharZero k] in
/-- The total complex of K-flat complexes of D-modules is one. -/
theorem isKFlatDModuleComplex_cech
    (G : Finset ι ⥤ CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hG : ∀ s : Finset ι, s.Nonempty → isKFlatDModuleComplex X (G.obj s)) :
    isKFlatDModuleComplex X ((AlternatingCech.cech ι _).obj G) :=
  Scheme.isKFlatQuasicoherent_of_iso
    (AlternatingCech.mapTotalIso (forgetAction X)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).symm
    (Scheme.isKFlatQuasicoherent_total (AlternatingCech.isUpperFamily_nonemptyFamily ι)
      (G ⋙ forgetActionComplex X) fun s hs ↦ hG s (AlternatingCech.mem_nonemptyFamily.1 hs))

omit [CharZero k] in
/-- The total complex of complexes of quasi-coherent D-modules has quasi-coherent terms. -/
theorem isQuasicoherentDModule_cech
    (G : Finset ι ⥤ CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hG : ∀ s : Finset ι, s.Nonempty → ∀ n, isQuasicoherentDModule X ((G.obj s).X n)) (n : ℤ) :
    isQuasicoherentDModule X (((AlternatingCech.cech ι _).obj G).X n) := by
  let F : AlternatingCech.nonemptyFamily ι → X.left.Modules := fun s ↦
    (forgetAction X).obj ((G.obj s.1).X (n + 1 - (s.1.card : ℤ)))
  have hF : ∀ s, SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf) (F s) :=
    fun s ↦ hG s.1 (AlternatingCech.mem_nonemptyFamily.1 s.2) _
  exact (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (AlternatingCech.mapObjIso (forgetAction X) (AlternatingCech.nonemptyFamily ι) G n).symm
    (@Scheme.Modules.isQuasicoherent_pi _ _ _ F hF)

variable [X.left.IsSeparated] {U} (hU : ∀ i, IsAffineOpen (U i))
  (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

include hU

omit [CharZero k] in
/-- The Čech complex of the extensions has quasi-coherent terms. -/
theorem isQuasicoherentDModule_cechExtension (hK : ∀ n, isQuasicoherentDModule X (K.X n))
    (n : ℤ) : isQuasicoherentDModule X (((cechExtension U).obj K).X n) :=
  isQuasicoherentDModule_cech _ (fun _ hs m ↦
    isQuasicoherentDModule_extendFromOpen (isAffineOpen_finset_inf hU hs) (hK m)) n

omit [CharZero k] in
/-- The Čech complex of the extensions of a K-flat complex is K-flat. -/
theorem isKFlatDModuleComplex_cechExtension (hK : isKFlatDModuleComplex X K) :
    isKFlatDModuleComplex X ((cechExtension U).obj K) :=
  isKFlatDModuleComplex_cech _ fun _ hs ↦
    isKFlatDModuleComplex_extend K (isAffineOpen_finset_inf hU hs) hK

variable [Smooth X.hom]

/-- **The Čech complex of the resolutions is K-flat.** -/
theorem isKFlatDModuleComplex_cechFreeResolution :
    isKFlatDModuleComplex X ((cechFreeResolution U).obj K) :=
  isKFlatDModuleComplex_cech _ fun _ hs ↦
    isKFlatDModuleComplex_freeResolution K (isAffineOpen_finset_inf hU hs)

/-- **The resolutions are quasi-isomorphic to the extensions.** -/
theorem quasiIso_freeResolutionToExtension (hK : ∀ n, isQuasicoherentDModule X (K.X n)) :
    QuasiIso ((freeResolutionToExtension U).app K) :=
  AlternatingCech.quasiIso_mapTotal _ _ fun _ hs ↦
    quasiIso_augmentationComplex K
      (isAffineOpen_finset_inf hU (AlternatingCech.mem_nonemptyFamily.1 hs)) hK

omit [Smooth X.hom] [CharZero k] in
/-- **A complex is quasi-isomorphic to the Čech complex of its extensions.** -/
theorem quasiIso_toCechExtension (hcov : ⨆ i, U i = ⊤)
    (hK : ∀ n, isQuasicoherentDModule X (K.X n)) : QuasiIso ((toCechExtension U).app K) := by
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forgetAction X)).1 ?_
  refine Scheme.quasiIso_of_moduleSections_of_cover U hcov _ hK
    (isQuasicoherentDModule_cechExtension hU K hK) fun W hW ⟨j, hj⟩ ↦ ?_
  let F := forgetAction X ⋙ Scheme.Modules.openModuleSections W
  let G := (intersectionDiagram U (extensionBifunctor (differentialOperatorSheaf X))).obj K
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (AlternatingCech.augmentation G)) := by
    have : QuasiIso (AlternatingCech.augmentation
        (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))) := by
      refine AlternatingCech.quasiIso_augmentation _ j fun s _ ↦ ?_
      have (n : ℤ) : IsIso ((FinsetComplex.trans (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
          (Finset.subset_insert j s)).f n) := by
        refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
        have hle : s.inf U ⊓ W ≤ (insert j s).inf U ⊓ W := by
          rw [Finset.inf_insert]
          exact le_inf (le_inf (inf_le_right.trans hj) inf_le_left) inf_le_right
        change Function.Bijective fun x ↦
          resHom (K.X n) (inf_le_inf_right W (Finset.inf_mono (Finset.subset_insert j s))) x
        exact ⟨injective_resHom_of_le _ _ hle, fun y ↦ ⟨resHom (K.X n) hle y,
          (resHom_resHom _ _ _ _).trans (resHom_self _ _ y)⟩⟩
      have := HomologicalComplex.Hom.isIso_of_components (FinsetComplex.trans
        (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) (Finset.subset_insert j s))
      infer_instance
    rw [← quasiIso_iff_comp_right _
      (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).hom,
      AlternatingCech.map_augmentation_mapTotalIso]
    exact this
  have (n : ℤ) : IsIso (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (toExtensionComplex ((∅ : Finset ι).inf U) K)).f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have hle : W ≤ (∅ : Finset ι).inf U ⊓ W := le_inf (by simp) le_rfl
    change Function.Bijective fun x ↦
      resHom (K.X n) (inf_le_right : (∅ : Finset ι).inf U ⊓ W ≤ W) x
    exact ⟨injective_resHom_of_le _ _ hle, fun y ↦ ⟨resHom (K.X n) hle y,
      (resHom_resHom _ _ _ _).trans (resHom_self _ _ y)⟩⟩
  have := HomologicalComplex.Hom.isIso_of_components ((F.mapHomologicalComplex
    (ComplexShape.up ℤ)).map (toExtensionComplex ((∅ : Finset ι).inf U) K))
  rw [toCechExtension]
  exact quasiIso_map_toCechDiagram_app U (extensionBifunctor (differentialOperatorSheaf X)) _ _
    (forgetAction X) (Scheme.Modules.openModuleSections W) K this ‹QuasiIso _›

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end

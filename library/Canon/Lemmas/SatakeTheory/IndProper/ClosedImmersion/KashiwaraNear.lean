import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunctionUnit
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesDerived
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitIso
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Direct image along a closed immersion on bounded complexes

Along a closed embedding with transfer bimodule flat from the right the direct image is an exact
functor; if the bimodule is near every point in the situation of Kashiwara's unit it is fully
faithful on bounded complexes. This needs no duality.

## Main results

* `SatakeTheory.ClosedImmersion.directImageIsoEmbeddingImage`
* `SatakeTheory.ClosedImmersion.bijective_map_embeddingImage`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory.ClosedImmersion

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

section DirectImage

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [PreservesFiniteLimits (transferBimoduleLeft f).embeddingImage]
  [PreservesFiniteColimits (transferBimoduleLeft f).embeddingImage]

/-- The direct image along a closed embedding with `D_{Y←X}` flat from the right is the exact
functor `g_*(D_{Y←X} ⊗ -)` on objects bounded above. -/
def directImageIsoEmbeddingImage (hf : Topology.IsClosedEmbedding f.left.base)
    (hflat : (transferBimoduleLeft f).IsStalkFlat) :
    (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙ directImage f ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        (transferBimoduleLeft f).embeddingImage.mapDerivedCategory :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  haveI := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  haveI := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  haveI := (preservesFiniteLimits_colimits_inverseImagePushforward
    (differentialOperatorSheaf Y) hf).1
  haveI := (preservesFiniteLimits_colimits_inverseImagePushforward
    (differentialOperatorSheaf Y) hf).2
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hflat.derivedTensorIsoOfFlat (constantsHom X)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerLeft _
          (DerivedCategory.kInjectiveDerivedIsoOfExact
            (inverseImagePushforward f.left.base (differentialOperatorSheaf Y))
            (exists_kInjective_resolution_sheafOfModules _)).symm ≪≫
        (Functor.mapDerivedComp _ _).symm)

end DirectImage

section Kashiwara

-- the shape of complexes as in `CochainComplex`
attribute [local instance 10000] AddSemigroup.toAdd AddRightCancelSemigroup.toAddSemigroup
  AddRightCancelSemigroup.toIsRightCancelAdd

/-- An exact functor with invertible unit is fully faithful on bounded complexes if its right
adjoint resolves its values; the additive structures may come from elsewhere. -/
private theorem bijective_map_of_quasiIso {C D : Type*} [Category* C] [Category* D]
    [aC : Abelian C] [aD : Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    [EnoughInjectives D] [(DerivedCategory.Qh (C := D)).IsLeftAdjoint] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [IsIso adj.unit] {p : Preadditive C} {q : Preadditive D} (hp : p = aC.toPreadditive)
    (hq : q = aD.toPreadditive) [G.Additive] [CategoryWithHomology C] [CategoryWithHomology D]
    (h : ∀ (M : C) {I : CochainComplex D ℤ}, (∀ n, Injective (I.X n)) →
      ∀ (ε : (HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj (F.obj M) ⟶ I) [QuasiIso ε],
        QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ε))
    (A B : DerivedCategory C) (hB : DerivedCategory.TStructure.t.bounded B) :
    Function.Bijective (fun φ : A ⟶ B => F.mapDerivedCategory.map φ) := by
  subst hp hq
  have := adj.isIso_unit_app_mapDerivedCategory (fun M => by
    let P := InjectiveResolution.of (F.obj M)
    have hP : QuasiIso P.ι' := inferInstance
    exact ⟨P.cochainComplex, P.ι', inferInstance, hP, @h M _ (fun _ => inferInstance) P.ι' hP⟩) B hB
  exact adj.mapDerivedCategory.bijective_map_of_isIso_unit_app A B

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) R.obj R'.obj)

/-- Near every point `T` is in the situation of Kashiwara's unit. -/
def IsKashiwaraNear : Prop :=
  ∀ x : X, ∃ (d : ℕ) (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
      IsLocallyRightRegular R a ∧ ∃ (_ : Module ℚ (T.RightStalk x))
        (W : WeylAction ℚ d (T.RightStalk x)), IsKashiwaraAt T e a hx W

variable {T} (h : IsKashiwaraNear T)
include h

/-- Kashiwara's unit is invertible. -/
theorem IsKashiwaraNear.isIso_unit : IsIso T.sheafTensorAdjunction.unit := by
  suffices ∀ M, IsIso (T.sheafTensorAdjunction.unit.app M) from NatIso.isIso_of_isIso_app _
  refine fun M => SheafOfModules.isIso_of_stalkAb _ fun x => ?_
  obtain ⟨d, U, hx, e, a, hT, -, -, _, W, hW⟩ := h x
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hW.bijective_unit_stalk hT M

/-- `Hom(T, -)` turns an injective resolution of `T ⊗ M` into a resolution. -/
theorem IsKashiwaraNear.quasiIso_map (M : SheafOfModules.{u} R')
    {I : CochainComplex (SheafOfModules.{u} R) ℤ} (hI : ∀ q, Injective (I.X q))
    (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj
      (T.sheafTensor.obj M.val) ⟶ I) [QuasiIso ε] :
    QuasiIso ((T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := by
  refine ⟨fun q => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine SheafOfModules.isIso_of_stalkAb _ fun x => ?_
  obtain ⟨d, U, hx, e, a, hT, hc, hreg, _, W, hW⟩ := h x
  have := quasiIso_killedMap R hx hc hreg I hI ε (hW.isStalkCoregular M.val)
  have : IsIso ((SheafOfModules.stalkAb R' x).map (HomologicalComplex.homologyMap
      ((T.sheafHom.mapHomologicalComplex _).map ε) q) ≫ (hT.homologyStalkIso hx I q).hom) := by
    rw [hT.homologyStalkIso_natural hx _ ε q]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (hT.homologyStalkIso hx I q).hom

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]

/-- **`T ⊗ -` is fully faithful on bounded complexes.** -/
theorem IsKashiwaraNear.bijective_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves]
    (A B : DerivedCategory (SheafOfModules.{u} R'))
    (hB : DerivedCategory.TStructure.t.bounded B) :
    Function.Bijective (fun φ : A ⟶ B => T.sheafTensorOnSheaves.mapDerivedCategory.map φ) := by
  have := isLeftAdjoint_Qh_sheafOfModules R
  have := SheafOfModules.isGrothendieckAbelian R
  let adj : T.sheafTensorOnSheaves ⊣ T.sheafHom := T.sheafTensorAdjunction
  have : IsIso adj.unit := h.isIso_unit
  have hq (M : SheafOfModules.{u} R') {N : SheafOfModules.{u} R} (hN : T.sheafTensor.obj M.val = N)
      {I : CochainComplex (SheafOfModules.{u} R) ℤ} (hI : ∀ q, Injective (I.X q))
      (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj N ⟶ I)
      (hε : QuasiIso ε) :
      QuasiIso ((T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := by
    subst hN
    exact @IsKashiwaraNear.quasiIso_map _ _ _ _ h M _ hI ε hε
  exact bijective_map_of_quasiIso (p := SheafOfModules.instPreadditive R')
    (q := SheafOfModules.instPreadditive R) adj rfl rfl (fun M _ hI ε hε =>
      hq M (N := T.sheafTensorOnSheaves.obj M) rfl hI ε hε) A B hB

end Kashiwara

/-- The direct image along a closed embedding is fully faithful on derived categories. -/
theorem bijective_map_inverseImagePushforward {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (inverseImageRing f R.obj))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
    [PreservesFiniteLimits (inverseImagePushforward f R)]
    [PreservesFiniteColimits (inverseImagePushforward f R)] (hf : Topology.IsInducing f)
    (A B : DerivedCategory (SheafOfModules.{u} (inverseImageRing f R.obj))) :
    Function.Bijective
      (fun φ : A ⟶ B => (inverseImagePushforward f R).mapDerivedCategory.map φ) := by
  let adj := inverseImageModulesAdjunction f R
  have : IsIso adj.counit := by
    suffices ∀ N, IsIso (adj.counit.app N) from NatIso.isIso_of_isIso_app _
    exact fun N => isIso_inverseImageModulesAdjunction_counit N hf
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} (inverseImageRing f R.obj))
        (ComplexShape.up ℤ)) DerivedCategory.Q (𝟭 _) := ⟨Functor.rightUnitor _⟩
  have : PreservesFiniteLimits (inverseImagePushforward f R ⋙ inverseImageModules f R) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (inverseImagePushforward f R ⋙ inverseImageModules f R) :=
    comp_preservesFiniteColimits _ _
  let e : (inverseImagePushforward f R).mapDerivedCategory ⋙
      (inverseImageModules f R).mapDerivedCategory ≅ 𝟭 _ :=
    (Functor.mapDerivedComp _ _).symm ≪≫ Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((inverseImagePushforward f R ⋙ inverseImageModules f R).mapHomologicalComplex _ ⋙
        DerivedCategory.Q) DerivedCategory.Q _ _
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex (asIso adj.counit) _ ≪≫
        Functor.mapHomologicalComplexIdIso _ _) DerivedCategory.Q ≪≫ Functor.leftUnitor _)
  have := adj.mapDerived.isIso_counit_of_iso e
  exact (adj.mapDerived.fullyFaithfulROfIsIsoCounit).map_bijective A B

section EmbeddingImage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R')] [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]

/-- **`N ↦ f_*(T ⊗ N)` is fully faithful on bounded complexes.** -/
theorem bijective_map_embeddingImage (hf : Topology.IsClosedEmbedding f) (hflat : T.IsStalkFlat)
    (h : IsKashiwaraNear T) (A B : DerivedCategory (SheafOfModules.{u} R'))
    (hB : DerivedCategory.TStructure.t.bounded B) :
    Function.Bijective (fun φ : A ⟶ B => T.embeddingImage.mapDerivedCategory.map φ) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (inverseImageRing f R.obj))
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImagePushforward R hf
  let e := Functor.mapDerivedComp T.sheafTensorOnSheaves (inverseImagePushforward f R)
  have hcomp := (bijective_map_inverseImagePushforward hf.isInducing _ _).comp
    (h.bijective_map_sheafTensor A B hB)
  have : (fun φ : A ⟶ B => T.embeddingImage.mapDerivedCategory.map φ) =
      (Iso.homCongr (e.app A).symm (e.app B).symm) ∘ fun φ =>
        (T.sheafTensorOnSheaves.mapDerivedCategory ⋙
          (inverseImagePushforward f R).mapDerivedCategory).map φ := funext fun φ => by
    simp [Iso.homCongr]
    exact (NatIso.naturality_2 e φ).symm
  rw [this]
  exact (Iso.homCongr _ _).bijective.comp hcomp

end EmbeddingImage

end SatakeTheory.ClosedImmersion

end

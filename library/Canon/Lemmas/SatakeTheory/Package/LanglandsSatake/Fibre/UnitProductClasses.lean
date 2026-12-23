import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionProductUnits

/-!
# Classes of a factor on external products of units

Let `ι` carry `1` to `1 ⊠ 1`, from the functions of a point pulled back to a product to the
external product of their inverse images to the factors. Then a class of a factor times the unit
of the other corresponds under `ι` to the class pulled back along the projection.

## Main results

* `LanglandsSatake.exists_natTrans_fst`, `LanglandsSatake.exists_natTrans_snd`.
* `LanglandsSatake.gradedPre_gradedMap_fst`, `LanglandsSatake.gradedPre_gradedMap_snd`.
-/

noncomputable section

universe w w' v v' u u'

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits TopologicalSpace Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Formal

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A] {B : Type u'}
  [Category.{v'} B] [Abelian B] [HasExt.{w'} B] {F G : A ⥤ B} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- Classes that correspond through `γ` correspond through `γ ≫ θ`, for a natural `θ`. -/
theorem gradedPre_gradedMap_comp_natTrans (θ : F ⟶ G) {O : A} {R : B} (γ : R ⟶ F.obj O)
    {C : ∀ n, Ext.{w} O O n} {C₁ : ∀ n, Ext.{w'} R R n}
    (h : gradedPre γ (LanglandsSatake.gradedMap F C) = gradedPost C₁ γ) :
    gradedPre (γ ≫ θ.app O) (LanglandsSatake.gradedMap G C) = gradedPost C₁ (γ ≫ θ.app O) := by
  rw [← gradedPre_gradedPre, ← gradedMap_naturality θ C, ← gradedPre_gradedPost, h,
    gradedPost_gradedPost]

end Formal

variable {k : Type u} [Field k] [CharZero k] {X Y T : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth T.hom]

variable [Smooth (X ⨯ Y).hom] {a : X ⟶ T} {b : Y ⟶ T} {r : X ⨯ Y ⟶ T}
  {ι : (modulePullback r).obj (structureModule T) ⟶
    ((externalProduct X Y).obj ((modulePullback a).obj (structureModule T))).obj
      ((modulePullback b).obj (structureModule T))}
  (hι : Carries r ι (oneSection T ⊤) ((externalPairing X Y _ _).app (a.left ⁻¹ᵁ ⊤) (b.left ⁻¹ᵁ ⊤)
    (transferUnitOn a (structureModule T) le_rfl (oneSection T ⊤))
    (transferUnitOn b (structureModule T) le_rfl (oneSection T ⊤))))

include hι

/-- `ι` is a natural map from the inverse image along the first projection. -/
theorem exists_natTrans_fst {e : prod.fst ≫ a = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback prod.fst).obj ((modulePullback a).obj (structureModule T))}
    (hγ : IsPullbackComposition e (structureModule T) γ) :
    ∃ θ : modulePullback (prod.fst : X ⨯ Y ⟶ X) ⟶
        (externalProduct X Y).flip.obj ((modulePullback b).obj (structureModule T)),
      ι = γ ≫ θ.app ((modulePullback a).obj (structureModule T)) := by
  obtain ⟨κ, hκ⟩ := exists_fstProductIso X Y
    (N := (modulePullback b).obj (structureModule T)) (transferPullbackEvalIso b).symm
  refine ⟨κ.hom, Carries.hom_ext (isGeneratedBy_one T) ?_⟩
  rintro _ rfl
  let m := transferUnitOn a (structureModule T) le_rfl (oneSection T ⊤)
  have hn : (transferPullbackEvalIso b).symm.hom.val.app (op ⊤) (oneSection Y ⊤) =
      transferUnitOn b (structureModule T) le_rfl (oneSection T ⊤) :=
    transferPullbackEvalIso_inv_one b (W := ⊤) (V := ⊤) le_top
  have h₀ : Carries (prod.fst : X ⨯ Y ⟶ X) (κ.hom.app _) m
      ((externalPairing X Y _ _).app (a.left ⁻¹ᵁ ⊤) (b.left ⁻¹ᵁ ⊤) m
        (transferUnitOn b (structureModule T) le_rfl (oneSection T ⊤))) :=
    Eq.mp (congrArg (fun n => Carries (prod.fst : X ⨯ Y ⟶ X) (κ.hom.app _) m
      ((externalPairing X Y _ _).app (a.left ⁻¹ᵁ ⊤) ⊤ m n)) hn) (hκ _ _ m)
  have h := Carries.comp hγ (carries_id a (structureModule T) (oneSection T ⊤)) h₀
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨_, _, hι, h⟩

/-- `ι` is a natural map from the inverse image along the second projection. -/
theorem exists_natTrans_snd {e : prod.snd ≫ b = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback prod.snd).obj ((modulePullback b).obj (structureModule T))}
    (hγ : IsPullbackComposition e (structureModule T) γ) :
    ∃ θ : modulePullback (prod.snd : X ⨯ Y ⟶ Y) ⟶
        (externalProduct X Y).obj ((modulePullback a).obj (structureModule T)),
      ι = γ ≫ θ.app ((modulePullback b).obj (structureModule T)) := by
  obtain ⟨lam, hlam⟩ := exists_sndProductIso X Y
    (M := (modulePullback a).obj (structureModule T)) (transferPullbackEvalIso a).symm
  refine ⟨lam.hom, Carries.hom_ext (isGeneratedBy_one T) ?_⟩
  rintro _ rfl
  let n := transferUnitOn b (structureModule T) le_rfl (oneSection T ⊤)
  have hm : (transferPullbackEvalIso a).symm.hom.val.app (op ⊤) (oneSection X ⊤) =
      transferUnitOn a (structureModule T) le_rfl (oneSection T ⊤) :=
    transferPullbackEvalIso_inv_one a (W := ⊤) (V := ⊤) le_top
  have h₀ : Carries (prod.snd : X ⨯ Y ⟶ Y) (lam.hom.app _) n
      ((externalPairing X Y _ _).app (a.left ⁻¹ᵁ ⊤) (b.left ⁻¹ᵁ ⊤)
        (transferUnitOn a (structureModule T) le_rfl (oneSection T ⊤)) n) :=
    Eq.mp (congrArg (fun m => Carries (prod.snd : X ⨯ Y ⟶ Y) (lam.hom.app _) n
      ((externalPairing X Y _ _).app ⊤ (b.left ⁻¹ᵁ ⊤) m n)) hm) (hlam _ _ n)
  have h := Carries.comp hγ (carries_id b (structureModule T) (oneSection T ⊤)) h₀
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨_, _, hι, h⟩

section Classes

variable [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- **A class of the first factor times the unit is the class pulled back along the projection.** -/
theorem gradedPre_gradedMap_fst [PreservesFiniteLimits (modulePullback (prod.fst : X ⨯ Y ⟶ X))]
    [PreservesFiniteColimits (modulePullback (prod.fst : X ⨯ Y ⟶ X))] {e : prod.fst ≫ a = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback prod.fst).obj ((modulePullback a).obj (structureModule T))}
    (hγ : IsPullbackComposition e (structureModule T) γ)
    {C : ∀ n, Ext ((modulePullback a).obj (structureModule T))
      ((modulePullback a).obj (structureModule T)) n}
    {C₁ : ∀ n, Ext ((modulePullback r).obj (structureModule T))
      ((modulePullback r).obj (structureModule T)) n}
    (hC : gradedPre γ (LanglandsSatake.gradedMap (modulePullback (prod.fst : X ⨯ Y ⟶ X)) C) =
        gradedPost C₁ γ) :
    gradedPre ι (LanglandsSatake.gradedMap ((externalProduct X Y).flip.obj
      ((modulePullback b).obj (structureModule T))) C) = gradedPost C₁ ι := by
  obtain ⟨θ, rfl⟩ := exists_natTrans_fst hι hγ
  exact gradedPre_gradedMap_comp_natTrans θ γ hC

omit [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- **A class of the second factor times the unit is the class pulled back along the
projection.** -/
theorem gradedPre_gradedMap_snd [PreservesFiniteLimits (modulePullback (prod.snd : X ⨯ Y ⟶ Y))]
    [PreservesFiniteColimits (modulePullback (prod.snd : X ⨯ Y ⟶ Y))] {e : prod.snd ≫ b = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback prod.snd).obj ((modulePullback b).obj (structureModule T))}
    (hγ : IsPullbackComposition e (structureModule T) γ)
    {D : ∀ n, Ext ((modulePullback b).obj (structureModule T))
      ((modulePullback b).obj (structureModule T)) n}
    {D₁ : ∀ n, Ext ((modulePullback r).obj (structureModule T))
      ((modulePullback r).obj (structureModule T)) n}
    (hD : gradedPre γ (LanglandsSatake.gradedMap (modulePullback (prod.snd : X ⨯ Y ⟶ Y)) D) =
        gradedPost D₁ γ) :
    gradedPre ι (LanglandsSatake.gradedMap ((externalProduct X Y).obj
      ((modulePullback a).obj (structureModule T))) D) = gradedPost D₁ ι := by
  obtain ⟨θ, rfl⟩ := exists_natTrans_snd hι hγ
  exact gradedPre_gradedMap_comp_natTrans θ γ hD

end Classes

end SatakePackage.LanglandsSatake

end

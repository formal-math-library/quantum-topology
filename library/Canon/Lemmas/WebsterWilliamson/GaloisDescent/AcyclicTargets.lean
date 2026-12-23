import Canon.Lemmas.WebsterWilliamson.GaloisDescent.DerivedFullyFaithful
import Canon.Lemmas.WebsterWilliamson.UniversalTransitions

/-!
# Maps from inverse images to acyclic objects

Let `G` be an exact functor of abelian categories with a right adjoint `F`. If a complex has no maps
to the direct image `F V` of an acyclic object `V`, then its inverse image has no maps to `V`.

## Main results

* `CategoryTheory.Adjunction.eq_zero_of_acyclic`
* `CategoryTheory.eq_zero_of_mono`: the maps to a subobject.
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace CategoryTheory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A complex without maps to the quotients of an object has no maps to its subobjects. -/
theorem eq_zero_of_mono {K : Plus A} {X Y : A} (j : X ⟶ Y) [Mono j]
    (h : ∀ ⦃Z : A⦄ (p : Y ⟶ Z), Epi p → ∀ (i : ℤ) (f : K ⟶ (Plus.singleFunctor A i).obj Z), f = 0)
    {i : ℤ} (f : K ⟶ (Plus.singleFunctor A i).obj X) : f = 0 := by
  have h' (Z : A) (p : Y ⟶ Z) (hp : Epi p) (i : ℤ) (f : K.obj ⟶ (singleFunctor A i).obj Z) :
      f = 0 :=
    congr(($(h p hp i ⟨f⟩)).hom)
  exact ObjectProperty.hom_ext _ (Supplements.Towers.eq_zero_of_comp_singleFunctor_map (τ := j)
    (fun i _ ↦ ((singleFunctor A i).map_isZero (isZero_kernel_of_mono j)).eq_of_tgt _ _)
      (h' _ (cokernel.π j) inferInstance) (h' _ (𝟙 Y) inferInstance i _))

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [EnoughInjectives B]
  {F : B ⥤ A} [F.Additive] {P : ObjectProperty B} [P.IsClosedUnderQuotients]
  (h₁ : ∀ I : B, Injective I → P I)
  (h₂ : ∀ S : ShortComplex B, S.ShortExact → P S.X₁ → Epi (F.map S.g))

include h₁ h₂

/-- The right derived functor of `F` has the value `F X` at an acyclic object `X`. -/
theorem Functor.nonempty_rightDerivedFunctorPlus_singleFunctor_iso [PreservesFiniteLimits F] {X : B}
    (hX : P X) (i : ℤ) : Nonempty (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B i).obj X) ≅
      (Plus.singleFunctor A i).obj (F.obj X)) := by
  have hP {X : B} (hX : P X) : F.adaptedQuotients X := fun S hS p _ ↦ h₂ S hS (P.prop_of_epi p hX)
  have hF : F.IsAcyclicClass F.adaptedQuotients :=
    Functor.isAcyclicClass_adaptedQuotients fun I hI ↦ hP (h₁ I hI)
  let L : CochainComplex.Plus B := ⟨(HomologicalComplex.single B (.up ℤ) i).obj X, i, inferInstance⟩
  have : IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient B).obj L)) :=
    hF.isIso_rightDerivedFunctorPlusUnit_app L fun j ↦ by
      by_cases hj : j = i
      · subst hj
        exact hF.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) j X).symm (hP hX)
      · exact hF.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj)
  let e : (Plus.singleFunctor B i).obj X ≅
      Plus.Qh.obj ((HomotopyCategory.Plus.quotient B).obj L) :=
    Plus.ι.preimageIso ((singleFunctorIsoCompQ B i).app X ≪≫ (quotientCompQhIso B).symm.app _)
  exact ⟨F.rightDerivedFunctorPlus.mapIso e ≪≫ (asIso (F.rightDerivedFunctorPlusUnit.app
    ((HomotopyCategory.Plus.quotient B).obj L))).symm ≪≫ Plus.ι.preimageIso
      ((quotientCompQhIso A).app _ ≪≫ Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) i).app X) ≪≫
          (singleFunctorIsoCompQ A i).symm.app _)⟩

/-- Let `F` be the right adjoint of an exact functor. If a complex has no maps to the direct image
of an acyclic object, then its inverse image has no maps to this object. -/
theorem Adjunction.eq_zero_of_acyclic {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : G ⊣ F) {X : B} (hX : P X) {i : ℤ} {K : Plus A}
    (h : ∀ f : K ⟶ (Plus.singleFunctor A i).obj (F.obj X), f = 0)
    (f : G.mapDerivedPlus.obj K ⟶ (Plus.singleFunctor B i).obj X) : f = 0 := by
  have : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits F := PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} F
  obtain ⟨e⟩ := F.nonempty_rightDerivedFunctorPlus_singleFunctor_iso h₁ h₂ hX i
  refine (adj.derivedPlus.homEquiv _ _).injective ((cancel_mono e.hom).1 ?_)
  rw [h (_ ≫ e.hom), h (_ ≫ e.hom)]

end CategoryTheory

namespace WebsterWilliamson.Adic

variable {A : Type*} [Category* A] [Abelian A] {c : ℕ} {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory B] [EnoughInjectives B] {G : PowerSystem A c ⥤ B} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] {F : B ⥤ PowerSystem A c} [F.Additive]
  (adj : G ⊣ F) {P : ObjectProperty B} [P.IsClosedUnderQuotients]
  (h₁ : ∀ I : B, Injective I → P I)
  (h₂ : ∀ S : ShortComplex B, S.ShortExact → P S.X₁ → Epi (F.map S.g))

include adj h₁ h₂ in
/-- Let the transition maps of a complex be universal. Then its inverse image has no maps to the
acyclic objects such that the transition maps of their direct images are zero. -/
theorem HasUniversalTransitions.eq_zero_of_acyclic {K : Plus (PowerSystem A c)}
    (hK : HasUniversalTransitions K.obj) {X : B} (hX : P X) (hX' : HasZeroTransitions (F.obj X).obj)
    {i : ℤ} (f : G.mapDerivedPlus.obj K ⟶ (Plus.singleFunctor B i).obj X) : f = 0 :=
  adj.eq_zero_of_acyclic h₁ h₂ hX
    (fun f ↦ ObjectProperty.hom_ext _ (hasUniversalTransitions_iff.1 hK _ i hX' f.hom)) f

end WebsterWilliamson.Adic

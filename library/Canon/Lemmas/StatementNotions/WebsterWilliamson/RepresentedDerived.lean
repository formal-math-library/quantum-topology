import Canon.Lemmas.MicrolocalSheaf.Derived.Model
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.UniversalElement
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The cohomology of the derived functor of a represented functor

Let `P` represent an additive functor `G ⋙ U` with values in modules, where `U` is exact. Then the
maps of degree `j` from `P` to a complex are the cohomology of the right derived functor of `G` in
degree `j`, after the functor `U`.

## Main results

* `StatementNotions.WebsterWilliamson.bijective_map_derivedSingleClass`: the universal element of `P`
  has a class in the cohomology of the right derived functor, which is universal.
* `StatementNotions.WebsterWilliamson.exists_shiftedHom_equiv`: maps from `P` are this cohomology.
* `StatementNotions.WebsterWilliamson.exists_shiftedHom_linearEquiv`: the case of representations.
-/

open CategoryTheory Limits DerivedCategory HomologicalComplex

noncomputable section

universe u w

namespace StatementNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (G : A ⥤ B) [G.Additive] (j : ℤ)

/-- The values of an additive functor are the cohomology of the values on complexes with one
object. -/
def singleClass : G ⟶ single A (.up ℤ) j ⋙ G.mapHomologicalComplex (.up ℤ) ⋙
    homologyFunctor B (.up ℤ) j where
  app P := (singleObjHomologySelfIso (.up ℤ) j (G.obj P)).inv ≫
    homologyMap ((singleMapHomologicalComplex G (.up ℤ) j).inv.app P) j
  naturality P Q f := by
    have h := (singleMapHomologicalComplex G (.up ℤ) j).inv.naturality f
    have h' := singleObjHomologySelfIso_inv_naturality (.up ℤ) j (G.map f)
    have h'' := congrArg (fun g ↦ homologyMap g j) h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h'.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((homologyMap_comp _ _ _).symm.trans
        (h''.trans (homologyMap_comp _ _ _)))).trans (Category.assoc _ _ _).symm)))

instance (P : A) : IsIso ((singleClass G j).app P) := by
  let i := (homologyFunctor B (.up ℤ) j).mapIso ((singleMapHomologicalComplex G (.up ℤ) j).app P)
  exact ((singleObjHomologySelfIso (.up ℤ) j (G.obj P)).symm ≪≫ i.symm).isIso_hom

variable {G j}

/-- On cohomology, a map from a complex with one object induces the map of this object to the
cycles. -/
theorem exists_singleClass_app_comp {P : A} {K : CochainComplex A ℤ}
    (m : (single A (.up ℤ) j).obj P ⟶ K) :
    ∃ c : G.obj P ⟶ ((G.mapHomologicalComplex (.up ℤ)).obj K).cycles j,
      (singleClass G j).app P ≫
        (G.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor B (.up ℤ) j).map m = c ≫ homologyπ _ j ∧
      c ≫ iCycles _ j = G.map ((singleObjXSelf (.up ℤ) j P).inv ≫ m.f j) := by
  let s : (single B (.up ℤ) j).obj (G.obj P) ⟶
    (G.mapHomologicalComplex (.up ℤ)).obj ((single A (.up ℤ) j).obj P) :=
    (singleMapHomologicalComplex G (.up ℤ) j).inv.app P
  let φ := s ≫ (G.mapHomologicalComplex (.up ℤ)).map m
  have hs : s.f j = (singleObjXSelf (.up ℤ) j (G.obj P)).hom ≫
    G.map (singleObjXSelf (.up ℤ) j P).inv := singleMapHomologicalComplex_inv_app_self ..
  refine ⟨(singleObjCyclesSelfIso (.up ℤ) j (G.obj P)).inv ≫ cyclesMap φ j, ?_, ?_⟩
  · rw [Category.assoc, ← homologyπ_naturality, singleObjCyclesSelfIso_inv_homologyπ_assoc]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homologyMap_comp _ _ _).symm)
  · rw [Category.assoc, cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc]
    refine (congrArg (_ ≫ ·) (congrArg (· ≫ G.map (m.f j)) hs)).trans ?_
    simp

variable {R : Type*} [Ring R] (U : B ⥤ ModuleCat.{w} R) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] {P : A} {e : U.obj (G.obj P)}
  (he : ∀ X, Function.Bijective fun f : P ⟶ X ↦ U.map (G.map f) e)

include he in
/-- Let `e` be a universal element of an additive functor on `P`. Every cohomology class of the
values on a complex is the image of the class of `e` under a map of complexes. -/
theorem exists_map_singleClass_eq (K : CochainComplex A ℤ)
    (y : U.obj (((G.mapHomologicalComplex (.up ℤ)).obj K).homology j)) :
    ∃ m : (single A (.up ℤ) j).obj P ⟶ K,
      U.map ((G.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor B (.up ℤ) j).map m)
        (U.map ((singleClass G j).app P) e) = y := by
  have hU {X Y Z : B} (a : X ⟶ Y) (b : Y ⟶ Z) (x : U.obj X) :
      U.map (a ≫ b) x = U.map b (U.map a x) := ConcreteCategory.congr_hom (U.map_comp a b) x
  let L := (G.mapHomologicalComplex (.up ℤ)).obj K
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (U.map (L.homologyπ j))).1 inferInstance y
  obtain ⟨f, hf⟩ := (he (K.X j)).2 (U.map (L.iCycles j) z)
  have hf' : f ≫ K.d j (j + 1) = 0 := (he _).1 <| by
    have h : U.map (G.map (f ≫ K.d j (j + 1))) e = U.map (L.iCycles j ≫ L.d j (j + 1)) z :=
      (congr(U.map $(G.map_comp f (K.d j (j + 1))) e)).trans
        ((hU _ _ _).trans ((congrArg (U.map (L.d j (j + 1))) hf).trans (hU _ _ _).symm))
    have h' : U.map (G.map (0 : P ⟶ K.X (j + 1))) e = 0 := by
      rw [G.map_zero, U.map_zero]
      rfl
    refine h.trans (Eq.trans ?_ h'.symm)
    rw [L.iCycles_d, U.map_zero]
    rfl
  let m : (single A (.up ℤ) j).obj P ⟶ K := mkHomFromSingle f fun i hi ↦ by
    obtain rfl : j + 1 = i := hi
    exact hf'
  obtain ⟨c, hc, hc'⟩ := exists_singleClass_app_comp (G := G) m
  rw [show (singleObjXSelf (.up ℤ) j P).inv ≫ m.f j = f by simp [m]] at hc'
  refine ⟨m, ((hU _ _ _).symm.trans congr(U.map $hc e)).trans ((hU _ _ _).trans
    (congrArg (U.map (L.homologyπ j)) ?_))⟩
  refine (ModuleCat.mono_iff_injective (U.map (L.iCycles j))).1 inferInstance ?_
  exact ((hU _ _ _).symm.trans congr(U.map $hc' e)).trans hf

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (G j)

/-- The cohomology of the values of an additive functor on a complex maps to that of its right
derived functor. -/
def derivedClass : CochainComplex.Plus.ι A ⋙ G.mapHomologicalComplex (.up ℤ) ⋙
      homologyFunctor B (.up ℤ) j ⟶
    Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j where
  app K := (HomotopyCategory.homologyFunctorFactors B (.up ℤ) j).inv.app
      ((G.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (homologyFunctorFactorsh B j).inv.app _ ≫ (Plus.homologyFunctor B j).map
      (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj K))
  naturality K L f := by
    have h := (HomotopyCategory.homologyFunctorFactors B (.up ℤ) j).inv.naturality
      ((G.mapHomologicalComplex (.up ℤ)).map f.hom)
    have h' := (homologyFunctorFactorsh B j).inv.naturality
      ((HomotopyCategory.quotient B _).map ((G.mapHomologicalComplex (.up ℤ)).map f.hom))
    have h'' := congrArg (Plus.homologyFunctor B j).map
      (G.rightDerivedFunctorPlusUnit.naturality ((HomotopyCategory.Plus.quotient A).map f))
    rw [Functor.map_comp, Functor.map_comp] at h''
    exact ((CommSq.mk h.symm).horiz_comp
      ((CommSq.mk h'.symm).horiz_comp (CommSq.mk h''.symm))).w.symm

/-- The cohomology of a right derived functor on an object in degree `j`. -/
def derivedSingleClass : G ⟶
    Plus.singleFunctor A j ⋙ G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j where
  app P := (singleClass G j).app P ≫
    (derivedClass G j).app ⟨(single A (.up ℤ) j).obj P, j, inferInstance⟩
  naturality P Q f := by
    let S (X : A) : CochainComplex.Plus A := ⟨(single A (.up ℤ) j).obj X, j, inferInstance⟩
    have h := (derivedClass G j).naturality
      (ObjectProperty.homMk ((single A (.up ℤ) j).map f) : S P ⟶ S Q)
    exact ((CommSq.mk ((singleClass G j).naturality f).symm).horiz_comp (CommSq.mk h.symm)).w.symm

omit [HasDerivedCategory B] in
variable (A) in
/-- Bounded below complexes are isomorphic to complexes of injectives in the derived category. -/
theorem exists_injective_iso (E : DerivedCategory.Plus A) :
    ∃ K : CochainComplex.Plus A, (∀ n, Injective (K.obj.X n)) ∧ Nonempty (Plus.Q.obj K ≅ E) := by
  let L := (Plus.modelFunctor A).objPreimage E
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L
  exact ⟨⟨K.obj.as, (HomotopyCategory.plus_quotient_obj_iff _).1 K.property⟩,
    fun n ↦ (L.obj.as.X n).property, ⟨(Plus.modelFunctor A).objObjPreimageIso E⟩⟩

variable {G j}

theorem isIso_derivedClass_app {K : CochainComplex.Plus A} (hK : ∀ n, Injective (K.obj.X n)) :
    IsIso ((derivedClass G j).app K) := by
  have h : IsIso (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj K)) :=
    G.isIso_rightDerivedUnit_of_injective hK
  exact ((HomotopyCategory.homologyFunctorFactors B (.up ℤ) j).symm.app _ ≪≫
    (homologyFunctorFactorsh B j).symm.app _ ≪≫
      (Plus.homologyFunctor B j).mapIso (asIso (G.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj K)))).isIso_hom

theorem isIso_derivedSingleClass_app (I : A) [Injective I] :
    IsIso ((derivedSingleClass G j).app I) := by
  have h : IsIso ((derivedClass G j).app ⟨(single A (.up ℤ) j).obj I, j, inferInstance⟩) := by
    refine isIso_derivedClass_app fun n ↦ ?_
    by_cases hn : n = j
    · subst hn
      exact Injective.of_iso (singleObjXSelf (.up ℤ) n I).symm inferInstance
    · exact (isZero_single_obj_X (.up ℤ) j I n hn).injective
  exact (asIso ((singleClass G j).app I) ≪≫ @asIso _ _ _ _ _ h).isIso_hom

include he in
/-- **An object that represents a functor represents its right derived functor.** Let `e` be a
universal element of an additive functor on `P`. Then its class is a universal element of the
cohomology of the right derived functor. -/
theorem bijective_map_derivedSingleClass (E : DerivedCategory.Plus A) :
    Function.Bijective fun f : (Plus.singleFunctor A j).obj P ⟶ E ↦
      (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).map f
        (U.map ((derivedSingleClass G j).app P) e) := by
  let := G.rightDerivedPlusCommShift
  have := G.isTriangulated_rightDerivedFunctorPlus
  have h : (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).IsHomological := by
    have h : (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).IsHomological := inferInstance
    exact ⟨fun T hT ↦ (h.exact T hT).map U⟩
  have hU {X Y Z : B} (a : X ⟶ Y) (b : Y ⟶ Z) (x : U.obj X) :
      U.map (a ≫ b) x = U.map b (U.map a x) := ConcreteCategory.congr_hom (U.map_comp a b) x
  refine HasUniversalElement.bijective_of_surjective _ (fun E x ↦ ?_) (fun f hf ↦ ?_) E
  · obtain ⟨K, hK, ⟨i⟩⟩ := exists_injective_iso A E
    have hK' := isIso_derivedClass_app (G := G) (j := j) hK
    let S : CochainComplex.Plus A := ⟨(single A (.up ℤ) j).obj P, j, inferInstance⟩
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (U.map ((derivedClass G j).app K))).2
      ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).map i.inv x)
    obtain ⟨m, rfl⟩ := exists_map_singleClass_eq U he K.obj y
    let m' : S ⟶ K := ObjectProperty.homMk m
    have h₁ : (derivedSingleClass G j).app P ≫
        (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).map (Plus.Q.map m') =
      (singleClass G j).app P ≫ (G.mapHomologicalComplex (.up ℤ) ⋙
        homologyFunctor B (.up ℤ) j).map m ≫ (derivedClass G j).app K :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((derivedClass G j).naturality m').symm)
    have h₂ := (hU _ _ e).symm.trans (congr(U.map $h₁ e).trans ((hU _ _ _).trans (hU _ _ _)))
    refine ⟨Plus.Q.map m' ≫ i.hom, ?_⟩
    refine (congr($((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).map_comp
      (Plus.Q.map m') i.hom) (U.map ((derivedSingleClass G j).app P) e))).trans ?_
    refine (congrArg ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).map i.hom)
      (h₂.trans hy)).trans ?_
    exact ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).mapIso i).inv_hom_id_apply x
  · obtain ⟨g, rfl⟩ : ∃ g, (Plus.singleFunctor A j).map g = f := by
      obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor A j).map_surjective (Plus.ι.map f)
      exact ⟨g, Plus.ι.map_injective hg⟩
    have h₁ := isIso_derivedSingleClass_app (G := G) (j := j) (Injective.under P)
    have h₂ {X : A} (q : P ⟶ X) : U.map ((derivedSingleClass G j).app X) (U.map (G.map q) e) =
        (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U).map
          ((Plus.singleFunctor A j).map q) (U.map ((derivedSingleClass G j).app P) e) :=
      (hU _ _ e).symm.trans (congr(U.map $((derivedSingleClass G j).naturality q) e).trans
        (hU _ _ e))
    have h₃ : g ≫ Injective.ι P = Injective.ι P := (he _).1 <|
      (ConcreteCategory.bijective_of_isIso (U.map
        ((derivedSingleClass G j).app (Injective.under P)))).1 <| by
      refine (h₂ _).trans (Eq.trans ?_ (h₂ _).symm)
      rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact congrArg _ hf
    rw [(cancel_mono (Injective.ι P)).1 (h₃.trans (Category.id_comp _).symm),
      CategoryTheory.Functor.map_id]

section ShiftedHom

omit [EnoughInjectives A]

variable {E E' : DerivedCategory.Plus A}

/-- A map from an object in degree `j`, as a map of degree `j` from the object in degree zero. -/
def toShiftedHom (f : (Plus.singleFunctor A j).obj P ⟶ E) :
    ShiftedHom ((singleFunctor A 0).obj P) (Plus.ι.obj E) j :=
  ((singleFunctors A).shiftIso j 0 j (add_zero j)).inv.app P ≫ (Plus.ι.map f)⟦j⟧'

theorem bijective_toShiftedHom :
    Function.Bijective (toShiftedHom : ((Plus.singleFunctor A j).obj P ⟶ E) → _) :=
  (((singleFunctors A).shiftIso j 0 j (add_zero j)).app P).homFromEquiv.bijective.comp
    (((shiftEquiv (DerivedCategory A) j).fullyFaithfulFunctor.map_bijective
      ((singleFunctor A j).obj P) (Plus.ι.obj E)).comp
        (TStructure.t.plus.fullyFaithfulι.map_bijective _ _))

theorem toShiftedHom_add (f g : (Plus.singleFunctor A j).obj P ⟶ E) :
    toShiftedHom (f + g) = toShiftedHom f + toShiftedHom g :=
  (congrArg (_ ≫ ·) ((congrArg (shiftFunctor _ j).map (Plus.ι.map_add (f := f) (g := g))).trans
    ((shiftFunctor (DerivedCategory A) j).map_add (f := Plus.ι.map f) (g := Plus.ι.map g)))).trans
      (Preadditive.comp_add _ _ _ _ _ _)

theorem toShiftedHom_comp (f : (Plus.singleFunctor A j).obj P ⟶ E) (g : E ⟶ E') :
    toShiftedHom (f ≫ g) = toShiftedHom f ≫ (Plus.ι.map g)⟦j⟧' :=
  (congrArg (_ ≫ ·) ((congrArg (shiftFunctor _ j).map (Plus.ι.map_comp f g)).trans
    ((shiftFunctor (DerivedCategory A) j).map_comp (Plus.ι.map f) (Plus.ι.map g)))).trans
      (Category.assoc _ _ _).symm

theorem toShiftedHom_map_comp (θ : P ⟶ P) (f : (Plus.singleFunctor A j).obj P ⟶ E) :
    toShiftedHom ((Plus.singleFunctor A j).map θ ≫ f) =
      (singleFunctor A 0).map θ ≫ toShiftedHom f :=
  (toShiftedHom_comp _ f).trans <| (congrArg (· ≫ _)
    (((singleFunctors A).shiftIso j 0 j (add_zero j)).inv.naturality θ).symm).trans
      (Category.assoc _ _ _)

end ShiftedHom

include he in
/-- **Maps from an object that represents a functor are the cohomology of its derived functor.** The
operators on the values of `U` that fix an endomorphism of the object act in the same way. -/
theorem exists_shiftedHom_equiv {H : DerivedCategory.Plus A ⥤ B}
    (hH : H = G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j) :
    ∃ ε : ∀ E : DerivedCategory.Plus A,
      ShiftedHom ((singleFunctor A 0).obj P) (Plus.ι.obj E) j ≃+ U.obj (H.obj E),
    (∀ (E E' : DerivedCategory.Plus A) (f : E ⟶ E') x,
      ε E' (x ≫ (shiftFunctor _ j).map (Plus.ι.map f)) = U.map (H.map f) (ε E x)) ∧
    ∀ (α : U ⟶ U) (θ : P ⟶ P), U.map (G.map θ) e = α.app _ e → ∀ E x,
      ε E ((singleFunctor A 0).map θ ≫ x) = α.app _ (ε E x) := by
  subst hH
  let H := G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j ⋙ U
  have hH : H.Additive := inferInstance
  let T (E : DerivedCategory.Plus A) :=
    Equiv.ofBijective _ (bijective_toShiftedHom (P := P) (j := j) (E := E))
  let Φ (E : DerivedCategory.Plus A) :=
    Equiv.ofBijective _ (bijective_map_derivedSingleClass (j := j) U he E)
  have hΦ {E : DerivedCategory.Plus A} (f g : (Plus.singleFunctor A j).obj P ⟶ E) :
      Φ E (f + g) = Φ E f + Φ E g :=
    congr($(H.map_add (f := f) (g := g)) (U.map ((derivedSingleClass G j).app P) e))
  have hε {E : DerivedCategory.Plus A} (f : (Plus.singleFunctor A j).obj P ⟶ E) :
      (T E).symm.trans (Φ E) (toShiftedHom f) = Φ E f :=
    congrArg (Φ E) ((T E).symm_apply_apply f)
  refine ⟨fun E ↦ .mk' ((T E).symm.trans (Φ E)) fun x y ↦ ?_, fun E E' f x ↦ ?_,
    fun α θ hθ E x ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := bijective_toShiftedHom.2 x
    obtain ⟨g, rfl⟩ := bijective_toShiftedHom.2 y
    rw [← toShiftedHom_add, hε, hε, hε, hΦ]
  · obtain ⟨g, rfl⟩ := bijective_toShiftedHom.2 x
    rw [← toShiftedHom_comp]
    refine (hε _).trans (Eq.trans ?_ (congrArg (H.map f) (hε _).symm))
    exact congr($(H.map_comp g f) (U.map ((derivedSingleClass G j).app P) e))
  · obtain ⟨f, rfl⟩ := bijective_toShiftedHom.2 x
    rw [← toShiftedHom_map_comp]
    refine (hε _).trans (Eq.trans ?_ (congrArg (α.app _) (hε _).symm))
    have h₁ : U.map ((derivedSingleClass G j).app P) (U.map (G.map θ) e) =
        H.map ((Plus.singleFunctor A j).map θ) (U.map ((derivedSingleClass G j).app P) e) :=
      (congr($(U.map_comp _ _) e)).symm.trans
        (congr(U.map $((derivedSingleClass G j).naturality θ) e).trans congr($(U.map_comp _ _) e))
    have h₂ {X Y : B} (a : X ⟶ Y) (x : U.obj X) : U.map a (α.app X x) = α.app Y (U.map a x) :=
      congr($(α.naturality a) x).symm
    refine congr($(H.map_comp _ f) (U.map ((derivedSingleClass G j).app P) e)).trans ?_
    exact (congrArg (H.map f) (h₁.symm.trans ((congrArg _ hθ).trans (h₂ _ e)))).trans (h₂ _ _)

end Derived

/-- **Maps from an object that represents a functor to representations are the cohomology of its
derived functor.** An endomorphism of the object that acts on the universal element as an element of
the monoid acts as this element. -/
theorem exists_shiftedHom_linearEquiv {R : Type u} {Γ : Type*} [CommRing R] [Monoid Γ] {A : Type*}
    [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A] [EnoughInjectives A]
    [HasDerivedCategory (Rep.{w} R Γ)] {G : A ⥤ Rep.{w} R Γ} [G.Additive] [G.Linear R] {P : A}
    {e : G.obj P} (he : ∀ X, Function.Bijective fun f : P ⟶ X ↦ G.map f e) {j : ℤ}
    {H : DerivedCategory.Plus A ⥤ Rep.{w} R Γ}
    (hH : H = G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ j) {g : Γ} {θ : P ⟶ P}
    (hθ : G.map θ e = (G.obj P).ρ g e) :
    ∃ ε : ∀ E : DerivedCategory.Plus A,
        ShiftedHom ((singleFunctor A 0).obj P) (Plus.ι.obj E) j ≃ₗ[R] H.obj E,
      (∀ {E E' : DerivedCategory.Plus A} (f : E ⟶ E') x,
        ε E' (x ≫ (shiftFunctor _ j).map (Plus.ι.map f)) = (H.map f).hom (ε E x)) ∧
      ∀ E x, ε E ((singleFunctor A 0).map θ ≫ x) = (H.obj E).ρ g (ε E x) := by
  let U := forget₂ (Rep.{w} R Γ) (ModuleCat.{w} R)
  have h₁ : PreservesFiniteLimits U := inferInstance
  have h₂ : PreservesFiniteColimits U := inferInstance
  obtain ⟨ε, hε, hα⟩ := exists_shiftedHom_equiv (G := G) (j := j) (e := e) U he hH
  refine ⟨fun E ↦ { ε E with map_smul' := fun c x ↦ ?_ }, hε _ _, ?_⟩
  · have h := hα (c • 𝟙 U) (c • 𝟙 P) (by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
      rfl) E x
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp] at h
    exact h
  · exact hα
      { app V := ModuleCat.ofHom (V.ρ g)
        naturality V W f := ModuleCat.hom_ext (f.hom.isIntertwining' _).symm } θ hθ

end StatementNotions.WebsterWilliamson

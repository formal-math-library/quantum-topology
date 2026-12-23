import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.PointSheaves
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.SatakeTheory.Existence.Haar.TensorClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals
import Canon.Lemmas.SatakeTheory.OpenWindow.SmoothProducts

/-!
# Crystals of external products of two D-modules

Let complexes of D-modules on smooth schemes be compared with crystals.  A comparison takes external
products of two quasi-coherent D-modules to the tensor products of the pullbacks of their crystals
exactly when it does so on classes, and the class of a D-module pulls back with it along smooth
maps.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Chen, Geometric Representation Theory I, Lecture 11, Construction 4.1.

## Main definitions and results

* `SatakeTheory.externalDModule`: the external product of two quasi-coherent D-modules;
* `SatakeTheory.TakesExternalProducts`, `SatakeTheory.IsTensorOfCrystals`: its crystals;
* `SatakeTheory.TakesExternalProducts.dModuleClass_externalDModule`: on classes.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat
  LanglandsSatake
open ClassicalLanglands (dimensionLocus IsZeroOn)
open DerivedCategory (singleFunctor)
open DerivedGeometry.PerfectStacks (qcohTensorCategory)
open DerivedGeometry.Prestack (QCoh SheafClasses exists_sheafClass_eq isSymmetricMonoidal_qcoh
  pullbackClass pullbackClass_pullbackClass pullbackClass_sheafClass qcohProj schemeDeRham
  sheafClass sheafClass_eq_iff underlyingPullback underlyingPullback_id)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory

/-- **Tensor products are products of classes.** -/
theorem isTensorOf_iff_sheafClass {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {n : ℕ}
    {x : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌} {t : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsTensorOf (qcohProj Y) (fun i => (x i).1) t.1 ↔ sheafClass t = ∏ i, sheafClass (x i) := by
  let C := qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y)
  refine ⟨toSkeleton_eq_prod_of_isTensorOf (C := C), fun h => ?_⟩
  obtain ⟨w, hw⟩ := LanglandsTheory.RankOne.CyclicPicard.exists_isTensorOf (C := C) x
  have h' : sheafClass w = sheafClass t :=
    (toSkeleton_eq_prod_of_isTensorOf (C := C) hw).trans h.symm
  exact Operators.isTensorOf_of_iso (C := C) hw (sheafClass_eq_iff.1 h').some

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- The product of smooth separated schemes of finite type. -/
@[reducible] def smoothProd (X Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨X.obj ⨯ Y.obj, OpenWindow.smoothSeparatedFiniteType_prod X.property Y.property⟩

variable {X Y : (smoothSeparatedFiniteType k).FullSubcategory}

/-- The external product of quasi-coherent D-modules. -/
@[reducible]
def externalDModule (M : DModule X.obj) (N : DModule Y.obj) : DModule (smoothProd X Y).obj :=
  ⟨((externalProduct X.obj Y.obj).obj M.obj).obj N.obj,
    isQuasicoherentDModule_externalProduct X.obj Y.obj M.property N.property⟩

variable {M : DModule X.obj} {N : DModule Y.obj} {U : X.obj.left.Opens} {V : Y.obj.left.Opens}

/-- The pullback of crystals along a map of schemes. -/
@[reducible] def pullCrystal {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    (QCoh (schemePrestack Y).deRham : SSet.{u + 1}) ⟶ QCoh (schemePrestack X).deRham :=
  ClassicalPrestack.dmodPullback
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f))

/-- Objects of homotopy categories are vertices up to isomorphism. -/
theorem exists_nonempty_hoObj_iso {C : SSet.{u}} (x : hoFunctor.obj C) :
    ∃ c : C _⦋0⦌, Nonempty (hoObj c ≅ x) := by
  obtain ⟨c, hc⟩ := Truncated.HomotopyCategory.mk_surjective x
  exact ⟨c, ⟨eqToIso hc⟩⟩

/-- Pullback of classes of crystals along a map of schemes. -/
def pullCrystalClass {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    SheafClasses (schemePrestack Y).deRham →* SheafClasses (schemePrestack X).deRham :=
  pullbackClass ((schemeDeRham k).map f)

/-- The class of the pullback of a crystal. -/
theorem sheafClass_pullCrystal {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (F : (QCoh (schemePrestack Y).deRham : SSet.{u + 1}) _⦋0⦌) :
    sheafClass ((pullCrystal f).app _ F) = pullCrystalClass f (sheafClass F) :=
  (pullbackClass_sheafClass _ _).symm

/-- Pullback of classes along composites. -/
theorem pullCrystalClass_comp {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : SheafClasses (schemePrestack Z).deRham) :
    pullCrystalClass (f ≫ g) c = pullCrystalClass f (pullCrystalClass g c) := by
  refine Eq.trans ?_ (pullbackClass_pullbackClass _ _ c).symm
  exact congrArg (fun f => pullbackClass f c) ((schemeDeRham k).map_comp f g)

/-- Pullback of classes along identities. -/
theorem pullCrystalClass_id (X : Over (Spec (CommRingCat.of k)))
    (c : SheafClasses (schemePrestack X).deRham) : pullCrystalClass (𝟙 X) c = c := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  refine (congrArg (fun f => pullbackClass f (sheafClass x)) ((schemeDeRham k).map_id X)).trans
    ((pullbackClass_sheafClass _ x).trans ?_)
  exact congrArg (fun φ => sheafClass (φ.app (op ⦋0⦌) x)) (underlyingPullback_id _)

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}))

/-- The crystals of external products are tensor products of pullbacks. -/
structure TakesExternalProducts : Prop where
  /-- The crystals of the external product of two D-modules. -/
  isTensorOf {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (M : DModule X.obj)
    (N : DModule Y.obj) (m n : ℤ) (F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌)
    (G : (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1}) _⦋0⦌)
    (T : (QCoh (schemePrestack (smoothProd X Y).obj).deRham : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj F ≅ (E X).obj ((singleFunctor _ m).obj M)) →
    Nonempty (hoObj G ≅ (E Y).obj ((singleFunctor _ n).obj N)) →
    Nonempty (hoObj T ≅ (E (smoothProd X Y)).obj ((singleFunctor _ (m + n)).obj
      (externalDModule M N))) →
    IsTensorOf (qcohProj (schemePrestack (smoothProd X Y).obj).deRham)
      ![((pullCrystal prod.fst).app _ F).1, ((pullCrystal prod.snd).app _ G).1] T.1

/-- The crystals of a D-module in one degree are the tensor products of the pullbacks of those of
finitely many D-modules. -/
structure IsTensorOfCrystals {m : ℕ} {L : Fin m → (smoothSeparatedFiniteType k).FullSubcategory}
    (M : ∀ i, DModule (L i).obj) (e : Fin m → ℤ) {Z : (smoothSeparatedFiniteType k).FullSubcategory}
    (pr : ∀ i, Z.obj ⟶ (L i).obj) (N : DModule Z.obj) (d : ℤ) : Prop where
  /-- Crystals of the D-modules have a tensor product that is a crystal of `N`. -/
  isTensorOf (F : ∀ i, (QCoh (schemePrestack (L i).obj).deRham : SSet.{u + 1}) _⦋0⦌)
    (T : (QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ i, Nonempty (hoObj (F i) ≅ (E (L i)).obj ((singleFunctor _ (e i)).obj (M i)))) →
    Nonempty (hoObj T ≅ (E Z).obj ((singleFunctor _ d).obj N)) →
    IsTensorOf (qcohProj (schemePrestack Z.obj).deRham)
      (fun i => ((pullCrystal (pr i)).app _ (F i)).1) T.1

/-- Crystals of a D-module in one degree. -/
structure IsCrystalOfModule (M : DModule X.obj) (n : ℤ)
    (F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌) : Prop where
  nonempty_iso : Nonempty (hoObj F ≅ (E X).obj ((singleFunctor _ n).obj M))

theorem exists_isCrystalOfModule (M : DModule X.obj) (n : ℤ) : ∃ F, IsCrystalOfModule E M n F :=
  let ⟨F, h⟩ := exists_nonempty_hoObj_iso ((E X).obj ((singleFunctor _ n).obj M))
  ⟨F, ⟨h⟩⟩

/-- The class of the crystals of a D-module in one degree. -/
def dModuleClass (M : DModule X.obj) (n : ℤ) : SheafClasses (schemePrestack X.obj).deRham :=
  sheafClass (exists_isCrystalOfModule E M n).choose

variable {E}

/-- Crystals have the class of a D-module exactly when they are crystals of the D-module. -/
theorem sheafClass_eq_dModuleClass_iff
    {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    sheafClass F = dModuleClass E M n ↔
      Nonempty (hoObj F ≅ (E X).obj ((singleFunctor _ n).obj M)) := by
  obtain ⟨i⟩ := (exists_isCrystalOfModule E M n).choose_spec.nonempty_iso
  exact sheafClass_eq_iff.trans ⟨fun ⟨j⟩ => ⟨j ≪≫ i⟩, fun ⟨j⟩ => ⟨j ≪≫ i.symm⟩⟩

/-- The class of crystals of an external product. -/
theorem TakesExternalProducts.dModuleClass_externalDModule (hE : TakesExternalProducts E)
    (m n : ℤ) : dModuleClass E (externalDModule M N) (m + n) =
      pullCrystalClass prod.fst (dModuleClass E M m) *
        pullCrystalClass prod.snd (dModuleClass E N n) := by
  obtain ⟨F, hF⟩ := exists_nonempty_hoObj_iso ((E X).obj ((singleFunctor _ m).obj M))
  obtain ⟨G, hG⟩ := exists_nonempty_hoObj_iso ((E Y).obj ((singleFunctor _ n).obj N))
  obtain ⟨T, hT⟩ := exists_nonempty_hoObj_iso
    ((E (smoothProd X Y)).obj ((singleFunctor _ (m + n)).obj (externalDModule M N)))
  have h := hE.isTensorOf M N m n F G T hF hG hT
  rw [← sheafClass_eq_dModuleClass_iff.2 hF, ← sheafClass_eq_dModuleClass_iff.2 hG,
    ← sheafClass_eq_dModuleClass_iff.2 hT, ← sheafClass_pullCrystal,
    ← sheafClass_pullCrystal]
  refine (isTensorOf_iff_sheafClass (x := ![(pullCrystal prod.fst).app _ F,
    (pullCrystal prod.snd).app _ G]).1 ?_).trans (Fin.prod_univ_two _)
  convert h using 1
  exact funext (Fin.cases rfl fun i => by fin_cases i; rfl)

/-- Tensor products of crystals are products of classes. -/
theorem isTensorOfCrystals_iff {m : ℕ} {L : Fin m → (smoothSeparatedFiniteType k).FullSubcategory}
    {M : ∀ i, DModule (L i).obj} {e : Fin m → ℤ} {Z : (smoothSeparatedFiniteType k).FullSubcategory}
    {pr : ∀ i, Z.obj ⟶ (L i).obj} {N : DModule Z.obj} {d : ℤ} :
    IsTensorOfCrystals E M e pr N d ↔ dModuleClass E N d =
      ∏ i, pullCrystalClass (pr i) (dModuleClass E (M i) (e i)) := by
  have key (F : ∀ i, (QCoh (schemePrestack (L i).obj).deRham : SSet.{u + 1}) _⦋0⦌)
      (T : (QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1}) _⦋0⦌)
      (hF : ∀ i, Nonempty (hoObj (F i) ≅ (E (L i)).obj ((singleFunctor _ (e i)).obj (M i))))
      (hT : Nonempty (hoObj T ≅ (E Z).obj ((singleFunctor _ d).obj N))) :
      IsTensorOf (qcohProj (schemePrestack Z.obj).deRham)
        (fun i => ((pullCrystal (pr i)).app _ (F i)).1) T.1 ↔ dModuleClass E N d =
      ∏ i, pullCrystalClass (pr i) (dModuleClass E (M i) (e i)) := by
    rw [isTensorOf_iff_sheafClass, sheafClass_eq_dModuleClass_iff.2 hT]
    simp only [sheafClass_pullCrystal, sheafClass_eq_dModuleClass_iff.2 (hF _)]
  choose F hF using fun i =>
    exists_nonempty_hoObj_iso ((E (L i)).obj ((singleFunctor _ (e i)).obj (M i)))
  obtain ⟨T, hT⟩ := exists_nonempty_hoObj_iso ((E Z).obj ((singleFunctor _ d).obj N))
  exact ⟨fun h => (key F T hF hT).1 (h.isTensorOf F T hF hT),
    fun h => ⟨fun F T hF hT => (key F T hF hT).2 h⟩⟩

variable (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

include hloc hp in
/-- The class of the crystals of an inverse image along a smooth map. -/
theorem dModuleClass_transferDModule (f : Y.obj ⟶ X.obj) [Smooth f.left] (n : ℤ) :
    dModuleClass E ((transferDModule f).obj M) n =
      pullCrystalClass f (dModuleClass E M n) := by
  obtain ⟨f, rfl⟩ : ∃ g : Y ⟶ X, g.hom = f := ⟨⟨f⟩, rfl⟩
  obtain ⟨F, ⟨a⟩⟩ := exists_nonempty_hoObj_iso ((E X).obj ((singleFunctor _ n).obj M))
  rw [← sheafClass_eq_dModuleClass_iff.2 ⟨a⟩, ← sheafClass_pullCrystal]
  exact (sheafClass_eq_dModuleClass_iff.2
    (nonempty_hoObj_pullback_iso f (hloc X) (hp f).some a)).symm

end SatakeTheory

end

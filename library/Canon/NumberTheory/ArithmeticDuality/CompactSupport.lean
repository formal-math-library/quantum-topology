import Canon.AlgebraicGeometry.Sites.FlatCohomology
import Canon.RepresentationTheory.Homological.GroupCohomology.Tate
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

universe w' w v u

open CategoryTheory Limits Opposite Abelian

noncomputable section

abbrev Rep.CompleteResolution.tateCochainComplex {G : Type} [Group G]
    (P : Rep.CompleteResolution ℤ G) (M : Rep ℤ G) : CochainComplex AddCommGrpCat.{w} ℤ :=
  ((forget₂ (ModuleCat ℤ) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{w, 0}).mapHomologicalComplex
    _).obj (Rep.homComplex P.L M)

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Supports

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

abbrev supportSheaf {U T : C} (j : U ⟶ T) : Sheaf J AddCommGrpCat.{v} :=
  cokernel ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J _).map j)

abbrev cohomologyWithSupports {U T : C} (j : U ⟶ T) (F : Sheaf J AddCommGrpCat.{v}) (r : ℕ) :
    Type w' :=
  Ext (supportSheaf j) F r

def localEulerCharacteristic {U T : C} (j : U ⟶ T) (F : Sheaf J AddCommGrpCat.{v}) : ℚ :=
  (Nat.card (cohomologyWithSupports j F 2) : ℚ) / Nat.card (cohomologyWithSupports j F 3)

def eulerPoincareCharacteristic (F : Sheaf J AddCommGrpCat.{v}) : ℚ :=
  (Nat.card (F.H 0) * Nat.card (F.H 2) : ℚ) / (Nat.card (F.H 1) * Nat.card (F.H 3))

end Supports

section CompactSupport

variable [HasSheafify J AddCommGrpCat.{w}] {F : Sheaf J AddCommGrpCat.{w}}
  (R : InjectiveResolution F)

abbrev sectionsComplex (T : C) : CochainComplex AddCommGrpCat.{w} ℤ :=
  ((sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ _).obj (op T)).mapHomologicalComplex _).obj
    R.cochainComplex

def restrictionMap {T Z : C} (i : Z ⟶ T) : sectionsComplex R T ⟶ sectionsComplex R Z :=
  (NatTrans.mapHomologicalComplex (Functor.whiskerLeft (sheafToPresheaf J _)
    ((evaluation Cᵒᵖ AddCommGrpCat.{w}).map i.op)) _).app R.cochainComplex

def compactSupportComplex {T Z : C} (i : Z ⟶ T) : CochainComplex AddCommGrpCat.{w} ℤ :=
  CochainComplex.mappingCocone (restrictionMap R i)

abbrev compactSupportCohomology {T Z : C} (i : Z ⟶ T) (r : ℤ) : AddCommGrpCat.{w} :=
  (compactSupportComplex R i).homology r

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts in
def compactSupportComplexArch {T Z : C} (i : Z ⟶ T) {ι : Type} [Finite ι] {G : ι → Type}
    [∀ v, Group (G v)] (P : ∀ v, Rep.CompleteResolution ℤ (G v)) (M : ∀ v, Rep ℤ (G v))
    (Y : ι → CochainComplex AddCommGrpCat.{w} ℤ) (q : ∀ v, (P v).tateCochainComplex (M v) ⟶ Y v)
    [∀ v, QuasiIso (q v)] (w : sectionsComplex R T ⟶ ⨁ Y) :
    CochainComplex AddCommGrpCat.{w} ℤ :=
  CochainComplex.mappingCocone (biprod.lift (restrictionMap R i) w)

end CompactSupport

end CategoryTheory.Sheaf

def CochainComplex.eulerPoincareCharacteristic (K : CochainComplex AddCommGrpCat.{w} ℤ) : ℚ :=
  (Nat.card (K.homology 0) * Nat.card (K.homology 2) : ℚ) /
    (Nat.card (K.homology 1) * Nat.card (K.homology 3))

namespace AlgebraicGeometry.Scheme

def compactSupportCohomologyOfProper {Y U Z : Scheme.{u}} (π : Y ⟶ U) [IsProper π]
    (i : Z ⟶ U) [HasSheafify (fppfTopology.over Y) AddCommGrpCat.{u}]
    {F : Sheaf (fppfTopology.over Y) AddCommGrpCat.{u}} (R : InjectiveResolution F) (r : ℤ) :
    AddCommGrpCat.{u} :=
  Sheaf.compactSupportCohomology R
    (Over.homMk (pullback.fst π i) : Over.mk (pullback.fst π i) ⟶ Over.mk (𝟙 Y)) r

/-- The sheaf `⨁ᵥ iᵥ_* ℤ` on the étale site of `U`, where `v` runs through the closed points of `U`.

It is the sheaf of Weil divisors only if `U` is integral of dimension one, as the spectrum of a ring
of integers or a curve is: Weil divisors have a copy of `ℤ` for each point of codimension one, and
on a surface these are curves, which this sheaf does not see. -/
def weilDivisorSheaf (U : Scheme.{u}) [HasSheafify (etaleTopology.over U) AddCommGrpCat.{u}] :
    Sheaf (etaleTopology.over U) AddCommGrpCat.{u} :=
  haveI : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)}) AddCommGrpCat.{u} :=
    inferInstance
  haveI : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)})
    (Sheaf (etaleTopology.over U) AddCommGrpCat.{u}) := Sheaf.instHasColimitsOfShape
  ∐ fun v : {v : U // IsClosed ({v} : Set U)} =>
    ((Over.pullback (U.fromSpecResidueField v.1)).sheafPushforwardContinuous AddCommGrpCat.{u}
      (etaleTopology.over U) (etaleTopology.over _)).obj
      ((etaleTopology.overMapPullback AddCommGrpCat.{u} (U.fromSpecResidueField v.1)).obj
        ((constantSheaf (etaleTopology.over U) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift ℤ))))

end AlgebraicGeometry.Scheme

import Canon.NumberTheory.ArithmeticDuality.CompactSupport
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Sets.Closeds


universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] {F : Sheaf J AddCommGrpCat.{w}} (R : InjectiveResolution F)

def compactSupportToCohomology {T Z : C} (i : Z ⟶ T) (r : ℤ) :
    compactSupportCohomology R i r ⟶ (sectionsComplex R T).homology r :=
  HomologicalComplex.homologyMap (CochainComplex.mappingCocone.fst (restrictionMap R i)) r

def parabolicCohomology {T Z : C} (i : Z ⟶ T) (r : ℤ) :
    AddSubgroup ((sectionsComplex R T).homology r) :=
  (compactSupportToCohomology R i r).hom.range

def completedParabolicCohomology {T Z : C} (i : Z ⟶ T) (r : ℤ) :
    AddSubgroup (ProfiniteAddGrp.ProfiniteCompletion.completion
      (AddGrpCat.of ((sectionsComplex R T).homology r))) :=
  ((parabolicCohomology R i r).map
    (ProfiniteAddGrp.ProfiniteCompletion.eta _).hom).topologicalClosure

section Arch

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

def compactSupportToCohomologyArch {T Z : C} (i : Z ⟶ T) {ι : Type} [Finite ι] {G : ι → Type}
    [∀ v, Group (G v)] (P : ∀ v, Rep.CompleteResolution ℤ (G v)) (M : ∀ v, Rep ℤ (G v))
    (Y : ι → CochainComplex AddCommGrpCat.{w} ℤ) (q : ∀ v, (P v).tateCochainComplex (M v) ⟶ Y v)
    [∀ v, QuasiIso (q v)] (w : sectionsComplex R T ⟶ ⨁ Y) (r : ℤ) :
    (compactSupportComplexArch R i P M Y q w).homology r ⟶ (sectionsComplex R T).homology r :=
  HomologicalComplex.homologyMap
    (CochainComplex.mappingCocone.fst (biprod.lift (restrictionMap R i) w)) r

def parabolicCohomologyArch {T Z : C} (i : Z ⟶ T) {ι : Type} [Finite ι] {G : ι → Type}
    [∀ v, Group (G v)] (P : ∀ v, Rep.CompleteResolution ℤ (G v)) (M : ∀ v, Rep ℤ (G v))
    (Y : ι → CochainComplex AddCommGrpCat.{w} ℤ) (q : ∀ v, (P v).tateCochainComplex (M v) ⟶ Y v)
    [∀ v, QuasiIso (q v)] (w : sectionsComplex R T ⟶ ⨁ Y) (r : ℤ) :
    AddSubgroup ((sectionsComplex R T).homology r) :=
  (compactSupportToCohomologyArch R i P M Y q w r).hom.range

def completedParabolicCohomologyArch {T Z : C} (i : Z ⟶ T) {ι : Type} [Finite ι]
    {G : ι → Type} [∀ v, Group (G v)] (P : ∀ v, Rep.CompleteResolution ℤ (G v))
    (M : ∀ v, Rep ℤ (G v)) (Y : ι → CochainComplex AddCommGrpCat.{w} ℤ)
    (q : ∀ v, (P v).tateCochainComplex (M v) ⟶ Y v) [∀ v, QuasiIso (q v)]
    (w : sectionsComplex R T ⟶ ⨁ Y) (r : ℤ) :
    AddSubgroup (ProfiniteAddGrp.ProfiniteCompletion.completion
      (AddGrpCat.of ((sectionsComplex R T).homology r))) :=
  ((parabolicCohomologyArch R i P M Y q w r).map
    (ProfiniteAddGrp.ProfiniteCompletion.eta _).hom).topologicalClosure

end Arch

end CategoryTheory.Sheaf

def TopCat.Sheaf.parabolicCohomology {Y : TopCat.{u}}
    [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{w}]
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{w}}
    (R : InjectiveResolution F) (r : ℤ) :
    AddSubgroup ((CategoryTheory.Sheaf.sectionsComplex R ⊤).homology r) :=
  ⨆ (K : Closeds Y) (_ : IsCompact (K : Set Y)),
    CategoryTheory.Sheaf.parabolicCohomology R (homOfLE le_top : K.compl ⟶ ⊤) r

end

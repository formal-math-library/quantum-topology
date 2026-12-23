import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyRetraction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairSourceExchange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceChartConstant

/-!
# The family of pairs read on graphs times the parameters times graphs of level zero

A module is the direct image of its inverse image along an isomorphism. So a shift of the module
`K_S` of the family of pairs is the direct image from the source of the multiplication of the
family of the same shift of the external product, and the map to pairs followed by the second
lattice is that multiplication.

## Main results

* `LanglandsSatake.nonempty_push_single_iso_of_isIso`
* `LanglandsSatake.nonempty_iso_push_pairSourceMap`
* `LanglandsSatake.pairSourceMap_familyRootPairMap`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement Polynomial

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section General

attribute [local instance] smooth_smoothVariety

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Y X : SmoothVariety k} (σ : Y ⟶ X)
  [IsIso σ] {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (e : (modulePullback σ.hom).obj M ≅ M') (hM' : IsHolonomicDModule M')

omit [IsIso σ] in
include I in
/-- A complex is the direct image of its inverse image along an isomorphism. -/
private theorem nonempty_push_iso_of_iso (τ : Y ≅ X) (h : τ.hom = σ) {K : Hol.{w} X}
    {L : Hol.{w} Y} (b : (P.holPull σ).obj K ≅ L) : Nonempty ((P.holPush σ).obj L ≅ K) := by
  subst h
  obtain ⟨c⟩ := nonempty_push_iso_pull_inv P I τ
  obtain ⟨c'⟩ := I.operations.pullComp τ.inv τ.hom
  obtain ⟨p⟩ := I.operations.pull_id X
  exact ⟨c.app L ≪≫ (P.holPull τ.inv).mapIso b.symm ≪≫ c'.app K ≪≫
    (eqToIso (congrArg I.operations.pull τ.inv_hom_id)).app K ≪≫ p.app K⟩

include I e in
/-- **A module is the direct image of its inverse image along an isomorphism.** -/
theorem nonempty_push_single_iso_of_isIso (hM : IsHolonomicDModule M) :
    Nonempty ((P.holPush σ).obj ⟨(singleFunctor _ 0).obj M', holonomicComplexes_single _ hM'⟩ ≅
      ⟨(singleFunctor _ 0).obj M, holonomicComplexes_single _ hM⟩) := by
  have : IsIso σ.hom.left := inferInstanceAs
    (IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).map σ))
  have : SmoothOfRelativeDimension 0 (toSchemeHom σ) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 σ.hom.left)
  obtain ⟨a⟩ := nonempty_shriekPullback_single_shift_iso σ 0 M
  exact nonempty_push_iso_of_iso I σ (asIso σ) rfl ((holonomicComplexes Y.obj).ι.preimageIso
    (a ≪≫ (shiftFunctorZero' _ _ (by simp)).app _ ≪≫ (singleFunctor _ 0).mapIso e))

include I e in
/-- The same for a shift. -/
theorem nonempty_iso_push_shift_of_isIso (hM : IsHolonomicDModule M) {A : Hol.{w} X} (d : ℤ)
    (eA : A.obj ≅ ((singleFunctor _ 0).obj M)⟦d⟧) :
    Nonempty (A ≅ ((P.holPush σ).obj
      ⟨(singleFunctor _ 0).obj M', holonomicComplexes_single _ hM'⟩)⟦d⟧) := by
  obtain ⟨a⟩ := nonempty_push_single_iso_of_isIso I σ e hM' hM
  let J := (holonomicComplexes X.obj).ι
  exact ⟨J.preimageIso (eA ≪≫ ((J.commShiftIso d).app
    ⟨(singleFunctor _ 0).obj M, holonomicComplexes_single _ hM⟩).symm) ≪≫
      (shiftFunctor _ d).mapIso a.symm⟩

end General

section Source

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] (b c : ℕ)

/-- The source of the multiplication of the family, as a variety. -/
abbrev multiplicationSource : SmoothVariety k :=
  prodVariety (prodVariety (graphVariety ρ b c) (parameterVariety k R)) (graphVariety ρ 0 b)

/-- The source of the multiplication as pairs of a graph and a lattice with a parameter. -/
abbrev pairSourceMap : multiplicationSource ρ R b c ⟶ familyGraphs (R := R) ρ b c :=
  ObjectProperty.homMk (pairSource ρ b c)

/-- The sources are isomorphic. -/
theorem isIso_pairSourceMap : IsIso (pairSourceMap ρ R b c) := by
  obtain ⟨i, h₁, h₂⟩ := (isIso_pairSource (R := R) ρ b c).out
  exact ⟨ObjectProperty.homMk i, ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩

/-- **The map to pairs followed by the second lattice is the multiplication of the family.** -/
theorem pairSourceMap_familyRootPairMap (s : R) (f : R[X]) (hf : f.Monic)
    (hfb : f.natDegree = b) :
    (pairSourceMap ρ R b c ≫ familyRootPairMap ρ s c f hf hfb) ≫
        prodVarietyMap (prodVarietySnd (ambientVariety ρ c) (ambientVariety ρ c)) _ =
      (ObjectProperty.homMk (familyMult ρ b c s) : multiplicationSource ρ R b c ⟶
        prodVariety (ambientVariety ρ c) (parameterVariety k R)) := by
  refine ObjectProperty.hom_ext _ ?_
  exact triangle_of_heq ((Category.assoc _ _ _).trans (familyMult_eq ρ b c s f hf hfb).symm)
    (by exact rfl) (by exact rfl) (by exact rfl) (comp_heq_comp (by exact rfl) (by exact rfl)
      (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl)) (by exact HEq.rfl) (by exact HEq.rfl)

end Source

section Family

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {b c : ℕ} [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  [Smooth (familyGraphs (R := R) ρ b c).obj.hom]
  [Smooth (multiplicationSource ρ R b c).obj.hom]
  {KS : SheafOfModules.{u} (differentialOperatorSheaf (familyGraphs (R := R) ρ b c).obj)}
  {K' : SheafOfModules.{u} (differentialOperatorSheaf (multiplicationSource ρ R b c).obj)}

include I in
/-- **The complex of the family is the direct image from the source of the multiplication.** -/
theorem nonempty_iso_push_pairSourceMap (e : (modulePullback (pairSource ρ b c)).obj KS ≅ K')
    (hKS : IsHolonomicDModule KS) (hK' : IsHolonomicDModule K')
    {A : Hol.{w} (familyGraphs (R := R) ρ b c)} (d : ℤ)
    (eA : A.obj ≅ ((singleFunctor _ 0).obj KS)⟦d⟧) :
    Nonempty (A ≅ ((P.holPush (pairSourceMap ρ R b c)).obj
      ⟨(singleFunctor _ 0).obj K', holonomicComplexes_single _ hK'⟩)⟦d⟧) :=
  haveI := isIso_pairSourceMap ρ R b c
  nonempty_iso_push_shift_of_isIso I (pairSourceMap ρ R b c) e hK' hKS d eA

end Family

end SatakePackage.LanglandsSatake

end

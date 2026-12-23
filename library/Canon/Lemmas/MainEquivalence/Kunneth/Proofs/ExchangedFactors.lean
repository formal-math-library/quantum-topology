import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Translations
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PairSigns
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsInStages
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements

/-!
# The factors of a product in the other order

Products of roots of two lines are products of roots of these lines in the other order, and maps
along a functor on a product do not depend on the order of the factors.

## Main results

* `SatakeTheory.MainEquivalence.IsRootProduct.swap`: products of roots.
* `SatakeTheory.MainEquivalence.isMapsAlong_swap`: maps along a functor on a product.
* `SatakeTheory.MainEquivalence.isMapsAlong_mapTimes`,
  `SatakeTheory.MainEquivalence.isMapsAlong_timesMap`: maps to one of the factors.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke
  LanglandsSpectral.RankOne
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor
open SatakeTheory.OneLabel (mapTimes)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong HasPushforward isTensorWith_pullback_unit)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The exchange of the factors of a product is an equivalence. -/
theorem isEquivalence_points_swap (A B : ClassicalPrestack k) : InfinityCat.IsEquivalence
    (Hom.points (deRhamMap (prodLift (prodSnd A B) (prodFst A B)))) := by
  have h (A B : ClassicalPrestack k) : deRhamMap (prodLift (prodSnd A B) (prodFst A B)) ≫
      deRhamMap (prodLift (prodSnd B A) (prodFst B A)) = 𝟙 _ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans ((congrArg deRhamMap
      ((DerivedFoundations.existsUnique_prodLift (prodFst A B) (prodSnd A B)).unique ⟨rfl, rfl⟩
        ⟨rfl, rfl⟩)).trans (SatakeTheory.deRhamMap_id _))
  have : IsIso (deRhamMap (prodLift (prodSnd A B) (prodFst A B))) := ⟨_, h A B, h B A⟩
  have : IsIso (Hom.points (deRhamMap (prodLift (prodSnd A B) (prodFst A B)))) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map
      (deRhamMap (prodLift (prodSnd A B) (prodFst A B)))))
  exact isEquivalence_of_isIso _

variable [CharZero k]

section Roots

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X Y W : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {x : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L₀).toBasedCategory}

/-- **Products of roots** do not depend on the order of the factors. -/
theorem IsRootProduct.swap (h : IsRootProduct hm x) :
    IsRootProduct hm ((prodLift (prodSnd (squareRootGerbe M) (squareRootGerbe L))
      (prodFst (squareRootGerbe M) (squareRootGerbe L))).comp x) := by
  let G := squareRootGerbe L
  let G' := squareRootGerbe M
  let F : (G'.prod G).toBasedCategory ⥤ᵇ (G.prod G').toBasedCategory :=
    prodLift (prodSnd G' G) (prodFst G' G)
  let s : (G'.prod G).deRham ⟶ (G.prod G').deRham := deRhamMap F
  have w : s ≫ deRhamMap x = deRhamMap (F.comp x) :=
    LanglandsTheory.deRhamMap_comp_eq _ _
  have w₁ : s ≫ deRhamMap (prodFst G G') = deRhamMap (prodSnd G' G) :=
    LanglandsTheory.deRhamMap_comp_eq _ _
  have w₂ : s ≫ deRhamMap (prodSnd G G') = deRhamMap (prodFst G' G) :=
    LanglandsTheory.deRhamMap_comp_eq _ _
  have := isEquivalence_pullbackColourMap hm s (isEquivalence_points_swap G' G)
  have := h.full
  have := h.faithful
  let e := pullbackColourMapOfEq hm w
  refine ⟨.of_iso e.symm, .of_iso e.symm, fun P => ?_, fun P => ?_, fun {A} hA {B} hB => ?_⟩
  · exact (congrArg x.map (ClassicalPrestack.FiberProductPoint.Hom.ext rfl rfl)).trans
      (h.map_negSnd (F.obj P))
  · exact (congrArg x.map (ClassicalPrestack.FiberProductPoint.Hom.ext rfl rfl)).trans
      (h.map_negFst (F.obj P))
  · obtain ⟨N, ⟨i⟩⟩ := h.essImage hB hA
    exact ⟨N, ⟨e.app _ ≪≫ (pullbackColourMap hm s).mapIso i ≪≫
      (Functor.Monoidal.μIso (pullbackColourMap hm s) _ _).symm ≪≫ β_ _ _ ≪≫
      ((pullbackColourMapOfEq hm w₁).symm.app _ ⊗ᵢ (pullbackColourMapOfEq hm w₂).symm.app _)⟩⟩

end Roots

/-- **Maps along a functor on a product** do not depend on the order of the factors. -/
theorem isMapsAlong_swap {A B C T Z : ClassicalPrestack k}
    {p : (A.prod B).toBasedCategory ⥤ᵇ C.toBasedCategory} (hp : HasPushforward (deRhamMap p))
    {x ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh Z.deRham)
      (SSet.const (structureSheaf Z.deRham)))
    {q : (A.prod B).toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {y : (A.prod B).toBasedCategory ⥤ᵇ T.toBasedCategory} {Y : SSet.{u + 1}}
    {Q : Y ⟶ QCoh T.deRham} {c : Y ⟶ QCoh C.deRham}
    (h : IsMapsAlong (deRhamMap p) ((underlyingPullback (deRhamMap q)).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap y)) c) :
    IsMapsAlong (deRhamMap ((prodLift (prodSnd B A) (prodFst B A)).comp p))
      ((underlyingPullback (deRhamMap ((prodLift (prodSnd B A) (prodFst B A)).comp q))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap ((prodLift (prodSnd B A) (prodFst B A)).comp y))) c := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have h' := h.comp_equivalence (isEquivalence_underlyingPullback_of_isEquivalence _
    (isEquivalence_points_swap B A)) hp (isTensorWith_pullback_unit hx _)
  rwa [← NatTrans.comp_app_apply, ← Prestack.underlyingPullback_comp, Category.assoc,
    ← Prestack.underlyingPullback_comp, LanglandsTheory.deRhamMap_comp_eq,
    LanglandsTheory.deRhamMap_comp_eq, LanglandsTheory.deRhamMap_comp_eq] at h'

section Times

variable {G G' T Z : ClassicalPrestack k} {x ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
  (hx : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh Z.deRham)
    (SSet.const (structureSheaf Z.deRham))) {Y : SSet.{u + 1}} {Q : Y ⟶ QCoh T.deRham}
  {y : (G.prod G').toBasedCategory ⥤ᵇ T.toBasedCategory}

include hx

/-- Maps to the second factor, in the other order. -/
theorem isMapsAlong_mapTimes (hp : HasPushforward (deRhamMap (prodSnd Z G')))
    {ρ : Z.toBasedCategory ⥤ᵇ G.toBasedCategory} {c : Y ⟶ QCoh G'.deRham}
    (h : IsMapsAlong (deRhamMap (prodSnd Z G'))
      ((underlyingPullback (deRhamMap (prodFst Z G'))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap ((timesMap ρ G').comp y))) c) :
    IsMapsAlong (deRhamMap (prodFst G' Z)) ((underlyingPullback (deRhamMap (prodSnd G' Z))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap ((mapTimes G' ρ).comp
        ((prodLift (prodSnd G' G) (prodFst G' G)).comp y)))) c :=
  (isMapsAlong_swap hp hx h :)

/-- Maps to the first factor, in the other order. -/
theorem isMapsAlong_timesMap (hp : HasPushforward (deRhamMap (prodFst G Z)))
    {ρ : Z.toBasedCategory ⥤ᵇ G'.toBasedCategory} {c : Y ⟶ QCoh G.deRham}
    (h : IsMapsAlong (deRhamMap (prodFst G Z))
      ((underlyingPullback (deRhamMap (prodSnd G Z))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap ((mapTimes G ρ).comp y))) c) :
    IsMapsAlong (deRhamMap (prodSnd Z G)) ((underlyingPullback (deRhamMap (prodFst Z G))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap ((timesMap ρ G).comp
        ((prodLift (prodSnd G' G) (prodFst G' G)).comp y)))) c :=
  (isMapsAlong_swap hp hx h :)

end Times

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeValueReductive
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadFamilies
import Canon.Lemmas.MainEquivalence.Families.Proofs.UnaryReadings

/-!
# Arrows that keep chains are read as isomorphisms

A cocartesian arrow of the sheaves on automorphic spaces over an operation on colours whose parts at
the outputs have the same labels, nodes and runs as these outputs is read, at any points of any
prestack, as a universal arrow.  If no position is lost or multiplied, this is an isomorphism.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrow_mapHo_of_edges`: maps that keep the coCartesian edges
  over one arrow.
* `SatakeTheory.MainEquivalence.isIso_readFamily_of_isBijectivePart`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  SSet Simplicial ClassicalLanglands DerivedGeometry InfinityCat InfinityCat.Operators LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.CoarseFunctor

variable {S : Type u} [Category.{0} S] {X : SSet.{u}} {p : X ⟶ nerve S}
  (hp : IsCoCartesianFibration p)

include hp in
/-- **Maps that keep the coCartesian edges over one arrow** send the cocartesian arrows over it to
universal arrows. -/
theorem isUniversalArrow_mapHo_of_edges {C : SymmetricMonoidalInfinityCategory.{u}}
    {g : X ⟶ C.total} {R T : S} {f : R ⟶ T}
    (hg : ∀ e, IsCoCartesianEdge p e → p.app _ e = ComposableArrows.mk₁ f →
      IsCoCartesianEdge C.proj (g.app _ e))
    {a b : ((truncation 2).obj X).HomotopyCategory} {φ : a ⟶ b}
    (hφ : (indexFunctor p).IsStronglyCocartesian f φ) :
    IsUniversalArrow (homotopyIndex C.proj) ((mapHo g).map φ) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain rfl := IsHomLift.domain_eq (indexFunctor p) f φ
  obtain ⟨c, e, hpe, he⟩ := hp.exists_edge a f
  have := he.isStronglyCocartesian_homMk f hpe
  let i := Functor.IsCocartesian.codomainUniqueUpToIso (indexFunctor p) f
    (HomotopyCategory.homMk e.toTruncated) φ
  have hi : IsIso ((mapHo g).map i.hom) := ((mapHo g).mapIso i).isIso_hom
  have h : HomotopyCategory.homMk e.toTruncated ≫ i.hom = φ :=
    Functor.IsCocartesian.fac (indexFunctor p) f _ φ
  rw [← h, (mapHo g).map_comp]
  exact (isUniversalArrow_edgeClass C (e := e.map g) (hg _ he hpe)).comp
    (@isUniversalArrow_of_isIso _ _ (homotopyIndex C.proj) _ _ _ hi)

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {D : Type (u + 1)} [Category.{0} D]
  {κ : D ⥤ FactorisationOperad.{u + 1}} {Y : Prestack k}
  {a : nerve (Operation (κ ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hω : a ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along κ FactorisationOperad.toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  (hα : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hH in
/-- **Cocartesian arrows over operations whose parts at the outputs are these outputs** are read as
isomorphisms. -/
theorem isIso_readFamily_of_isBijectivePart
    {x y : BaseChange κ (indexFunctor (automorphicFamily.proj k H X))} {f : x ⟶ y}
    (hf : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian (κ.map f.base)
      f.total)
    (hp : ∀ r, IsBijectivePart
      (toOutputPosition (π := FactorisationOperad.toFinPtd) (κ.map f.base) r))
    (hi : IsIso ((κ ⋙ FactorisationOperad.toFinPtd).map f.base)) :
    IsIso ((readFamily (j := (automorphicFamily k H X).ι) rfl hω hβ hα).map f) := by
  have hpull := (IsPullback.of_hasPullback (nerveMap κ) (automorphicFamily.proj k H X)).flip
  have h : IsUniversalArrow (valuePositions Y)
      ((readFamily (j := (automorphicFamily k H X).ι) rfl hω hβ hα).map f) := by
    refine isUniversalArrow_mapHo_of_edges (IsCoCartesianFibration.of_isPullback hpull hα)
      (C := valueTensor Y) (f := f.base) (fun e he he' => ?_)
      ((isPullbackFunctor_baseChange κ hα).isStronglyCocartesian_ofBaseChange hf)
    have h₁ : IsUniversalLocalEdge k H X
        ((pullback.snd (nerveMap κ) (automorphicFamily.proj k H X)).app _ e).1 :=
      isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hα _).1
          ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hα hpull e).2 he))
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      overOperators (j := (automorphicFamily k H X).ι) rfl κ ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ (automorphicFamily k H X).ι) (op ⦋1⦌)) e
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      overOperators (j := (automorphicFamily k H X).ι) rfl κ ≫ pullback.fst _ _ =
        pullback.fst _ _) (op ⦋1⦌)) e
    exact isCoCartesianEdge_familyReading_of_isBijectivePart hH hω hβ
      (Prestack.leftFibrations_dgPointsAlgebra _) (e := (overOperators rfl κ).app _ e)
        (h₂ ▸ h₁) (h₃.trans he') hp
  have : IsIso ((valuePositions Y).map
      ((readFamily (j := (automorphicFamily k H X).ι) rfl hω hβ hα).map f)) :=
    (NatIso.isIso_map_iff (eqToIso (readFamily_index rfl hω hβ hα)) f).2 hi
  exact h.isIso

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.MainEquivalence.Kunneth.ComparedExteriors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.UniversalExteriors

/-!
# Exterior products of universal arrows, in the monoidal homotopy categories

Let a functor from half-twisted crystals to sheaves on local systems have a left adjoint, and let it
extend to crystals and sheaves with a tuple of points, so that it keeps exterior products with
crystals on the tuples.  Then the exterior products of universal arrows with such crystals are
universal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `MainEquivalence.isUniversalArrowTo_tupleColours`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor ExteriorProduct AlgebraicGeometry LanglandsStatement ClassicalLanglands
  InfinityCat.SymmetricMonoidalInfinityCategory SatakeTheory.ModuleFibre
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k} {ι : Type u} [Finite ι]
  [Nonempty ι]

/-- **Exterior products of universal arrows with crystals** on the tuples of points are universal
arrows. -/
theorem isUniversalArrowTo_tupleColours (hG : HopfAlgebra.IsReductive k (A := H))
    (hL : IsDetLine L) (hS : IsPerfectArtinStack (localSystems X BG)) {m}
    (hm' : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct m)
    {E : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (hE : E ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ m)
    {c₀ : (halfTwisted L : SSet.{u + 1}) ⟶ (QCoh (localSystems X BG) : SSet.{u + 1})}
    (hc₀ : SSet.PreservesSmallColimits.{u} c₀)
    {c₁ : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      (QCoh (localSystemsWithTuples X BG ι) : SSet.{u + 1})}
    (hc₁ : SSet.PreservesSmallColimits.{u} c₁)
    {e₀ : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj₀ : e₀ ⊣ StableHomotopy.map _ _ c₀)
    {G₀ : StableHomotopy (isStableCategory_halfTwisted L) ⥤ ColoursQCoh hm (localSystems X BG)}
    (i₀ : StableHomotopy.map _ (isStableCategory_qcoh _) c₀ ⋙ toColours hm _ ≅ G₀)
    {G₁ : StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X ι)) ⥤
      ColoursQCoh hm (localSystemsWithTuples X BG ι)}
    (i₁ : StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ⋙ toColours hm _ ≅ G₁)
    (κ : StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
        (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L (pointsStack X ι)) E ⋙
          (Functor.whiskeringRight _ _ _).obj G₁ ≅
      (toColours hm (tuplesDeRham X ι) ⋙ exteriorColours hm (prod.fst _ _) (prod.snd _ _)) ⋙
        (Functor.whiskeringLeft _ _ _).obj G₀)
    {D : ColoursQCoh hm (localSystems X BG)} {F} {η : D ⟶ G₀.obj F} (hη : G₀.IsUniversalArrowTo η)
    (P : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))) :
    G₁.IsUniversalArrowTo (arrow κ η P) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  obtain ⟨m', hm''⟩ := exists_tensorProduct (qcohMonoidal hm (localSystemsWithTuples X BG ι))
  obtain ⟨θ⟩ := (isGeneratingProduct_sheaves hm'' hq hS hT).nonempty_exteriorColours_iso
  have e {W : Prestack k} : partColours hm (isStableCategory_qcoh W) (𝟙 _) = toColours hm W :=
    (congrArg (· ⋙ toColours hm W) (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))).trans
      (Functor.id_comp _)
  rw [e, e] at θ
  exact isUniversalArrowTo_arrow_of_equivalence θ i₀ i₁ κ (fun κ' {X _ _} hη N =>
    isUniversalArrowTo_arrow_of_unit adj₀
      (isUniversalArrowTo_tuples hG hL hS hm' hE hm'' hc₀ hc₁ κ' adj₀ X N) hη) hη P

end MainEquivalence

import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.ProductCrystals
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.TwistedCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChartPairs
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenSupport
import Canon.Lemmas.SatakeCategory.PushforwardIntermediate

/-!
# The crystal of a twisted product

For two intersection cohomology modules the crystal on the pairs of lattices that comes from the
product of their values on framed chains is the crystal of their twisted product: this holds on the
charts of the pairs of lattices.

## Main result

* `SatakeTheory.OneLabel.nonempty_twistedCrystal_iso`
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra
open ClassicalLanglands (IsIntermediateExtensionOfStructure pushforwardDModule restrictDModules)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (QCoh SheafClasses pullbackClass schemeDeRham sheafClass
  underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {a N : ℕ}

include hH in
/-- **Charts cover the lattices of one level.** -/
theorem exists_productChart (P : BorelTorus k H X) {x : (ρ.latticeAmbient (a + N) k).left}
    (hx : x ∈ latticeLocus ρ N (a + N)) : ∃ c : PairChart ρ a N, x ∈ c.lattice.left.opensRange ∧
      c.IsProductChart ∧ (c.lattice.left ⁻¹' latticeLocus ρ N (a + N)).Nonempty := by
  obtain ⟨g, hg, h⟩ := exists_loopClosedPoint_of_mem_closure ρ hH P hx
  obtain ⟨c, ⟨y, hy⟩, hc⟩ := exists_pairChart ρ a hH P hg
  exact ⟨c, h _ ⟨y, hy⟩, hc, y, subset_closure ⟨g, hg, hy.symm⟩⟩

variable {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hET : TakesExternalProducts E) (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) {l l' : X →+ ℤ} (hl : P.IsDominant l)
  (hl' : P.IsDominant l') (hlN : ρ.IsBounded N (P.loopPoint l)) {A B : ρ.SatakeCategory P}
  (hA : LevelFunctors.start A ≤ a + N) (hB : LevelFunctors.start B ≤ a)
  (hA' : ρ.IsIntersectionCohomology P (a + N) l (StableSystem.obj A.obj (a + N)))
  (hB' : ρ.IsIntersectionCohomology P a l' (StableSystem.obj B.obj a))

include hH hE hloc hpull hET hρ hLE hl hl' hlN hA hB hA' hB' in
/-- **The crystal of a twisted product** comes from the product of the values on framed chains. -/
theorem nonempty_twistedCrystal_iso {K : Crystals (framedChains k H 2)} (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap (firstPair k H)) (sheafClass ((L.toCrystals
          (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A).as.as) *
        pullbackClass (deRhamMap (lastPair k H)) (sheafClass ((L.toCrystals
          (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj B).as.as))
    {M : Crystals (schemeFunctor (pairAmbient ρ (a + N)))}
    (hM : ZeroOver {x | pointRange x ⊆ (framedPairLocus ρ a N).compl} M)
    (e : Nonempty ((crystalPullback (framedPairPoint ρ a N).functor).obj M ≅
      (crystalPullback (restrictPointsι (framedChains k H 2) (pairLevel ρ a N)
        pairLevel_of_hom)).obj K)) {T : DModule (pairAmbient ρ (a + N))}
    (hT : T.obj = ((twistedProduct ρ a (a + N)).obj (StableSystem.obj A.obj (a + N))).obj
      (StableSystem.obj B.obj a)) :
    Nonempty (M ≅ (E (pairSmooth ρ (a + N))).obj ((DerivedCategory.singleFunctor _
      (levelDegree ρ (a + N) + levelDegree ρ (a + N))).obj T)) := by
  have hA₁ := LevelFunctors.mem hA
  have hB₁ := LevelFunctors.mem hB
  have hB₀ := ρ.isLocallyClosed_schubertCell P (N := a) l'
  refine nonempty_crystal_iso_of_productCharts hE hloc hpull (L := ambientSmooth ρ (a + N))
    (Z := pairSmooth ρ (a + N)) prod.fst (O := ρ.schubertCell P (a + N) l)
    (ρ.isLocallyClosed_schubertCell P l) (ρ.isIrreducible_schubertCell hH P hl hA'.1) hA'.2
    (ι := {c : PairChart ρ a N // c.IsProductChart ∧
      (c.lattice.left ⁻¹' latticeLocus ρ N (a + N)).Nonempty}) (U := fun c => c.1.baseSmooth)
    (F := fun _ => ambientSmooth ρ (a + N)) (fun c => c.1.lattice) (fun c => c.1.pairs)
    (fun c => TopologicalSpace.Opens.ext c.1.range_pairs) (fun c => c.1.pairs_fst)
    (S := fun c => c.1.fibre.left '' ρ.schubertCell P a l')
    (fun c => hB₀.image c.1.fibre.left.isClosedEmbedding.isInducing
      c.1.fibre.left.isClosedEmbedding.isClosed_range.isLocallyClosed)
    (fun c => (ρ.isIrreducible_schubertCell hH P hl' hB'.1).image _
      c.1.fibre.left.continuous.continuousOn)
    (B := fun c => (pushforwardDModule c.1.fibre).obj (StableSystem.obj B.obj a))
    (fun c => IsIntermediateExtensionOfStructure.pushforwardDModule c.1.fibre hB₀ hB'.2)
    (W := (latticeLocus ρ N (a + N)).compl) ?_ ?_ ?_ (fun c => ?_) ?_ (fun c => ?_)
  · refine top_le_iff.1 fun x _ => ?_
    by_cases hx : x ∈ latticeLocus ρ N (a + N)
    · obtain ⟨c, hxc, hc⟩ := exists_productChart hH P hx
      exact Or.inr (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨c, hc⟩, hxc⟩)
    · exact Or.inl hx
  · exact Set.disjoint_compl_right_iff_subset.2
      (Set.sdiff_subset.trans (schubertVariety_subset_latticeLocus hH hlN))
  · rw [hT]
    exact isZeroOn_twistedProduct hA₁.1 hB₁.1 disjoint_compl_left
  · have h : Nonempty ((restrictDModules c.1.pairs).obj _ ≅ chartExternalProduct
        (StableSystem.obj A.obj (a + N)) c.1.lattice ((pushforwardDModule c.1.fibre).obj
          (StableSystem.obj B.obj a))) :=
      c.2.1 _ _ hA₁.1 (isZeroOn_compl_latticeLocus hH hlN hA') hB₁.1 hB₁.2.2
    exact hT ▸ h
  · refine (mem_zeroCrystals_iff_vanishesOn (W := pairSmooth ρ (a + N)) _).1
      (mem_zeroCrystals_iff.2 fun y hy => hM y fun z hz hzl => hy hz (framedPairLocus_subset hzl))
  · exact ⟨c.1.chartModule (satakeModule ⟨_, hA₁⟩) (fibreModule c.1 ⟨_, hB₁⟩),
      nonempty_externalDModule_iso (U := c.1.baseSmooth) (F := ambientSmooth ρ (a + N))
        (Y := ambientSmooth ρ (a + N)) _ c.1.lattice _,
      isCrystalOfModule_pairs hH hE hloc hpull hET hρ hLE hlN hA hB hA' hB' hK hM e c.1 c.2.2⟩

end SatakeTheory.OneLabel

end

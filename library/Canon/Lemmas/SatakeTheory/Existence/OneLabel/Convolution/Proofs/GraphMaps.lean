import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopRoofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Maps of products on families of graphs up to jets

Families of graphs are the points of a closed locus in a product of the spaces of graphs.  So maps
of sheaves on families of graphs up to jets, which agree with sheaves on the product, are maps of
their pullbacks to the families, if the first sheaf on the product is compact, vanishes off the
locus and has no maps to negative shifts of the second.

## Main results

* `SatakeTheory.bijective_colourPullback_actedAtlas_of_compact`: quotients by connected groups.
* `SatakeTheory.OneLabel.bijective_graphFamilies`: families of graphs.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack InfinityCat.Operators
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open LanglandsSpectral (sheafColours toSheafColours colourPullback sheafTensor
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory

open OneLabel (Crystals crystalPullback)

attribute [local instance] preadditiveCrystals

/-- Sheaves in the homotopy category and in the monoidal one are the same. -/
theorem isEquivalence_toSheafColours {k : Type u} [Field k] [CharZero k] (Y : Prestack k) :
    (toSheafColours Y).IsEquivalence :=
  have := quasicategory_qcoh Y
  isEquivalence_underlyingToColours (sheafTensor Y)

attribute [local instance] isEquivalence_toSheafColours

/-- **Maps on the quotient by a connected group from compact crystals.**  Let `A` be a functor on
which the group acts and whose points are those of a locus of `Y`. -/
theorem bijective_colourPullback_actedAtlas_of_compact {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {C : CommAlgCat.{u} k} [Algebra.Smooth k C]
    [ConnectedSpace (PrimeSpectrum C)] (g : G.obj C)
    (hg : ∀ R : CommAlgCat.{u} k, Function.Bijective fun φ : C ⟶ R => G.map φ g)
    (A : ActedFunctor G) {Y : ClassicalPrestack k}
    {Φ : (ofFunctor A.space).toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hff : ∀ a b : (ofFunctor A.space).obj, IsReduced ((ofFunctor A.space).p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    {S O : Set Y.obj} (hcut : CutOut Y S O) (hΦ : CoversLocus Φ S)
    {M' N' : HoCrystals Y} (hM' : M'.as.as ∈ zeroCrystals Y O)
    (hc : factorsFiniteSums.{u} (HoCrystals Y) M')
    (hMN : ∀ n K, IsIteratedSuspension _ (n + 1) K N'.as.as → Subsingleton (M' ⟶ hoObj K))
    {M N : sheafColours (quotient A).deRham}
    (e : (colourPullback (deRhamMap Φ)).obj ((toSheafColours _).obj M') ≅
      (colourPullback (deRhamMap (actedAtlas A))).obj M)
    (e' : (colourPullback (deRhamMap Φ)).obj ((toSheafColours _).obj N') ≅
      (colourPullback (deRhamMap (actedAtlas A))).obj N) :
    Function.Bijective ((colourPullback (deRhamMap (actedAtlas A))).map : (M ⟶ N) → _) := by
  have key {K : HoCrystals Y} {L : sheafColours (quotient A).deRham}
      (i : (colourPullback (deRhamMap Φ)).obj ((toSheafColours _).obj K) ≅
        (colourPullback (deRhamMap (actedAtlas A))).obj L) :
      (hoPullback Φ).obj K ≅
        (hoPullback (actedAtlas A)).obj ((toSheafColours _).objPreimage L) :=
    (toSheafColours (ofFunctor A.space).deRham).preimageIso
      (((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap Φ))).symm.app K) ≪≫
        i ≪≫ (colourPullback (deRhamMap (actedAtlas A))).mapIso
          ((toSheafColours _).objObjPreimageIso L).symm ≪≫
          (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).app _)
  exact bijective_map_of_square (F := toSheafColours (quotient A).deRham)
    (F' := toSheafColours (ofFunctor A.space).deRham) (T := crystalPullback (actedAtlas A))
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
    (bijective_hoPullback_actedAtlas_of_compact g hg A hff hcut hΦ hM' hc hMN (key e) (key e'))
    ((toSheafColours _).objObjPreimageIso M).symm ((toSheafColours _).objObjPreimageIso N).symm

namespace OneLabel

open AlgebraicGeometry LanglandsStatement LanglandsSatake
open LanglandsTheory.Kashiwara (avoiding cutOut_avoiding_of_isReduced cutOut_pointRange)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)

/-- Closed sets of points of a scheme are cut out. -/
theorem cutOut_avoiding_pointRange {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] {Z : Set Y.left}
    (hZ : IsClosed Z) : CutOut (ofFunctor ((Scheme.schemePoints (.of k)).obj Y))
      {x | pointRange x ⊆ Z} (avoiding _ {x | pointRange x ⊆ Z}) :=
  cutOut_avoiding_of_isReduced (fun f h => (pointRange_subset f).trans h) fun a ha => by
    obtain ⟨t, ht⟩ := cutOut_pointRange Y.hom hZ.isOpen_compl a ha
    refine ⟨t, fun b φ hb => ?_⟩
    have := (ht b φ hb).1
    rwa [compl_compl] at this

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] {ρ : MatrixRealisation k H} {n : ℕ} {l : Fin (n + 1) → ℕ}
  (hl : Antitone l)
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)
  {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] {N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj Y}

/-- **Maps of sheaves on families of graphs up to jets** are maps on the families. -/
theorem bijective_graphFamilies
    (hN : ∀ a b : (familyPoints ρ hl).obj, Function.Bijective ((ofFunctorMap N).map : (a ⟶ b) → _))
    {Z : Set Y.left} (hZ : IsClosed Z) (hcov : CoversLocus (ofFunctorMap N) {x | pointRange x ⊆ Z})
    {X X' : (loopZigzag hl hρ N).second.Objects colourPullback}
    {M M' : HoCrystals (ofFunctor ((Scheme.schemePoints (.of k)).obj Y))}
    (i : (toSheafColours _).obj M ≅ X.snd) (i' : (toSheafColours _).obj M' ≅ X'.snd)
    (hM : M.as.as ∈ zeroCrystals _ (avoiding _ {x | pointRange x ⊆ Z}))
    (hc : factorsFiniteSums.{u} (HoCrystals _) M)
    (hMM' : ∀ n K, IsIteratedSuspension _ (n + 1) K M'.as.as → Subsingleton (M ⟶ hoObj K)) :
    Function.Bijective ((colourPullback (loopZigzag hl hρ N).fst').map : (X.fst ⟶ X'.fst) → _) := by
  obtain ⟨C, g, _, _, hg⟩ := exists_universalChainJet k H fun i => 2 * l i
  exact bijective_colourPullback_actedAtlas_of_compact (G := chainJets k H fun i => 2 * l i) g
    (fun R => (hg R).comp (ConcreteCategory.homEquiv).bijective) (graphFamilies ρ hl)
    (fun a b _ => hN a b) (cutOut_avoiding_pointRange hZ) hcov hM hc hMM'
    ((colourPullback (deRhamMap (ofFunctorMap N))).mapIso i ≪≫ X.iso.symm)
    ((colourPullback (deRhamMap (ofFunctorMap N))).mapIso i' ≪≫ X'.iso.symm)

end OneLabel

end SatakeTheory

end

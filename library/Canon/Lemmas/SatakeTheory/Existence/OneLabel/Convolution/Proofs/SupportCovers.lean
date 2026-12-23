import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.TwistedCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ClassValues
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits

/-!
# Framed chains of given levels as covers

The framed chains whose loops have given levels cover a locus of all framed chains and one of the
lattices or the pairs of lattices.  The product of the crystals of two objects of the Satake
category vanishes off chains of large levels.

## Main definitions and results

* `SatakeTheory.OneLabel.lastLine`: the last bundle of framed chains of given levels.
* `SatakeTheory.OneLabel.isLocusCover_pairs`, `SatakeTheory.OneLabel.isLocusCover_lines`,
  `SatakeTheory.OneLabel.isLocusCover_framedPairPoint`,
  `SatakeTheory.OneLabel.isLocusCover_framedLinePoint`: the covers.
* `SatakeTheory.OneLabel.zeroOver_pairs`: the support of a product.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPoints restrictPointsι restrictPointsLift)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open LanglandsTheory.CrystalPoint (schemePrestack)

namespace SatakeTheory

/-- Parts of the points cover the loci that they are. -/
theorem isLocusCover_restrictPointsι {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {L : ObjectProperty P.obj} (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b) {O : Set P.obj}
    (h : CutOut P {a | L a} O) : IsLocusCover (restrictPointsι P L hL) O :=
  ⟨⟨_, h, coversLocus_restrictPointsι hL⟩, fun _ _ =>
    ⟨fun _ _ h => L.hom_ext h, fun f => ⟨L.homMk f, rfl⟩⟩⟩

/-- Covers of the points of a closed part of a scheme. -/
theorem isLocusCover_of_closeds {k : Type u} [Field k] [CharZero k] {S : ClassicalPrestack k}
    {W : (smoothSeparatedFiniteType k).FullSubcategory} {Z : TopologicalSpace.Closeds W.obj.left}
    {Φ : S.toBasedCategory ⥤ᵇ (schemePrestack W.obj).toBasedCategory}
    (h : CoversLocus Φ {x | Set.range x.2.left ⊆ Z})
    (hΦ : ∀ a b, Function.Bijective (Φ.map : (a ⟶ b) → _)) :
    IsLocusCover Φ {x : (schemePrestack W.obj).obj | Set.range x.2.left ⊆ Z.compl} := by
  have hcut := cutOut_range W Z.compl
  have e : ((Z.compl : Set W.obj.left))ᶜ = Z := compl_compl _
  rw [e] at hcut
  exact ⟨⟨_, hcut, h⟩, hΦ⟩

namespace OneLabel

/-- Products of two crystals are supported where both factors are. -/
theorem zeroOver_of_sheafClass_eq_mul_two {k : Type u} [Field k] [CharZero k]
    {T P : ClassicalPrestack k} (G : Fin 2 → T.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {S : Fin 2 → Set P.obj} (hS : ∀ i {a b : P.obj}, (a ⟶ b) → a ∈ S i → b ∈ S i)
    (hcut : ∀ i, CutOut P (S i) (avoiding P (S i))) {D : Fin 2 → Crystals P}
    (hD : ∀ i, ZeroOver (avoiding P (S i)) (D i)) {K : Crystals T} (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap (G 0)) (sheafClass (D 0).as.as) *
        pullbackClass (deRhamMap (G 1)) (sheafClass (D 1).as.as)) :
    ZeroOver (avoiding T {a | ∀ i, (G i).obj a ∈ S i}) K := by
  refine mem_zeroCrystals_iff.1 (mem_zeroCrystals_of_sheafClass_eq_prod G hS hcut
    (D := fun i => (D i).as.as) hD (hK.trans ?_))
  rw [Fin.prod_univ_two]
  exact congrArg₂ (· * ·) (Prestack.pullbackClass_sheafClass _ _)
    (Prestack.pullbackClass_sheafClass _ _)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a N : ℕ}

section

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)
include hH P

/-- The framed chains of two bundles cover the pairs of lattices. -/
theorem isLocusCover_framedPairPoint : IsLocusCover (framedPairPoint ρ a N).functor
    {x | pointRange x ⊆ (framedPairLocus ρ a N).compl} :=
  isLocusCover_of_closeds (W := pairSmooth ρ (a + N)) (coversLocus_framedPairPoint hH P)
    bijective_map_framedPairPoint

/-- The framed chains of one bundle cover the lattices. -/
theorem isLocusCover_framedLinePoint : IsLocusCover (framedLinePoint ρ N).functor
    {x | pointRange x ⊆ (latticeLocus ρ N N).compl} :=
  isLocusCover_of_closeds (W := ambientSmooth ρ N) (coversLocus_framedLinePoint hH P)
    bijective_map_framedLinePoint

end

variable (ρ a N) in
/-- The last bundle of the framed chains of two bundles with given levels. -/
def lastLine : (framedPairs ρ a N).toBasedCategory ⥤ᵇ (framedLines ρ (a + N)).toBasedCategory :=
  restrictPointsLift (hP := lineLevel_of_hom) ((restrictPointsι (framedChains k H 2)
    (pairLevel ρ a N) pairLevel_of_hom).comp (framedRestrict k H ![1])) fun b =>
      b.property.hasLevel 1

omit [IsAlgClosed k] [CharZero k] in
/-- The last bundle as one of all framed chains. -/
theorem lastLine_comp_restrictPointsι : (lastLine ρ a N).comp (restrictPointsι (framedChains k H 1)
    (lineLevel ρ (a + N)) lineLevel_of_hom) = (restrictPointsι (framedChains k H 2)
      (pairLevel ρ a N) pairLevel_of_hom).comp (framedRestrict k H ![1]) :=
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- The lattice of the last bundle. -/
theorem lastLine_comp_framedLinePoint : (lastLine ρ a N).comp (framedLinePoint ρ (a + N)).functor =
    (framedPairPoint ρ a N).functor.comp (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (.of k)).map prod.snd)) := by
  have h : (framedPairPoint ρ a N).comp prod.snd = framedLattice 1 fun _ h => h.hasLevel 1 := by
    unfold NaturalPoint.comp
    congr 1
    exact funext fun P => prod.lift_snd _ _
  exact (congrArg NaturalPoint.functor h).symm

section

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}

omit [IsAlgClosed k] [CharZero k] in
/-- The level of the first two and of the last two bundles. -/
theorem setOf_pairLevel : {P | pairLevel ρ a N P} = {P | ∀ i,
    (![firstPair k H, lastPair k H] i).obj P ∈ {Q | ofLevel
      (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ (![N, a] i) 0 1 Q}} :=
  Set.ext fun P => pairLevel_iff.trans (Fin.forall_fin_two (p := fun i =>
    (![firstPair k H, lastPair k H] i).obj P ∈ {Q | ofLevel
      (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ (![N, a] i) 0 1 Q})).symm

omit [IsAlgClosed k] in
/-- Framed chains of two bundles with given levels cover what they are. -/
theorem isLocusCover_pairs : IsLocusCover (restrictPointsι (framedChains k H 2) (pairLevel ρ a N)
    pairLevel_of_hom) (avoiding _ {P | pairLevel ρ a N P}) := by
  refine isLocusCover_restrictPointsι pairLevel_of_hom ?_
  rw [setOf_pairLevel]
  exact cutOut_forall (fun i _ _ f h => ofLevel_of_hom ((![firstPair k H, lastPair k H] i).map f) h)
    fun i => (cutOut_ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ
      (![N, a] i) 0 1).preimage _

omit [IsAlgClosed k] in
/-- Framed chains of one bundle with a given level cover what they are. -/
theorem isLocusCover_lines : IsLocusCover (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
    lineLevel_of_hom) {x | (framedToLoops k H 1).obj x ∈ avoiding _ {Q | ofLevel
      (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}} := by
  refine isLocusCover_restrictPointsι lineLevel_of_hom ?_
  have e : {P | lineLevel ρ N P} = (framedToLoops k H 1).obj ⁻¹' {Q | ofLevel
      (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q} :=
    Set.ext fun _ => lineLevel_iff
  have h := (cutOut_ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ
    N 0 1).preimage (framedToLoops k H 1)
  exact e ▸ h

/-- **The product of two crystals of the Satake category** vanishes off chains of large levels. -/
theorem zeroOver_pairs {A B : ρ.SatakeCategory P} (hA : LevelFunctors.start A ≤ N)
    (hB : LevelFunctors.start B ≤ a) {K : Crystals (framedChains k H 2)}
    (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap (firstPair k H)) (sheafClass ((satakeCrystal L).obj A).as.as) *
        pullbackClass (deRhamMap (lastPair k H)) (sheafClass ((satakeCrystal L).obj B).as.as)) :
    ZeroOver (avoiding _ {P | pairLevel ρ a N P}) K := by
  have h : ∀ i, LevelFunctors.start (![A, B] i) ≤ ![N, a] i := Fin.forall_fin_two.2 ⟨hA, hB⟩
  rw [setOf_pairLevel]
  exact zeroOver_of_sheafClass_eq_mul_two ![firstPair k H, lastPair k H] (S := fun i => {Q |
      ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ (![N, a] i) 0 1 Q})
    (fun i _ _ f h => ofLevel_of_hom f h) (fun i => cutOut_ofLevel
      (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ (![N, a] i) 0 1)
    (D := fun i => (satakeCrystal L).obj (![A, B] i))
    (fun i => mem_zeroCrystals_iff.1 (L.supportedAt_toCrystals_of_start_le _ 0 1 (h i))) hK

end

end OneLabel
end SatakeTheory
end

import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.CentralLines
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ExteriorSheaves
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.PowerValues
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ShiftedPerverse
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TupleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.LatticeMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.TwistedPerversity
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction
import Canon.Lemmas.SatakeTheory.Unique.Proofs.InverseTwist
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Values on twisted representations are perverse

Let a map of families be linear over the crystals on tuples, and take representations of powers of a
connected reductive group to perverse crystals on the Grassmannian.  Then so does its composite with
the twist by a local system of the centre.

## Main results

* `MainEquivalence.exists_factor_twist`: the value on a twisted exterior product.
* `MainEquivalence.sendsRepresentationsToPerverse_twist`: all representations.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {A Hz : Type u} [CommRing A]
  [HopfAlgebra k A] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  (hA : HopfAlgebra.IsReductive k A) [CommRing Hz] [HopfAlgebra k Hz] {i : A →ₐc[k] Hz}
  {hi : IsCentreInclusion i} {BG BZ : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {ηZ : classifyingPoints k Hz ⟶ BZ.obj} (hη : IsClassifyingStack k A η)
  (hηZ : IsClassifyingStack k Hz ηZ)
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj} (hm : IsCentralAction η ηZ hi m)
  (τ : LanglandsStatement.schemeDeRham X ⟶ BZ)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hS' : IsIdentityOnTuples S) {n : ℕ}

include hH hS in
/-- Isomorphic objects have isomorphic values on the Grassmannian. -/
theorem nonempty_valueRestriction_iso {v w : (representationFamily X BG) _⦋0⦌}
    (e : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG)) v ≅
      HomotopyCategory.mk w)
    (he : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (oneColour.{u} n true))
      e.hom)
    (hM hM') : Nonempty (hoObj (grassmannianRestriction (n := n) (S.app _ v).1 hM) ≅
      hoObj (grassmannianRestriction (n := n) (S.app _ w).1 hM')) := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have hp : (S ≫ (automorphicFamily k H X).ι) ≫ LanglandsSpectral.localProjection k H X =
      representationFamily.proj X BG := (Category.assoc _ _ _).trans hS.choose
  exact nonempty_iso_grassmannianRestriction (leftFibrations_chains (X := X) hH).1 hH
    ((mapHo (S ≫ (automorphicFamily k H X).ι)).mapIso e) (Hecke.isHomLift_map
      ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hp)) he) hM hM'

include hH hA hη hηZ hm hS hS'

/-- **The value on a twisted exterior product** of irreducible representations is that on the
product, times an invertible crystal. -/
theorem exists_factor_twist {U : Fin (n + 1) → FDComod.{u, u} k A} (hU : ∀ i, Simple (U i))
    {c : Fin (n + 1) → SheafClasses BG} (hc : ∀ i, IsRepresentationClass η (degreeZero (U i)) (c i))
    {x : (QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hx : sheafClass x = ∏ i, pullbackClass (ObjectProperty.homMk (powerEval BG (n + 1) i)) (c i))
    (hM hM') :
    ∃ l l' : SheafClasses (grassmannianGerbe k H X n).deRham, l * l' = 1 ∧
      l ∈ boundedClasses (grassmannianGerbe k H X n).deRham ∧
      l' ∈ boundedClasses (grassmannianGerbe k H X n).deRham ∧
      sheafClass (grassmannianRestriction (n := n)
        (S.app _ ((representationFamily.twist X m τ).app _ (powerObject X x).1)).1 hM') =
          l * sheafClass (grassmannianRestriction (S.app _ (powerObject X x).1).1 hM) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hl := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hF : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hl (isPushforwardClosed_isHalfTwisted hH)
  have := hl.1
  have := hF.1
  choose l l' hll' hl hl' hlc using fun i => exists_centralLine hA hη hηZ hm τ (hU i) (hc i)
  obtain ⟨N, hN⟩ := exists_sheafClass_eq (pullbackClass (movedValues X m τ n) (sheafClass x))
  obtain ⟨e, he⟩ := exists_iso_twist_power X m τ hN
  let g := deRhamMap (grassmannianChains hL n) ≫ (chainsIso hL _).hom
  have hb {l : Fin (n + 1) → SheafClasses (LanglandsStatement.schemeDeRham X)}
      (h : ∀ i, l i ∈ bundleClasses (LanglandsStatement.schemeDeRham X)) :
      ∏ i, pullbackClass (g ≫ heckeCurve hL i) (l i) ∈
        boundedClasses (grassmannianGerbe k H X n).deRham :=
    mem_boundedClasses_of_mem_bundleClasses (Submonoid.prod_mem (bundleClasses _) fun i _ =>
      pullbackClass_mem_bundleClasses _ (h i))
  refine ⟨∏ i, pullbackClass (g ≫ heckeCurve hL i) (l i),
    ∏ i, pullbackClass (g ≫ heckeCurve hL i) (l' i), ?_, hb hl, hb hl', ?_⟩
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← map_mul, hll', map_one]
  · have hv (N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) :
        (S.app _ ((fromSpreadSheaves X BG n).app _ N).1).1.1 =
          ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)) :=
      ComposableArrows.ext₀ (twistedIndex_value hS _)
    have key N hN := sheafClass_grassmannianRestriction hL
      (S.app _ ((fromSpreadSheaves X BG n).app _ N).1) hN (twistedIndex_value hS _)
    obtain ⟨a⟩ := nonempty_valueRestriction_iso hH hS e he hM' (hv N)
    refine (sheafClass_eq_iff.2 ⟨a⟩).trans (((key N _).trans ?_).trans
      (congrArg (_ * ·) (key _ hM).symm))
    refine (congrArg (pullbackClass g) (valueClass_prod hL hH hF hS hS' (hN.trans
      ((pullbackClass_movedValues X m τ hlc hx).trans
        (congrArg _ (pullbackClass_sheafClass _ _)))))).trans ?_
    exact (map_mul (pullbackClass g) _ _).trans (congrArg (· * _) ((map_prod (pullbackClass g) _
      _).trans (Finset.prod_congr rfl fun i _ => pullbackClass_pullbackClass _ _ _)))

/-- **The composite with a twist takes representations to perverse crystals.** -/
theorem sendsRepresentationsToPerverse_twist
    (h : SendsRepresentationsToPerverse η fun F => (S ≫ (automorphicFamily k H X).ι).app _ F) :
    SendsRepresentationsToPerverse η fun F =>
      ((representationFamily.twist X m τ ≫ S) ≫ (automorphicFamily k H X).ι).app _ F := by
  intro n V v hv hM
  have hS₁ := preservesValuesAndColimits_comp
    (preservesValuesAndColimits_centralTwist hη hηZ hm τ) hS
  obtain ⟨Φ, hΦ, hΦS⟩ := exists_powerValues hH hS n
  obtain ⟨Φ', hΦ', hΦS'⟩ := exists_powerValues hH hS₁ n
  obtain ⟨-, E, hE, -⟩ := id hv
  obtain ⟨d, x, r, ⟨hc⟩, hx⟩ := exists_exteriorSum hA hη hE
  have hO := isGivenByRepresentation_fromSpreadSheaves (X := X) hE
    (pullbackClass_sheafClass (spreadValues X BG n) E).symm
  have ht {T : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
      (hT : PreservesValuesAndColimits (representationFamily.proj X BG)
        (automorphicFamily.proj k H X) T) (y) : (T.app _ (powerObject X y).1).1.1 =
          ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)) :=
    ComposableArrows.ext₀ (twistedIndex_value hT _)
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη hv hO
  obtain ⟨a⟩ := nonempty_valueRestriction_iso hH hS₁ e he hM (ht hS₁ E)
  obtain ⟨b⟩ := hΦS' E (ht hS₁ E)
  obtain ⟨b₀⟩ := hΦS E (ht hS E)
  have h₀ : HasPerverseShift (grassmannianGerbe k H X n) (n + 1) (Φ.obj (hoObj E)) :=
    .of_retract (.ofIso b₀) (h n V _ hO _)
  refine HasPerverseShift.of_retract (s := n + 1) (.ofIso (a ≪≫ b.symm))
    (hasPerverseShift_of_cofan Φ' hc fun j => ?_)
  obtain ⟨U, c, hU, hc, hxj⟩ := hx j
  obtain ⟨l, l', hl, hb, hb', hf⟩ := exists_factor_twist hH hA hη hηZ hm τ hS hS' hU hc hxj
    (ht hS _) (ht hS₁ _)
  obtain ⟨d⟩ := hΦS (x j) (ht hS _)
  obtain ⟨d'⟩ := hΦS' (x j) (ht hS₁ _)
  exact .of_retract (.ofIso d') (hasPerverseShift_of_mul hl hb hb' hf
    (.of_retract ((Retract.ofIso d.symm).trans ((r j).map Φ)) h₀))

end MainEquivalence

end

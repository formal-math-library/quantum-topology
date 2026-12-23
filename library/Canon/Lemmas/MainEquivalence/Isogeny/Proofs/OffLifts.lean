import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianAdjoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianFields
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OneLabelLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationJoins
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VanishingJoins

/-!
# Colours that come from the dual cover

An isogeny `G₁ → G₂` of reductive groups, or the inclusion of a factor of a product, embeds the
affine Grassmannians of `G₁` in those of `G₂`, and its dual restricts representations of the dual
group of `G₁` to the dual group of `G₂`.  The sheaves that a Satake map of `G₂` gives to restricted
representations are zero at the points that do not come from `G₁`: this holds for one label, hence
for joins of such values, and the value at every representation of a power is a retract of a join.

## Main results

* `MainEquivalence.mem_zeroCrystals_pointsOff`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SatakeTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke (twistedIndex)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ Hd₁ Hd₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  {φd : Hd₁ →ₐc[k] Hd₂} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG₁ BG₂ : Prestack k} {η₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj}
  {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj} {r : BG₂ ⟶ BG₁}
  (hφ : DetTransfer.{u, u + 1} φ)
  {S : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}

/-- **Colours that come from the dual cover** are zero at the points of the affine Grassmannians
that do not come from `G₁`. -/
theorem mem_zeroCrystals_pointsOff (h : KeepsPositions P₁ P₂ φ f)
    (hi : IsIntegralHom (SatakeTheory.MainEquivalence.isogenyHom φ).left)
    (hd : KeepsHighestWeights Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
    (hHd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hη₂ : IsClassifyingStack k Hd₂ η₂) (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) {n : ℕ}
    {V : PowerRepresentation k Hd₁ (n + 1)} {F : (representationFamily X BG₁ : SSet.{u + 1}) _⦋0⦌}
    (hF : IsGivenByRepresentation X η₁ n V F) (hM) :
    grassmannianRestriction (n := n)
        ((representationRestriction X r ≫ S ≫ (automorphicFamily k H₂ X).ι).app _ F) hM ∈
      zeroCrystals _ (pointsOff (grassmannianMap hφ n hH₂)) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH₂
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H₂ X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH₂)
  have := hA.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H₂ X)
  have := hq.1
  have hR₁ := isCoCartesianFibration_representationFamily X BG₁
  have := hR₁.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG₁)
  have hQ := hasTuples_automorphicFamily hH₂ hA
  let T := representationRestriction X r ≫ S
  have hT : PreservesValuesAndColimits (representationFamily.proj X BG₁)
      (automorphicFamily.proj k H₂ X) T :=
    preservesValuesAndColimits_comp (preservesValuesAndColimits_representationRestriction X r) hS.1
  let Φ := fibreMap (q := sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X)) (T ≫ (automorphicFamily k H₂ X).ι) hT.choose
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
  obtain ⟨_, -, _, -, hg, -, -, -, hs⟩ := exists_representationSections hη₁
  have hR := fun V => exists_isGivenBy_representationFunctor X hg V (hs V)
  let R := representationFunctor X hg
  obtain ⟨U, J, hJ, ⟨ρ⟩⟩ := exists_isValueJoin_retract hHd₁ hη₁ hR
    (F := ⟨F, (vertex_mem_fibre_iff _ _ _).2 hF.choose⟩) hF
  let G := imageFunctor hA hQ R hT
  have hJ' : G.IsValueJoin U (joinSteps n (Equiv.refl _)) (HomotopyCategory.mk (T.app _ J.1)) :=
    hJ.map (keepsAt_of_preservesValuesAndColimits hR₁ hA hT) fun V => ⟨Iso.refl _,
      IsHomLift.id (G.obj_toFunctor V)⟩
  have hM' : (T.app _ J.1).1.1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)) :=
    (vertex_mem_fibre_iff _ _ _).1 (Φ.app _ J).2
  have hv := isZeroAtFields_of_isValueJoin (hφ := hφ) hA hH₁ hH₂ (fun V M hM e => by
    obtain ⟨v, hv, hv'⟩ := hR V
    obtain rfl : T.app _ v = M :=
      congrArg (fun x => x.as.as) ((congrArg (mapHo T).obj hv).symm.trans e)
    exact isZeroAtFields_satake hφ h hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₂ hS
      (isGivenByRepresentation_restriction hη₁ hr hv') hM) hJ' hM'
  obtain ⟨E, hE⟩ := exists_grassmannianFunctor (k := k) (H := H₂) (X := X) n
  exact mem_zeroCrystals_pointsOff_of_fields (bijective_grassmannianMap_map hφ hi hH₁ hH₂ n)
    (isUniversallyLeftAdjointable_grassmannianMap hφ hi hH₁ hH₂ n)
    (isSeenAtFields_grassmannianRoots hH₂ n) (hv.of_retract ((Retract.ofIso
      (hE (Φ.app _ ⟨F, (vertex_mem_fibre_iff _ _ _).2 hF.choose⟩) hM).some.symm).trans
        (((ρ.map (hoFunctor.map Φ).toFunctor).map (hoFunctor.map E).toFunctor).trans
          (.ofIso (hE (Φ.app _ J) hM').some))))

end MainEquivalence

end

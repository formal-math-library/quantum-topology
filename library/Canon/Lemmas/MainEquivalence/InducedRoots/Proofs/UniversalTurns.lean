import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.AloneProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SeenPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointSquare

/-!
# Products of colours on parts of the induced pairs

Colours act in turn along the chains with an intermediate point, and their product along chains with
one step.  On a part of these chains the product is universal if it vanishes at the chains with an
intermediate point whose ends lie in the part while they do not.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_toOneStep`: homology along the chains in turn.
* `MainEquivalence.isUniversalOn_joinedSecond`, `MainEquivalence.isUniversalOn_joinedFirst`:
  products of colours of the two groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct restrictPointsι)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.Operators (IsUniversalArrow)
open LanglandsTheory.Kashiwara (CutOut)

namespace MainEquivalence

/-- **The chains by which colours act in turn**: homology along the chains by which their product
acts. -/
theorem isUniversallyLeftAdjointable_toOneStep {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {C : FactorisationOperad.{u + 1}}
    {n : ℕ} (s : C ⟶ (heckeObject n).points) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (imagedPart hG (toOneStep s))) := by
  have hsq := toJoined_comp_toOutput s
  have w := (imagedAlong_comp (q := HeckeChain.toBase χ hχ)
    (hlift := exists_isHomLift_of_leftFibrations hG)
    (hfac := existsUnique_factor_of_leftFibrations hG) _ _).symm.trans
      ((congrArg imagedAlong hsq).trans (imagedAlong_comp _ _))
  exact isUniversallyLeftAdjointable_of_pairLift
    (isEquivalence_fibre_imagedSquare hsq (isObjectPullback_joined hH χ hχ s) w)
    (isUniversallyLeftAdjointable_imagedAlong_toOutput hH hG (joinedColours s))

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P}
  {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points}
  (hs : ∀ a, s.index a = some (0 : Fin 1)) {T K : 𝒳} (hT : P.obj T = C)
  (hK : P.obj K = (heckeObject n).points) {a : T ⟶ K} (ha : P.IsStronglyCocartesian s a)
  {A : ObjectProperty (rootedCurveFibre L (joinedAction s)).obj}
  {hA : ∀ {x y : (rootedCurveFibre L (joinedAction s)).obj}, (x ⟶ y) → A x → A y}
  {B : ObjectProperty (rootedCurveFibre L (mapOperation (heckeMap.{u + 1} n))).obj}
  {hB : ∀ {x y : (rootedCurveFibre L (mapOperation (heckeMap.{u + 1} n))).obj},
    (x ⟶ y) → B x → B y} {O O'} (hA' : CutOut _ {z | A z} O) (hB' : CutOut _ {z | B z} O')

include hφ hH₁ hH₂ hs hA' hB'

/-- **Products of colours of `G` are universal on a part of the chains for `M`.** -/
theorem isUniversalOn_joinedSecond
    {R₀ : ColourReadings (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) P}
    (hR : ∀ ρ, R₀.read ρ ⋙ pullAlongMap (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM) (PairedChain.toSecond_comp _) ρ =
        R₁.read ρ)
    (hP : R₀.HasProducts) {f : SheafClasses (rootedCurveFibre L₂ (joinedAction s)).deRham}
    (hf : ∀ {M : sheafColours (imagedChains hG (joinedAction s)).deRham}
      (m : R₀.letters hT s ⟶ ((valueColours _).obj M).1), IsUniversalArrow (valuePositions _) m →
        (valuePositions _).IsHomLift ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
          (RootTuple.operation (joinedColours s)))) m →
        toSkeleton M = pullbackClass (deRhamMap ((imagedFibre hG _).comp (chainProjection hG _))) f)
    (hoff : ∀ c ∈ pointsOff ((restrictPointsι _ A hA).comp
        ((twistedFibre (StackLine.Iso.refl _) _).comp (toCurveLifts i (toOneStep s)))),
      IsField ((curveLifts i (toOneStep s)).p.obj c) → (∃ b, B b ∧
        Nonempty ((twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj b ⟶ c.snd)) →
          VanishesAt f c.fst) :
    IsUniversalOn (restrictPairsOverι_comp i hG hM (toOneStep s) A hA B hB)
      ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
        (RootTuple.operation (joinedColours s)))) (R₁.joined hT hK ha.toIsHomLift) := by
  have hE := isEmbeddedPart_restrictedMap_over (hT := fun m => hB ((imagedCurve i hG hM _).map m))
    (hS := fun m => hA ((imagedCurve i hG hM _).map m))
    (isEmbeddedPart_of_cutOut (hA'.preimage (imagedCurve i hG hM (joinedAction s))))
    (isEmbeddedPart_inducedPairs i hφ hH₁ hH₂ (o := toOneStep s) rfl hG hM)
  have hS := isSeenAtFields_secondPart i hφ hH₁ hH₂ hG hM (o := toOneStep s) rfl
    (isEmbeddedPart_of_cutOut (hW := fun m => hB ((imagedCurve i hG hM _).map m))
      (hB'.preimage (imagedCurve i hG hM _)))
  refine ColourReadings.isUniversalOn_joined (R := R₁) (R₀ := R₀) hR hT hK ha.toIsHomLift
    (restrictPairsOverι_comp i hG hM (toOneStep s) A hA B hB)
    (restrictedMap_comp (hS := inducedOver.of_hom hA hB)
      (hT := fun m => hB ((imagedCurve i hG hM _).map m)) (fun _ h => h.2)
      (imagedAlong_imagedMap (PairedChain.toSecond_comp _) _ _).symm)
    (hP hs hT hK ha) (isUniversallyLeftAdjointable_toOneStep hH₂ hG s) hE hS
    fun {M} m hm hm' y hy hy' => ?_
  obtain ⟨c, hc, hcf, ⟨g⟩, hg⟩ := exists_curveLift_mem_pointsOff (hA := hA)
    (hT := fun m => hB ((imagedCurve i hG hM _).map m)) hy
  have hv : VanishesAt f ((chainProjection hG _).obj ((imagedFibre hG _).obj y.fst)) :=
    (hoff c hc (hcf ▸ hy') ⟨_, y.snd.property, hg⟩).of_hom ((chainProjection hG _).map g)
  exact (congrArg (VanishesAt · y.fst) (hf m hm hm')).mpr ((vanishesAt_pullbackClass_iff _).2 hv)

/-- **Products of colours of `M` are universal on a part of its chains.** -/
theorem isUniversalOn_joinedFirst
    {R₀ : ColourReadings (exists_isHomLift_of_leftFibrations hM)
      (existsUnique_factor_of_leftFibrations hM) P}
    (hR : ∀ ρ, R₀.read ρ ⋙ pullAlongMap (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM) rfl ρ = R₁.read ρ)
    (hP : R₀.HasProducts) {f : SheafClasses (rootedCurveFibre L (joinedAction s)).deRham}
    (hf : ∀ {M : sheafColours (imagedChains hM (joinedAction s)).deRham}
      (m : R₀.letters hT s ⟶ ((valueColours _).obj M).1), IsUniversalArrow (valuePositions _) m →
        (valuePositions _).IsHomLift ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
          (RootTuple.operation (joinedColours s)))) m →
        toSkeleton M = pullbackClass (deRhamMap ((imagedFibre hM _).comp (chainProjection hM _))) f)
    (hoff : ∀ c, ¬ A c → IsField ((rootedCurveFibre L (joinedAction s)).p.obj c) →
      VanishesAt f c) :
    IsUniversalOn (restrictPairsOverι_comp i hG hM (toOneStep s) A hA B hB)
      ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
        (RootTuple.operation (joinedColours s)))) (R₁.joined hT hK ha.toIsHomLift) := by
  have hE := isEmbeddedPart_restrictedMap_over (hT := fun m => hB ((imagedCurve i hG hM _).map m))
    (hS := fun m => hA ((imagedCurve i hG hM _).map m))
    (isEmbeddedPart_of_cutOut (hA'.preimage (imagedCurve i hG hM (joinedAction s))))
    (isEmbeddedPart_of_isPointEquivalence (isPointEquivalence_sourcePairs i hG hM (toOneStep s)))
  have hS := isSeenAtFields_firstPart i hφ hH₁ hH₂ hG hM (toOneStep s)
    (isEmbeddedPart_of_cutOut (hW := fun m => hB ((imagedCurve i hG hM _).map m))
      (hB'.preimage (imagedCurve i hG hM _)))
  refine ColourReadings.isUniversalOn_joined (R := R₁) (R₀ := R₀) hR hT hK ha.toIsHomLift
    (restrictPairsOverι_comp i hG hM (toOneStep s) A hA B hB)
    (restrictedMap_comp (hS := inducedOver.of_hom hA hB)
      (hT := fun m => hB ((imagedCurve i hG hM _).map m)) (fun _ h => h.2)
      (imagedAlong_imagedMap rfl _ _).symm)
    (hP hs hT hK ha) (isUniversallyLeftAdjointable_toOneStep hH₁ hM s) hE hS
    fun {M} m hm hm' y hy hy' => ?_
  obtain ⟨c, hc, hc', ⟨g⟩⟩ := exists_curve_of_mem_pointsOff (hA := hA)
    (hT := fun m => hB ((imagedCurve i hG hM _).map m)) hy hy'
  have hv : VanishesAt f ((chainProjection hM _).obj ((imagedFibre hM _).obj y.fst)) :=
    (hoff c hc hc').of_hom ((chainProjection hM _).map g)
  exact (congrArg (VanishesAt · y.fst) (hf m hm hm')).mpr ((vanishesAt_pullbackClass_iff _).2 hv)

end MainEquivalence

end

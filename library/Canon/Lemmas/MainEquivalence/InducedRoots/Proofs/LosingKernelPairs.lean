import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalWeights
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.SplitCrystals
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChangedLabels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.TurnKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.TurnLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.UniversalTurns

/-!
# Products of sheaves are universal where degrees are lost

Let `M` be a Levi subgroup of a reductive group `G`.  Sheaves of representations of the dual groups
act on modules for `M` and for `G`.  If the kernels of two sheaves live where given degrees are
lost, or have poles of at most these orders, the product of the two sheaves is universal on the
chains of `M` that lose these degrees in turn.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalLosing_source`: sheaves for the Levi subgroup.
* `SatakeTheory.MainEquivalence.isUniversalLosing_induced`: sheaves for the group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori SatakeTheory.HeckeKernel
  SatakeTheory.ModuleFibre LanglandsTheory.Hecke
open DerivedGeometry.Prestack (SheafClasses)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Parabolic (fixedIdeal innerAction)
open _root_.MainEquivalence
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Map

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)

/-- **Readings at objects that a functor carries to chains** are inverse images of those at the
chains. -/
theorem read_comp_pullAlongMap (z : RepresentationsAlone hχ S) (ρ : HeckeOperation.{u}) :
    (z.readings (satakeReadings hS hG hL hA (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (F := 𝟭 _) rfl)).read ρ ⋙
      pullAlongMap (hlift := hlift) (hfac := hfac) hF ρ =
        (z.readings (satakeReadings hS hG hL hA hlift hfac hF)).read ρ := by
  have e := homotopyReading_imagedMap (hlift := hlift) (hfac := hfac)
    (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hF ρ hA
      (globalAutomorphicFamily χ hχ).ι rfl
  exact ImagedReadings.comap_read_comp (R := (keepsLifts_satakeValues hχ hS hG hL hA).readings
    (ownReadings hG hA)) z.alone z.isHomLift_toHecke _ (ImagedReadings.comap_read_comp
      (R := ownReadings hG hA) (satakeValues hχ S)
        (keepsLifts_satakeValues hχ hS hG hL hA).isHomLift_of_comp _ e)

end Map

section Turn

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {n r t : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1))
  (hq : Function.Surjective q) {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) (v w : ℤ)

include hW

/-- The chains of two colours that lose given degrees in turn are cut out by equations. -/
theorem cutOut_losesTurn : CutOut (rootedCurveFibre L (joinedAction (pairJoin.{u} q hq)))
    {z | losesTurn L q hq W v w z} (avoiding _ {z | losesTurn L q hq W v w z}) :=
  OneLabel.cutOut_and (fun f => losesDegree.of_hom L _ W v
      ((firstOfPair L q hq id).map ((turnTransport L q hq).map f)))
    (fun f => losesDegree.of_hom L _ W w
      ((laterOfPair L q hq id).map ((turnTransport L q hq).map f)))
    ((cutOut_losesDegree L _ hW v).preimage ((turnTransport L q hq).comp (firstOfPair L q hq id)))
    ((cutOut_losesDegree L _ hW w).preimage ((turnTransport L q hq).comp (laterOfPair L q hq id)))

end Turn

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) (hH' : IsReductive k H')
  {π : H →ₐc[k] H'} (hπ : Function.Surjective π) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)
  {n r t : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1) {v w : ℤ}

section Source

variable (z : RepresentationsAlone hχ' S') {A : sheafColours (spreadPrestack X BM (Labels.{u} n))}
  {B : sheafColours (spreadPrestack X BM (Labels.{u} r))}
  {f₁ : SheafClasses (labelsActionFibre L' (q ∘ leftLabel n r)).deRham}
  {f₂ : SheafClasses (labelsActionFibre L' (q ∘ rightLabel n r)).deRham}
  (h₁ : IsActionKernelClass S' hM (q ∘ leftLabel n r) (toSkeleton A) f₁)
  (h₂ : IsActionKernelClass S' hM (q ∘ rightLabel n r) (toSkeleton B) f₂)
  (hv : ∀ x, ¬ losesDegree L' _ W v x → IsField ((labelsActionFibre L' _).p.obj x) →
    VanishesAt f₁ x)
  (hw : ∀ x, ¬ losesDegree L' _ W w x → IsField ((labelsActionFibre L' _).p.obj x) →
    VanishesAt f₂ x)

include hH hH' hπ hK' hW₁ h₁ h₂ hv hw in
/-- **Products of sheaves for the Levi subgroup** are universal where given degrees are lost if the
kernels vanish elsewhere. -/
theorem isUniversalLosing_source {T J} {a : T ⟶ (K'.colour ⟨n, Fin.elim0⟩).obj A}
    {b : T ⟶ (K'.colour ⟨r, Fin.elim0⟩).obj B} {j : T ⟶ J}
    (ha : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (keepFirst n r) a)
    (hb : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (actFirstMap n r).points b)
    (hj : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (pairJoin q hq) j)
    (hT hJ) :
    (z.readings (sourceSatakeReadings i hS' hG hM hL' hA')).IsUniversalLosing hG hM q hq W
      v w hT hJ hj.toIsHomLift :=
  isUniversalOn_joinedFirst (s := pairJoin.{u} q hq) (A := losesTurn L' q hq W v w)
    (hA := losesTurn.of_hom) (B := losesStep L' t W (v + w)) (hB := losesStep.of_hom) i
    (IsIntegralHom.SpecMap_iff.2 (RingHom.isIntegral_of_surjective _ hπ)) hH' hH hG hM
    (fun (i : Fin 2) => match i with | 0 => rfl | 1 => rfl) hT hJ hj
    (cutOut_losesTurn L' q hq hW₁ v w)
    ((cutOut_losesDegree L' id hW₁ (v + w)).preimage (rootedCurveTransport L' (toWholeAction t)))
    (read_comp_pullAlongMap hS' hM hL' hA' rfl z)
    (hasProducts_satakeReadings hS' hM hL' hA' (F := 𝟭 _) rfl hH'
      (fun _ _ _ => inferInstanceAs (𝟭 _).IsEquivalence) z)
    (fun _ => toSkeleton_turn_sheaves hM q hq hS' hL' hA' hK' z hH' ha hb hT h₁ h₂)
    (vanishesAt_turn_of_not_losesTurn hv hw)

end Source

section Induced

variable {P : Pinning k H Λ} {P' : Pinning k H' Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l)
  (hker : RingHom.ker π = fixedIdeal (innerAction P.torus) l)
  (hpos : P'.positiveRoots = {α ∈ P.positiveRoots | l α = 0})
  {V : FDComod.{u, u} k H} {v₀ : V} {ξ : V →ₗ[k] k}
  (hv₀ : FDComod.weightSpace P.torus V (P.twoRho - P'.twoRho) = k ∙ v₀) (hξv : ξ v₀ = 1)
  (hξ : ∀ ν, ν ≠ P.twoRho - P'.twoRho → ∀ x ∈ FDComod.weightSpace P.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ P.twoRho - P'.twoRho → FDComod.weightSpace P.torus V ν ≠ ⊥ →
    l ν < l (P.twoRho - P'.twoRho))
  (hW : ∀ x : W, W.coact x = x ⊗ₜ[k] π (FDComod.coeffMap V ξ v₀))
  {m : ℕ} (e : Module.Basis (Fin m) k V) (z : RepresentationsAlone hχ S)
  {A : sheafColours (spreadPrestack X BG (Labels.{u} n))}
  {B : sheafColours (spreadPrestack X BG (Labels.{u} r))}
  {f₁ : SheafClasses (labelsActionFibre L (q ∘ leftLabel n r)).deRham}
  {f₂ : SheafClasses (labelsActionFibre L (q ∘ rightLabel n r)).deRham}
  (h₁ : IsActionKernelClass S hG (q ∘ leftLabel n r) (toSkeleton A) f₁)
  (h₂ : IsActionKernelClass S hG (q ∘ rightLabel n r) (toSkeleton B) f₂)
  {ν₁ : Fin (n + 1) → ℤ} {ν₂ : Fin (r + 1) → ℤ} (hν₁ : ∑ i, ν₁ i = v) (hν₂ : ∑ i, ν₂ i = w)
  (hv : HasKernelPoles (fun j ↦ ∑ i with (q ∘ leftLabel n r) i = j, ν₁ i) (FDComod.coeff V e) f₁)
  (hw : HasKernelPoles (fun j ↦ ∑ i with (q ∘ rightLabel n r) i = j, ν₂ i) (FDComod.coeff V e) f₂)

include hH hH' hK hl hπ hker hpos hv₀ hξv hξ hlt hW₁ hW h₁ h₂ hν₁ hν₂ hv hw in
/-- **Products of sheaves for the group** are universal where given degrees are lost if the kernels
have poles of at most these orders. -/
theorem isUniversalLosing_induced {T J} {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A}
    {b : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj B} {j : T ⟶ J}
    (ha : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian (keepFirst n r) a)
    (hb : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (actFirstMap n r).points b)
    (hj : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian (pairJoin q hq) j)
    (hT hJ) :
    (z.readings (inducedSatakeReadings i hS hG hM hL hA)).IsUniversalLosing hG hM q hq W
      v w hT hJ hj.toIsHomLift := by
  subst hν₁ hν₂
  have := hH'.1
  exact isUniversalOn_joinedSecond (s := pairJoin.{u} q hq)
    (A := losesTurn L' q hq W (∑ i, ν₁ i) (∑ i, ν₂ i)) (hA := losesTurn.of_hom)
    (B := losesStep L' t W (∑ i, ν₁ i + ∑ i, ν₂ i)) (hB := losesStep.of_hom) i
    (IsIntegralHom.SpecMap_iff.2 (RingHom.isIntegral_of_surjective _ hπ)) hH' hH hG hM
    (fun (i : Fin 2) => match i with | 0 => rfl | 1 => rfl) hT hJ hj
    (cutOut_losesTurn L' q hq hW₁ _ _)
    ((cutOut_losesDegree L' id hW₁ _).preimage (rootedCurveTransport L' (toWholeAction t)))
    (read_comp_pullAlongMap hS hG hL hA (PairedChain.toSecond_comp _) z)
    (hasProducts_satakeReadings hS hG hL hA (F := 𝟭 _) rfl hH
      (fun _ _ _ => inferInstanceAs (𝟭 _).IsEquivalence) z)
    (fun _ => toSkeleton_turn_sheaves hG q hq hS hL hA hK z hH ha hb hT h₁ h₂)
    (fun _ => vanishesAt_turn_of_mem_pointsOff hH P.toBorelTorus hl
      (fun α hα c h => (apply_twoRho_sub (T' := P'.toBorelTorus) hpos hH hl hα h).2.symm)
      hv₀ hξv hξ hlt hπ hker hW₁ hW i e hv hw)

end Induced

end SatakeTheory.MainEquivalence

end

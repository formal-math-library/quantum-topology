import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedReadings
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedParts

/-!
# Induced chains with chosen images are an embedded part

Let `M → G` be an integral map of reductive groups, such as the inclusion of a closed subgroup.  The
chains for `M` with chosen images, on the curve and on the discs of both groups, map on the nose to
the chains for `G` with chosen images.  Along a map of operations that does not change the module
they are an embedded part of the chains for `G` with a reduction of a part to `M`.

## Main results

* `MainEquivalence.isPointEquivalence_pairInclusion`: the chains over the module as output.
* `MainEquivalence.isEmbeddedPart_inducedPairs`: the embedded part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence

namespace MainEquivalence

section Pairs

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'}

/-- The chains on the curve are over their operations and algebras. -/
theorem inclLeft_comp_inducedPair : Collage.inclLeft ⋙ InducedPair.toBase i hχ hχ' =
    rootedCurveBase L' ⋙ ModuleOperation.toOperation.prod (𝟭 _) :=
  inclLeft_comp_toBase χ' hχ'

variable {i} in
/-- Chains over an operation with the module as output are chains on the curve. -/
theorem exists_inclLeft_eq {ρ : ModuleOperation.{u + 1}} (y : InducedPair i hχ hχ')
    (hy : ((InducedPair.toBase i hχ hχ').obj y).1 = ModuleOperation.toOperation.obj ρ) :
    ∃ x : RootedGlobalChain.{u, u + 1} L', ((rootedCurveBase L').obj x).1 = ρ ∧
      Collage.inclLeft.obj x = y := by
  rcases y with A | ⟨B | s, T, hB⟩
  · exact ⟨A, eq_of_toOperationObj_eq hy, rfl⟩
  · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom hy)).elim
  · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom hy)).elim

variable (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

/-- **Over an operation with the module as output the chains are those on the curve.** -/
theorem isPointEquivalence_pairInclusion (ρ : ModuleOperation.{u + 1}) :
    IsPointEquivalence (fibreFunctor Collage.inclLeft ModuleOperation.toOperation
      (inclLeft_comp_inducedPair i) (rootedCurveBase_exists_lift L')
      (rootedCurveBase_existsUnique_factor L') (InducedPair.exists_isHomLift (i := i) hG hM)
      (InducedPair.existsUnique_factor (i := i) hG hM) ρ) :=
  have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
  PointArrows.isPointEquivalence_fibreFunctor (fun _ _ => Function.bijective_id) exists_inclLeft_eq

end Pairs

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {Y Y' Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {g : Y' ⟶ Z}
  {o : mapOperation f ⟶ mapOperation g} (ho : o.post = 𝟙 Z)

include hφ hH₁ hH₂ ho

/-- Chains with roots on the curve are an embedded part of the induced ones with a reduction of a
part. -/
theorem isEmbeddedPart_toInducedLifts :
    IsEmbeddedPart (PointArrows.toImageLifts (rootedCurveBase_exists_lift L)
      (rootedCurveBase_existsUnique_factor L) (rootedCurveBase_exists_lift L₂)
      (rootedCurveBase_existsUnique_factor L₂) (inducedRoots i) rfl o) :=
  (PointArrows.isEmbeddedPart_toImageLifts_iff (J := 𝟭 _)
    (I := twistedChains (StackLine.Iso.refl (L.tensor (R.tensor R)))) (I' := 𝟭 _)
    (R := inducedRoots i) (S := rootedGlobalFunctor X i) (hI := rfl) (hI' := rfl) (hS := rfl)
    (hq := rootedCurveBase_exists_lift _) (hq' := rootedCurveBase_existsUnique_factor _)
    (hs := rootedCurveBase_exists_lift L₂) (hs' := rootedCurveBase_existsUnique_factor L₂)
    rfl (isPointEquivalence_twistedFibre _) fun _ => ⟨fun _ _ => Function.bijective_id,
      fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩).2 (isEmbeddedPart_toCurveLifts i hφ hH₁ hH₂ ho)

variable {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

/-- The same for chains of all outputs. -/
theorem isEmbeddedPart_toPairLifts :
    IsEmbeddedPart (PointArrows.toImageLifts (InducedPair.exists_isHomLift (i := i) hG hM)
      (InducedPair.existsUnique_factor (i := i) hG hM) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (PairedChain.toSecond _)
      (PairedChain.toSecond_comp _) (ModuleOperation.toOperation.map o)) :=
  (PointArrows.isEmbeddedPart_toImageLifts_iff (J := ModuleOperation.toOperation)
    (I := Collage.inclLeft) (I' := Collage.inclLeft) (R := inducedRoots i)
    (S := PairedChain.toSecond _) (hI := inclLeft_comp_inducedPair i)
    (hI' := inclLeft_comp_toBase χ hχ) (hR := rfl) (hS := PairedChain.toSecond_comp _) rfl
    (isPointEquivalence_pairInclusion i hG hM) (isPointEquivalence_chainInclusion hχ hG)).1
      (isEmbeddedPart_toInducedLifts i hφ hH₁ hH₂ ho)

/-- **Induced chains with chosen images are an embedded part** of the chains for the second group
with chosen images and a reduction of a part, on the nose. -/
theorem isEmbeddedPart_inducedPairs :
    IsEmbeddedPart (pairLift
      (imagedMap (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
        (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
        (hlift' := exists_isHomLift_of_leftFibrations hG)
        (hfac' := existsUnique_factor_of_leftFibrations hG) (PairedChain.toSecond_comp _) _)
      (imagedAlong (ModuleOperation.toOperation.map o))
      (eqToHom (imagedAlong_imagedMap (PairedChain.toSecond_comp _) _ _).symm)) :=
  isEmbeddedPart_imagedMap (isEmbeddedPart_toPairLifts i hφ hH₁ hH₂ ho hG hM)

end MainEquivalence

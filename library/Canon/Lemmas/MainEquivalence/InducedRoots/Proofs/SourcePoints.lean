import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedChains
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ModulePairs

/-!
# Chains of the first group with chosen images

The chains for a group `M`, paired with the chains that they induce for a group `G`, are read with
chosen images.  Over operations with the module as output these are all chains for `M`, and so are
those with a part that is read.

## Main results

* `MainEquivalence.isPointEquivalence_sourceMap`: all chains for `M` are read.
* `MainEquivalence.isPointEquivalence_sourcePairs`: so are those with a part that is read.
* `MainEquivalence.exists_sourceChain`: their chains on the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (fiberProduct)

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

/-- **The chains for `M` of induced pairs** with chosen images are all chains on the curve. -/
theorem isPointEquivalence_sourceMap (ρ : ModuleOperation.{u + 1}) :
    IsPointEquivalence (imagedMap (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
      (hlift' := exists_isHomLift_of_leftFibrations hM)
      (hfac' := existsUnique_factor_of_leftFibrations hM)
      (rfl : PairedChain.toFirst _ ⋙ HeckeChain.toBase χ' hχ' = InducedPair.toBase i hχ hχ')
        (ModuleOperation.toOperation.obj ρ)) :=
  (isPointEquivalence_forgetImages _ _ _ _).of_comp_hom
    ((isPointEquivalence_forgetImages _ _ _ _).comp (.of_isEquivalence_fibre fun R =>
      PairedChain.isEquivalence_toFirst _ _ _ _ _ (toBase_right_ne rfl) R))
    (imagedMapForget _ _)

variable {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- Parts of these chains are read with chosen images. -/
theorem isPointEquivalence_sourcePairs :
    IsPointEquivalence (pairLift
      (imagedMap (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
        (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
        (hlift' := exists_isHomLift_of_leftFibrations hM)
        (hfac' := existsUnique_factor_of_leftFibrations hM)
        (rfl : PairedChain.toFirst _ ⋙ HeckeChain.toBase χ' hχ' = InducedPair.toBase i hχ hχ') _)
      (imagedAlong (ModuleOperation.toOperation.map o))
      (eqToHom (imagedAlong_imagedMap _ _ _).symm)) :=
  (IsPointEquivalence.fiberProductFst _ (isPointEquivalence_sourceMap i hG hM σ)).of_comp_hom
    (isPointEquivalence_sourceMap i hG hM ρ) (𝟙 _)

variable {i hG hM o} in
/-- **Chains for `M`** with and without chosen images. -/
theorem exists_sourceChain (x : (fiberProduct (imagedAlong (p := HeckeChain.toBase χ' hχ')
      (hlift := exists_isHomLift_of_leftFibrations hM)
      (hfac := existsUnique_factor_of_leftFibrations hM) (ModuleOperation.toOperation.map o))
        (imagedMap (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
          (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
          (rfl : PairedChain.toFirst _ ⋙ HeckeChain.toBase χ' hχ' = InducedPair.toBase i hχ hχ')
            _)).obj) :
    ∃ y, (imagedPrestack _ _ _ _).p.obj y = (fiberProduct _ _).p.obj x ∧
      Nonempty ((forgetImages _ _ _ _).obj x.fst ⟶
        (chainInclusion hM ρ).obj ((inducedChain i hG hM ρ).obj y)) ∧
      Nonempty (x ⟶ (pairLift (imagedMap rfl _) (imagedAlong _)
        (eqToHom (imagedAlong_imagedMap _ _ _).symm)).obj y) := by
  obtain ⟨y, φ, hφ⟩ := (isPointEquivalence_sourcePairs i hG hM o).2 x
  have hφ' := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ φ (R := (fiberProduct _ _).p.obj x)
  obtain ⟨α⟩ := nonempty_inducedChain_comp i hG hM ρ
  let β := CoarseFunctor.invTransformation α
  let F := fibreFunctor (PairedChain.toFirst _) (𝟭 _)
    (rfl : PairedChain.toFirst _ ⋙ HeckeChain.toBase χ' hχ' = InducedPair.toBase i hχ hχ')
    (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
    (exists_isHomLift_of_leftFibrations hM) (existsUnique_factor_of_leftFibrations hM)
    (ModuleOperation.toOperation.obj ρ)
  exact ⟨y, IsHomLift.domain_eq (fiberProduct _ _).p (𝟙 _) φ,
    ⟨(forgetImages _ _ _ _).map (inv φ).fst ≫ F.map (β.toNatTrans.app y)⟩, ⟨inv φ⟩⟩

end MainEquivalence

end

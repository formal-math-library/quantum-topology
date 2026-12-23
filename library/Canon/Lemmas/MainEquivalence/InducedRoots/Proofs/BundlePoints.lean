import Canon.Lemmas.MainEquivalence.Families.Proofs.GivenPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleEquivalences
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundlePairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedImages

/-!
# Bundles with all the points of the module

Bundles for one group with points of the curve are chains with chosen images over operations by
which no Hecke colour acts.  If the points are those of all labels of the module, these are all such
chains.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_pairsOfBundles`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement SSet
  SatakeTheory.ModuleFibre
open MainEquivalence (isPointEquivalence_pairInclusion)
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {E : Type (u + 1)} [Category.{0} E] {n : ℕ} {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}

/-- **Bundles with all the points of the module** are all chains with chosen images. -/
theorem isPointEquivalence_pairsOfBundles (hs : Function.Bijective (s.obj e₁).mark)
    {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
    (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s) :
    IsPointEquivalence t := by
  let ι := (ModuleSlots.position (Fin n)).along s
  let τ : KeptOperation ι := ⟨e₀, e₁, h₀.to e₁, (0 : Fin 1)⟩
  let Λ := (ModuleSlots.labels n).along (KeptOperation.along (ModuleSlots.position (Fin n)) s)
  have h : IsPointEquivalence (Λ.chainsAt L' τ) := Λ.isPointEquivalence_chainsAt hs
  have hτ : (RootTuple.underEnds ι h₀ h₁ fun _ _ =>
      ModuleOperation.positionsMap_modulePosition _).obj τ = Under.mk (𝟙 _) := by
    refine congrArg Under.mk (Operation.Hom.ext ?_ ?_)
    · exact (congrArg (s ⋙ ModuleSlots.forget (Fin n)).map (h₀.hom_ext _ _)).trans
        ((s ⋙ ModuleSlots.forget (Fin n)).map_id e₀)
    · exact (congrArg (s ⋙ ModuleSlots.forget (Fin n)).map (h₁.hom_ext _ _)).trans
        ((s ⋙ ModuleSlots.forget (Fin n)).map_id e₁)
  exact isPointEquivalence_of_images hτ ht (h.comp (isPointEquivalence_pairInclusion i hG hM _)) rfl

end SatakeTheory.MainEquivalence

end

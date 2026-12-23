import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedEquivalences
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedReadings

/-!
# Inverse images along maps of operations that keep the nodes

Chains on the curve correspond along a map of operations at the module that keeps the nodes.  So
inverse images along it are an equivalence for the readings at chains of two groups.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_pullImaged_of_isNodeBijective`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement SSet

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (Tori.bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

/-- **Inverse images along a map of operations at the module** that keeps the nodes are an
equivalence. -/
theorem isEquivalence_pullImaged_of_isNodeBijective {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)
    (ho : IsNodeBijective o) : (pullImaged
      (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
      (ModuleOperation.toOperation.map o)).IsEquivalence := by
  refine isEquivalence_pullImaged _ fun R _ =>
    isEquivalence_fiber_operationTransport_of_backLift _ _ _ R fun y hy _ => ?_
  obtain ⟨A, hA, rfl⟩ := exists_left_of_module χ' hχ' ((PairedChain.toFirst _).obj y) σ hy
  rcases y with A' | y
  · obtain rfl : A' = A := Collage.left.inj hA
    obtain ⟨x, m, hm⟩ := exists_isStronglyCartesian_left χ' hχ' A' ho
    obtain ⟨hm, hu⟩ := backLift_of_isStronglyCartesian hm
    rcases x with x | x
    · refine ⟨Collage.left x, m, hm, fun a g hg => ?_⟩
      rcases a with a | a
      · exact hu (Collage.left a) g hg
      · exact PEmpty.elim g
    · exact PEmpty.elim m
  · cases hA

end SatakeTheory.MainEquivalence

end

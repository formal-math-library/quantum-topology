import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialColourKernel
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitKernelSupport
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitPairs

/-!
# The unit kernel for several labels

A Satake functor takes the structure sheaf to a Hecke colour that acts trivially.  Its kernel
vanishes off the trivial modifications and is the structure sheaf there, for any number of labels.

See more: Section 5 of the paper of Mirković and Vilonen on the geometric Satake equivalence.

## Main results

* `MainEquivalence.IsActionKernelClass.unit_tuple`: the kernel.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass SheafClasses)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S)

include hL hH hS

/-- The unit kernel of a join is the structure sheaf on the chains all whose bundles are equal when
those of both colours are. -/
theorem IsActionKernelClass.pullbackClass_unchangedBundles_join {n r t s : ℕ}
    {q : Fin (n + r + 1 + 1) → Fin (t + 1)} (hq : Function.Surjective q) {e : Fin (t + 1) → Fin s}
    {f : SheafClasses (labelsActionFibre L e).deRham} (h : IsActionKernelClass S hG e 1 f)
    (h₁ : ∀ {g}, IsActionKernelClass S hG (e ∘ q ∘ leftLabel n r) 1 g →
      pullbackClass (deRhamMap (unchangedBundles (colourAction n _))) g = 1)
    (h₂ : ∀ {g}, IsActionKernelClass S hG (e ∘ q ∘ rightLabel n r) 1 g →
      pullbackClass (deRhamMap (unchangedBundles (colourAction r _))) g = 1) :
    pullbackClass (deRhamMap (unchangedBundles (colourAction t e))) f = 1 := by
  obtain ⟨f₁, hf₁⟩ := exists_isActionKernelClass hG (e ∘ q ∘ leftLabel n r) hS.1.choose 1
  obtain ⟨f₂, hf₂⟩ := exists_isActionKernelClass hG (e ∘ q ∘ rightLabel n r) hS.1.choose 1
  obtain ⟨ψ, hψ⟩ := exists_isJointDisc hG hL (pairJoin q hq) e
  have key := hf₁.pullbackClass_joinOfPair_unit hL hH hS hf₂ h hψ (unchangedPair L q hq e)
    fun a => hψ.unchangedPair_mem_agreeing a
  obtain ⟨α⟩ := nonempty_unchangedPair_joinOfPair L q hq e
  obtain ⟨β⟩ := nonempty_unchangedPair_firstOfPair L q hq e
  obtain ⟨γ⟩ := nonempty_unchangedPair_laterOfPair L q hq e
  rw [pullbackClass_eq_of_natTrans α, pullbackClass_eq_of_natTrans β,
    pullbackClass_eq_of_natTrans γ, h₁ hf₁, h₂ hf₂, mul_one] at key
  exact key

/-- **The unit kernel is the structure sheaf** on the chains all whose bundles are equal. -/
theorem IsActionKernelClass.pullbackClass_unchangedBundles {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {f : SheafClasses (labelsActionFibre L e).deRham} (h : IsActionKernelClass S hG e 1 f) :
    pullbackClass (deRhamMap (unchangedBundles (colourAction n e))) f = 1 := by
  have h₀ {s : ℕ} {e : Fin (0 + 1) → Fin s} {f : SheafClasses (labelsActionFibre L e).deRham}
      (h : IsActionKernelClass S hG e 1 f) :
      pullbackClass (deRhamMap (unchangedBundles (colourAction 0 e))) f = 1 := by
    obtain ⟨K, rfl⟩ := Prestack.exists_sheafClass_eq f
    exact (pullbackClass_colouredSection_eq_one_iff 0 e).1 (h.unit hL hH hS).1
  induction n with
  | zero => exact h₀ h
  | succ n ih =>
    exact h.pullbackClass_unchangedBundles_join hL hH hS (n := n) (r := 0) (q := id)
      Function.surjective_id ih h₀

/-- **The unit kernel** vanishes off the trivial modifications and is the structure sheaf there. -/
theorem IsActionKernelClass.unit_tuple {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {K : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsActionKernelClass S hG e 1 (sheafClass K)) :
    pullbackClass (deRhamMap (colouredSection L n e)) (sheafClass K) = 1 ∧
      OneLabel.ZeroOver {c | (heckeInclusion χ hχ hG n e).obj c ∈
        Kashiwara.avoiding _ (trivialLocus χ hχ n hG)} (hoObj ((Prestack.underlyingPullback
          (deRhamMap (rootedCurveTransport L (toColourAction n e)))).app _ K)) :=
  ⟨(pullbackClass_colouredSection_eq_one_iff n e).2 (h.pullbackClass_unchangedBundles hL hH hS),
    h.zeroOver_unit hL hH hS⟩

end MainEquivalence

end

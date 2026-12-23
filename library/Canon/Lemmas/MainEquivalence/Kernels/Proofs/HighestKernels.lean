import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JoinedKernels

/-!
# Kernels of exterior products of irreducible representations

The kernel of an exterior product of irreducible representations is the homology of the product of
those of its first and of its later factors, along the chains of two steps with given ends.

## Main definitions and results

* `MainEquivalence.IsHighestKernel`: the class of the kernel.
* `MainEquivalence.IsHighestKernel.exists_isPushedClass`: the first and the later factors.
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsStatement.HeckeActionOperad SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre AlgebraicGeometry SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)

noncomputable section

namespace MainEquivalence

section Kernels

variable {k H A Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [CommRing A]
  [HopfAlgebra k A] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k A Λ)
  {BG : Prestack k} (η : classifyingPoints k A ⟶ BG.obj)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} (e : Fin (n + 1) → Fin s)

/-- **The class of the kernel of an exterior product** of irreducible representations with the
highest weights `μ`. -/
def IsHighestKernel (μ : Fin (n + 1) → Λ) (f : SheafClasses (labelsActionFibre L e).deRham) :
    Prop :=
  ∃ b : Fin (n + 1) → SheafClasses BG,
    (∀ j, ∃ V : FDComod.{u, u} k A, Simple V ∧ T.IsHighestWeight V (μ j) ∧
      IsRepresentationClass η (degreeZero V) (b j)) ∧
    IsActionKernelClass S hG e (∏ j, pullbackClass (Tori.entryValue X BG ⟨j⟩) (b j)) f

end Kernels

variable {k H A Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing A]
  [HopfAlgebra k A] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k A Λ}
  {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : IsReductive k H) (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) {n r s : ℕ} {e : Fin (n + r + 1 + 1) → Fin s}
  {μ : Fin (n + r + 1 + 1) → Λ} {f : SheafClasses (labelsActionFibre L e).deRham}

include hH hS in
/-- **The kernel of an exterior product** comes from those of its first and of its later factors. -/
theorem IsHighestKernel.exists_isPushedClass (h : IsHighestKernel T η S hG e μ f) :
    ∃ f₁ f₂, IsHighestKernel T η S hG (e ∘ leftLabel n r) (μ ∘ leftLabel n r) f₁ ∧
      IsHighestKernel T η S hG (e ∘ rightLabel n r) (μ ∘ rightLabel n r) f₂ ∧
      IsPushedClass (deRhamMap (joinOfPair L id Function.surjective_id e))
        (pullbackClass (deRhamMap (firstOfPair L id Function.surjective_id e)) f₁ *
          pullbackClass (deRhamMap (laterOfPair L id Function.surjective_id e)) f₂) f := by
  obtain ⟨b, hb, hf⟩ := h
  obtain ⟨f₁, hf₁⟩ := exists_isActionKernelClass hG (e ∘ leftLabel n r) hS.choose
    (∏ j, pullbackClass (Tori.entryValue X BG ⟨j⟩) (b (leftLabel n r j)))
  obtain ⟨f₂, hf₂⟩ := exists_isActionKernelClass hG (e ∘ rightLabel n r) hS.choose
    (∏ j, pullbackClass (Tori.entryValue X BG ⟨j⟩) (b (rightLabel n r j)))
  exact ⟨f₁, f₂, ⟨_, fun _ => hb _, hf₁⟩, ⟨_, fun _ => hb _, hf₂⟩,
    hf₁.isPushedClass_prod hH hS hf₂ hf⟩

end MainEquivalence

end

import Canon.Lemmas.MainEquivalence.NilpotentCone.Proofs.ZeroSection
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.EigenvalueCondition

/-!
# Endomorphisms of coherent sheaves with nilpotent singular support

On the stack of local systems for a connected reductive group every endomorphism of positive degree
of a coherent sheaf with nilpotent singular support is nilpotent: otherwise a part of the global
nilpotent cone would not meet the zero section.

## Main results

* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero_of_nilpotentSupport`
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands
  ClassicalLanglands.BunG

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}

/-- **Endomorphisms of positive degree of coherent sheaves with nilpotent singular support are
nilpotent.** -/
theorem exists_shiftedPow_eq_zero_of_nilpotentSupport (hG : HopfAlgebra.IsReductive k H)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : M.as.as ∈
      (supportedCoherent (localSystems X BG) (nilpotentSupport X H η)).obj (op ⦋0⦌)) {m : ℤ}
    (hm : 0 < m) (φ : ShiftedHom M M m) : ∃ n, shiftedPow φ n = 0 := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ :=
    exists_bundleChart_of_closedSubgroup X (BialgHom.id k H) Function.surjective_id hμ
  have hZ := (localSystems_presentation_of_bundleChart P hη hP hfields).1
  exact exists_shiftedPow_eq_zero_of_zeroSection hZ
    (isConicalSupportCondition_nilpotentSupport X (isEquivalence_toAnimated k) hZ.isQuasiSmoothStack
      (fun H' _ _ π Z η' hπ hη' => isQuasiSmoothStack_localSystems_parabolic X hG H' π Z η' hπ hη')
      (isClosed_nilpotentSupport X hG hη)) (fun Z hcl hsub y₀ hne =>
        exists_nonempty_inter_zeroSection hG hη hcl hsub hne) hM hm φ

end SatakeTheory.MainEquivalence

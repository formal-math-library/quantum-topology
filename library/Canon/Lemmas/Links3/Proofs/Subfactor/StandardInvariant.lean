import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.SharedLemmasB.Proofs.StandardLattice
import Canon.Subfactor.StandardInvariant.Realisations

/-!
# Standard invariants read in a Jones tower

The official standard invariant of an inclusion `N ⊆ M` of factors of type II₁ is the set of the
λ-lattices that are copies of the higher relative commutants of a Jones tower, with their
conditional expectations. Some proofs take a Jones tower of a subfactor `P` of a factor without a
Hilbert space and compare algebras, Jones projections and traces only. When `P` is a copy of
`N ⊆ M`, the two notions agree for standard λ-lattices with a trace.
-/

namespace Published3.Links

open Subfactor SharedLemmasB.StandardLattice
open Canon.FiniteVonNeumannAlgebra (tr)

universe u

/-- **Standard invariants.** Let `P` be a copy of the inclusion `N ⊆ M` of factors of type II₁,
traces included, and let `S` be a Jones tower of `P`. A standard λ-lattice with a trace is the
standard invariant read in `S` exactly when the same lattice, with its conditional expectations,
realises the official standard invariant of `N ⊆ M`. -/
theorem isStandardInvariant_iff_mem_standardInvariant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    {M' : Type u} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra} {P : Canon.Subfactor M'} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (S : P.JonesTower)
    (L : Canon.Subfactor.StandardLambdaLattice) :
    S.IsStandardInvariant L ↔ (ofOther L).toLambdaLattice.toCommutingSquareLattice ∈
      standardInvariant N M L.Alg := by
  have hfin := (SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex hN hM hNM hτ hθ hP).2
    S.hasFiniteIndex
  obtain ⟨U, d, hU, hd, hJ⟩ := exists_isJonesTower_union hN hM hNM hτ hfin θ hθ P hP S
  have hL := (ofOther L).isStandard
  exact (Iff.of_eq (congrArg S.IsStandardInvariant (toOther_ofOther L).symm)).trans
    ⟨SharedLemmasB.SubfactorModels.isStandardInvariant_of_tower _ S hU hd hJ hL,
      fun h => isStandardInvariant_other_of_isJonesTower S U d hU hd hJ _ h hL⟩

end Published3.Links

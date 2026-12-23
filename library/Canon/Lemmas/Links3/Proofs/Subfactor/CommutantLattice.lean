import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.SharedLemmasB.Proofs.StandardLattice
import Canon.Lemmas.Links3.Proofs.Subfactor.LeftMultiplications
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Other.Proofs.Lemmas.Subfactor.CommutantLattice
import Canon.Subfactor.StandardInvariant.Realisations

/-!
# The lattice of higher relative commutants

From a Jones tower of an extremal subfactor `P ⊆ M` a proof makes a standard λ-lattice of the
higher relative commutants, `Canon.Subfactor.JonesTower.lattice`. On `L²(M)` the subfactor is an
official inclusion of factors of type II₁, and this lattice is its official standard invariant.

## Main results

* `Published3.Links.lattice_mem_standardInvariant`: the lattice realises the standard invariant.
* `Published3.Links.isomorphic_lattice_of_mem_standardInvariant`: it is the only one, up to
  isomorphism.
-/

universe u v

namespace Published3.Links

open Canon Canon.FiniteVonNeumannAlgebra SharedLemmasB.StandardLattice LeftMultiplications

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {P : Canon.Subfactor M} (hP : P.IsExtremal) (T : P.JonesTower)

include hP

/-- **The standard invariant.** Let `P ⊆ M` be an extremal subfactor of finite index, read as an
inclusion of von Neumann algebras on `L²(M)`. The λ-lattice that the proof makes of the higher
relative commutants of a Jones tower, with its conditional expectations, realises the official
standard invariant of the inclusion. -/
theorem lattice_mem_standardInvariant :
    (ofOther (T.lattice hP)).toLambdaLattice.toCommutingSquareLattice ∈
      _root_.Subfactor.standardInvariant (onL2 P) (onL2 (Canon.Subfactor.self M))
        (T.lattice hP).Alg := by
  have hle := onL2_le_onL2_iff.2 fun x (_ : x ∈ P) => Canon.Subfactor.mem_self x
  have hτ := isTrace_vectorTrace (Canon.Subfactor.self M)
  have hθ : ∀ x : M, tr x = vectorTrace M (leftEquiv M x) := fun x => (vectorTrace_leftMul x).symm
  have hfin := (SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex (isIIOneFactor_onL2 P)
    (isIIOneFactor_onL2 _) hle hτ hθ fun _ => leftMul_mem_onL2_iff).2 T.hasFiniteIndex
  refine (SharedLemmasB.SubfactorModels.isStandardInvariant_iff _ (isIIOneFactor_onL2 P)
    (isIIOneFactor_onL2 _) hle hτ hfin (leftEquiv M) hθ (fun _ => leftMul_mem_onL2_iff)
    (ofOther (T.lattice hP)).isStandard).1 ?_
  rw [toOther_ofOther]
  exact ⟨T, T.isStandardInvariant_lattice hP⟩

/-- Every λ-lattice that realises the official standard invariant of an extremal subfactor is
isomorphic to the one of the proof. -/
theorem isomorphic_lattice_of_mem_standardInvariant {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : G ∈ _root_.Subfactor.standardInvariant (onL2 P) (onL2 (Canon.Subfactor.self M)) 𝔄) :
    G.Isomorphic (ofOther (T.lattice hP)).toLambdaLattice.toCommutingSquareLattice :=
  SmallIndexSubfactors.standardInvariant_isomorphic hG (lattice_mem_standardInvariant hP T)

end Published3.Links

import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.Links3.Proofs.Subfactor.LeftMultiplications
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame
import Canon.Subfactor.PimsnerPopa
import Canon.Subfactor.RelativeCommutant

/-!
# Relative commutants and finite bases in a sequence of subfactors

The proof of Popa's classification of subfactors works in a decreasing sequence `S 0 ⊇ S 1 ⊇ ⋯` of
subfactors of a II₁ factor `M`. Its relative commutants are the official ones, and its finite
expansions of `S i` over `S n` are the official Pimsner–Popa bases.

## Main results

* `Published3.Links.relComm_eq`
* `Published3.Links.isExpansion_iff_isPimsnerPopaBasis`
-/

universe u

namespace Published3.Links

open Canon Canon.FiniteVonNeumannAlgebra Canon.Subfactor.PopaClassification LeftMultiplications

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- **Relative commutants.** In every sequence of subfactors the algebra `S j′ ∩ S i` of the proof
is the official relative commutant of `S j` in `S i`. -/
theorem relComm_eq (S : ℕ → Canon.Subfactor M) (i j : ℕ) :
    relComm S i j =
      _root_.Subfactor.relativeCommutant (S j).toStarSubalgebra (S i).toStarSubalgebra :=
  inf_comm _ _

/-- On `L²(M)` the conditional expectation of the proof is the official trace-preserving one. -/
theorem leftMul_condExp (P : Canon.Subfactor M) (x : M) :
    leftMul (P.condExp x : M) =
      VonNeumannAlgebra.traceExpectation (onL2 P) (vectorTrace M) (leftMul x) :=
  SharedLemmasB.SubfactorModels.coe_condExp
    (onL2_le_onL2_iff.2 fun x _ => Canon.Subfactor.mem_self x)
    (isTrace_vectorTrace (Canon.Subfactor.self M)) (leftEquiv M)
    (fun x => (vectorTrace_leftMul x).symm) (fun _ => leftMul_mem_onL2_iff) x

/-- **Pimsner–Popa bases.** Let `S n ⊆ S i` be subfactors of a II₁ factor `M`, and read them as von
Neumann algebras on `L²(M)`. A finite family in `M` expands every element of `S i` over `S n`, in
the sense of the proof, exactly when it is an official Pimsner–Popa basis of `S i` over `S n`. -/
theorem isExpansion_iff_isPimsnerPopaBasis (S : ℕ → Canon.Subfactor M) {i n : ℕ}
    (h : ∀ x ∈ S n, x ∈ S i) {ι : Type*} [Fintype ι] (b : ι → M) :
    IsExpansion S i n b ↔ _root_.Subfactor.IsPimsnerPopaBasis (onL2 (S n)) (onL2 (S i))
      (vectorTrace M) (VonNeumannAlgebra.traceExpectation (onL2 (S n)) (vectorTrace M))
      fun k => leftMul (b k) := by
  have key (y : M) : leftMul (∑ k, b k * ((S n).condExp (star (b k) * y) : M)) =
      ∑ k, leftMul (b k) * VonNeumannAlgebra.traceExpectation (onL2 (S n)) (vectorTrace M)
        (star (leftMul (b k)) * leftMul y) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, leftMul_condExp, map_mul, map_star]
  have hle := onL2_le_onL2_iff.2 h
  have hτ := isTrace_vectorTrace (S i)
  constructor
  · rintro ⟨hb, hy⟩
    refine _root_.Subfactor.IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor
      ⟨fun k => leftMul_mem_onL2_iff.2 (hb k), ?_⟩ (isIIOneFactor_onL2 _) (isIIOneFactor_onL2 _)
      ⟨hτ.isFaithfulTracialState, hτ.isExpectation_traceExpectation hle,
        fun _ hx => hτ.traceExpectation_trace hle hx⟩
    rintro _ ⟨y, hyi, rfl⟩
    exact (key y).symm.trans (congrArg leftMul (hy y hyi).symm)
  · rintro ⟨-, -, -, -, -, hb, hx⟩
    exact ⟨fun k => leftMul_mem_onL2_iff.1 (hb k), fun y hy => leftMul_injective
      ((hx _ (leftMul_mem_onL2_iff.2 hy)).symm.trans (key y).symm)⟩

end Published3.Links

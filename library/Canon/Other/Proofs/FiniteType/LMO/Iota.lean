import Canon.Other.Proofs.FiniteType.Jacobi.ChordInclusion
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRelations

/-!
# The maps `ι_n` of Le, Murakami and Ohtsuki

Every solid circle with `m` univalent vertices is replaced by the forest `T^n_m`, a circle
without vertices being worth `-2n`. On series of chord diagrams this gives an element of the
algebra of trivalent graphs truncated above degree `n`.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open JacobiDiagram

variable (R : Type) [CommRing R] [Algebra ℚ R] (n k : ℕ)

/-- The map `ι_n` from diagrams on `k` solid circles to trivalent graphs: each solid circle with
`m` univalent vertices is replaced by `T^n_m`, and a circle without vertices so formed counts as
`-2n`.


-/
def iota : JacobiModule R (fun _ : JacobiDiagram (Skeleton.circles k) Empty => True) →ₗ[R]
    TrivalentSpace R :=
  JacobiModule.lift (fun D => iotaDiagram R n D.1) iotaDiagram_relations

/-- The closed diagrams on `k` circles among all diagrams on them. -/
def allDiagrams : ClosedJacobiSpace R (Skeleton.circles k) →ₗ[R]
    JacobiModule R (fun _ : JacobiDiagram (Skeleton.circles k) Empty => True) :=
  JacobiModule.lift (fun D => JacobiModule.mk D.1 trivial) fun r hr => by
    have h := JacobiModule.ofCombination_eq_zero (R := R)
      (P := fun _ : JacobiDiagram (Skeleton.circles k) Empty => True)
      (r := r.mapDomain fun D => ⟨D.1, trivial⟩) (by rwa [← Finsupp.mapDomain_comp])
    rw [← h]
    clear h hr
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [Finsupp.mapDomain_add, map_add, *]
    | single D r =>
      rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single, JacobiModule.mk,
        ← map_smul, Finsupp.smul_single', mul_one]

/-- The map `ι_n` on chord diagrams with `d` chords on `k` circles, read as Jacobi diagrams. -/
def iotaChord (d : ℕ) : FramedChordSpace R (Skeleton.circles k) d →ₗ[R] TrivalentSpace R :=
  iota R n k ∘ₗ allDiagrams R k ∘ₗ FramedChordSpace.toClosedJacobiSpace R

variable {R k}

/-- The class `[ι_n J]` in `A(∅)/D_{>n}` of a series `J` of chord diagrams on `k` circles.


-/
def iotaSeries (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d) :
    TruncatedTrivalentAlgebra R n :=
  Ideal.Quotient.mk (degreeGTIdeal R n)
    (∑ d ∈ Finset.range (n + n * k + 1), iotaChord R n k d (J d))

end Canon.FiniteType.LMO

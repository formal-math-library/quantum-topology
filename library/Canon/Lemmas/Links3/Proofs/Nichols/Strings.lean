import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Reflect
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Relations.StringComul
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.StringKernel
import Canon.Lemmas.Links3.Proofs.Hopf.DiagonalBraiding
import Canon.Lemmas.Links3.Proofs.Nichols.Operators
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# Strings of a diagonal braiding

The proofs on pointed Hopf algebras study the strings of skew primitive elements.  In a bialgebra
these are the official iterated commutators.  In the Nichols algebra they lie in the kernel of a
derivation, which is the official right skew derivation, and their lengths define a change of
coordinates on the degrees, which is the official simple reflection.

## Main results

* `Published3.Links.PointedStrings.string_eq`: the strings.
* `Published3.Links.PointedStrings.nicholsEquiv_mem_derivKer_iff`: the kernel of the derivation.
* `Published3.Links.PointedStrings.reflectDegree_eq`: the change of coordinates.
-/

namespace Published3.Links.PointedStrings

open GarsideBaxter.FiniteGeneration

/-- **The strings** of a family of skew primitive elements are their iterated commutators, for the
braiding of the family. -/
theorem string_eq {k A Γ I : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
    (F : Pointed.SkewFamily k A Γ I) (i j : I) (n : ℕ) :
    F.string i j n = Published3.QuantumGroup.iteratedQCommutator (F.braiding i i) (F.braiding i j)
      (F.x i) (F.x j) n := by
  induction n with
  | zero => exact F.string_zero i j
  | succ n ih =>
    rw [F.string_succ, ih, mul_comm (F.braiding i i ^ n)]
    rfl

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ) (i : I)

/-- **The kernel** of the derivation at `i` is that of the official right skew derivation. -/
theorem nicholsEquiv_mem_derivKer_iff (x : NicholsAlgebra q) :
    NullQuotient.nicholsEquiv q x ∈ Pointed.derivKer (fun i j => (q i j : k)) i ↔
      NicholsAlgebra.rightDerivation q i x = 0 := by
  rw [Pointed.mem_derivKer, ← NicholsOperators.nicholsEquiv_rightDerivation,
    EmbeddingLike.map_eq_zero_iff]

/-- **The change of coordinates** on the degrees is the official simple reflection. -/
theorem reflectDegree_eq [Fintype I] (v : I → ℤ) :
    Pointed.reflectDegree (fun i j => (q i j : k)) i v = DiagonalBraiding.reflection q i v := by
  conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, DiagonalBraiding.reflectBasis_eq]

end Published3.Links.PointedStrings

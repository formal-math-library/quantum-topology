import Canon.Other.Proofs.FiniteType.LieWeightSystem.Superalgebra
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Super contractions along a chord word

A word in which every letter occurs twice pairs the tensor factors of a multilinear form. On a Lie
superalgebra with a metric, `contract` inserts the quadratic Casimir tensor at each pair, with the
Koszul signs of the crossings. It is the step of the Lie weight system construction that does not
see the representation.
-/

namespace Canon.FiniteType

open Module

variable {α : Type*} [DecidableEq α]

variable {m : ℕ}

/-- The chords of a word: the pairs of positions, in increasing order, carrying the same letter. -/
def chordEnds (w : Fin m → α) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ w q.1 = w q.2

/-- The crossings of a word: the pairs of chords whose ends alternate, the chord starting first
being written first. -/
def chordCrossings (w : Fin m → α) :
    Finset ((Fin m × Fin m) × (Fin m × Fin m)) :=
  (chordEnds w ×ˢ chordEnds w).filter fun r =>
    r.1.1 < r.2.1 ∧ r.2.1 < r.1.2 ∧ r.1.2 < r.2.2

/-- The sign by which a product of homogeneous elements, placed at the positions of a word with
parities `s`, changes when each chord's two elements are brought next to each other: one Koszul sign
for each crossing of two chords. -/
def crossingSign (R : Type*) [CommRing R] (w : Fin m → α) (s : Fin m → ZMod 2) : R :=
  ∏ r ∈ chordCrossings w, koszulSign R (s r.1.1) (s r.2.1)

namespace SuperGrading

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A basis made of a basis of the even part followed by one of the odd part. -/
noncomputable def homogeneousBasis (G : SuperGrading K V) :
    Basis (Fin (finrank K (G.part 0)) ⊕ Fin (finrank K (G.part 1))) K V :=
  ((finBasis K (G.part 0)).prod (finBasis K (G.part 1))).map
    (Submodule.prodEquivOfIsCompl (G.part 0) (G.part 1) G.isCompl)

/-- The parities of the vectors of `homogeneousBasis`. -/
noncomputable def homogeneousParity (G : SuperGrading K V) :
    Fin (finrank K (G.part 0)) ⊕ Fin (finrank K (G.part 1)) → ZMod 2 :=
  Sum.elim 0 1

end SuperGrading

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The contraction of a multilinear form along a word, computed in a homogeneous basis `b` of
parities `p`: the sum over basis vectors at all positions of the crossing sign, the entries of the
inverse Gram matrix of `B` at the chords, and the value of the form. -/
noncomputable def contractInBasis {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I K L)
    (p : I → ZMod 2) (B : LinearMap.BilinForm K L) (w : Fin m → α)
    (F : MultilinearMap K (fun _ : Fin m => L) K) : K :=
  ∑ i : Fin m → I,
    crossingSign K w (p ∘ i) *
      (∏ q ∈ chordEnds w, (LinearMap.BilinForm.toMatrix b B)⁻¹ (i q.1) (i q.2)) * F (b ∘ i)

/-- The tensor `T_g` in `L^⊗m` of a chord diagram whose `m` points on the loop, read from a base
point, carry the letters of `w`, each letter occurring twice: the tensor of the form `B` of a
metrised super vector space is placed at the two ends of each chord, and the factors are put in loop
order by the signed action of permutations. The tensor is given by its pairings with the multilinear
forms `F` on `L^m`, in a homogeneous basis; for an even non-degenerate form every homogeneous basis
gives the same value, see `Canon.FiniteType.contractInBasis_eq_contract`. The signs follow the rule
`S` of p. 199 alone; read literally, the example printed there uses an orthonormal odd basis, which no
supersymmetric form has in characteristic other than `2`, and its signs are not followed.


-/
noncomputable def contract [FiniteDimensional K L] (G : SuperGrading K L)
    (B : LinearMap.BilinForm K L) (w : Fin m → α)
    (F : MultilinearMap K (fun _ : Fin m => L) K) : K :=
  contractInBasis G.homogeneousBasis G.homogeneousParity B w F

end Canon.FiniteType

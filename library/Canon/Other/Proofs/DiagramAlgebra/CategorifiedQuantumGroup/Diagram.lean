import Canon.Other.Proofs.QuantumGroup.SignedSequence
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory

/-!
# String diagrams of the categorified quantum group

The generators of string diagrams with oriented, labelled strands (dots, crossings, cups and caps)
form a 2-quiver on the weight lattice, whose arrows are the signed simple roots. Diagrams, their
degrees and their combinations are those of this 2-quiver.
-/

noncomputable section

namespace Canon

variable {I : Type*}

namespace SignedIndex

/-- The signed index with the same label and the other sign. -/
def swap : SignedIndex I → SignedIndex I
  | .pos i => .neg i
  | .neg i => .pos i

@[simp] lemma swap_pos (i : I) : (SignedIndex.pos i).swap = .neg i := rfl

@[simp] lemma swap_neg (i : I) : (SignedIndex.neg i).swap = .pos i := rfl

@[simp] lemma swap_swap (s : SignedIndex I) : s.swap.swap = s := by cases s <;> rfl

/-- The sign of a signed index as an integer. -/
def sign : SignedIndex I → ℤ
  | .pos _ => 1
  | .neg _ => -1

end SignedIndex

namespace RootDatum

variable {X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

@[simp] lemma signedRoot_swap (s : SignedIndex I) : R.signedRoot s.swap = -R.signedRoot s := by
  cases s <;> simp

end RootDatum

namespace CategorifiedQuantumGroup

/-- The elementary pieces of a string diagram: a dot on a strand of either orientation, a crossing
of two upward or of two downward strands, and the cup and cap attached to a signed index `s`.



-/
inductive Generator (I : Type*) where
  /-- A dot on a strand. -/
  | dot (s : SignedIndex I)
  /-- The crossing of two upward strands, from `E_i E_j` to `E_j E_i`. -/
  | crossUp (i j : I)
  /-- The crossing of two downward strands, from `F_i F_j` to `F_j F_i`. -/
  | crossDown (i j : I)
  /-- The cup creating the pair `(s, -s)`. -/
  | cup (s : SignedIndex I)
  /-- The cap closing the pair `(s, -s)`. -/
  | cap (s : SignedIndex I)

namespace Generator

/-- The bottom boundary of a generator. -/
def source : Generator I → SignedSequence I
  | dot s => [s]
  | crossUp i j => [.pos i, .pos j]
  | crossDown i j => [.neg i, .neg j]
  | cup _ => []
  | cap s => [s, s.swap]

/-- The top boundary of a generator. -/
def target : Generator I → SignedSequence I
  | dot s => [s]
  | crossUp i j => [.pos j, .pos i]
  | crossDown i j => [.neg j, .neg i]
  | cup s => [s, s.swap]
  | cap _ => []

variable {X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

/-- The degree of a generator whose rightmost region carries the weight `μ`: a dot has degree
`i · i`, a crossing `-(i · j)`, and the cup and the cap of a signed index `± i` have degree
`d_i (1 ∓ ⟨h_i, μ⟩)`.


-/
def degree (μ : X) : Generator I → ℤ
  | dot s => D.dot s.index s.index
  | crossUp i j => -D.dot i j
  | crossDown i j => -D.dot i j
  | cup s => D.d s.index * (1 - s.sign * R.coroot s.index μ)
  | cap s => D.d s.index * (1 - s.sign * R.coroot s.index μ)

lemma seqWeight_target (g : Generator I) : R.seqWeight g.target = R.seqWeight g.source := by
  cases g <;> simp [source, target, add_comm]

end Generator

variable {X : Type*} [AddCommGroup X] {D : CartanDatum I}

/-- The 2-quiver of string diagrams of a root datum: the weights are the objects, a signed index
translates by its signed simple root, and the generators are dots, crossings, cups and caps with
their degrees.


-/
abbrev quiver (R : RootDatum D X) : GradedTwoQuiver (SignedIndex I) X ℤ where
  weight := R.signedRoot
  Gen := Generator I
  source := Generator.source
  target := Generator.target
  weight_target := Generator.seqWeight_target R
  degree := Generator.degree R

variable (R : RootDatum D X)

@[simp] lemma quiver_pathWeight (x : SignedSequence I) :
    (quiver R).pathWeight x = R.seqWeight x :=
  rfl

end CategorifiedQuantumGroup

end Canon

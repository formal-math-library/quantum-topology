import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory
import Canon.Other.Proofs.QuantumGroup.GeneralizedCartanMatrix

/-!
# Generators of 2-Kac–Moody algebras

The generating 2-arrows of Rouquier's 2-category of a Cartan matrix, their boundaries and degrees,
and the comparison 2-arrow from `E i F j` to `F j E i`.
-/

noncomputable section

namespace Canon

universe u

variable {I : Type u}

namespace TwoKacMoody

/-- The generating 2-arrows of a 2-Kac–Moody algebra: the dot and the crossing of upward strands,
the unit and counit of the adjunction between `E i` and `F i`, and the entries of the inverses of
the standard comparison 2-arrows.


-/
inductive Generator (I : Type u) : Type u where
  /-- The dot, an endomorphism of `E i`. -/
  | dot (i : I)
  /-- The crossing from `E i E j` to `E j E i`. -/
  | cross (i j : I)
  /-- The unit, from `1` to `F i E i`. -/
  | unit (i : I)
  /-- The counit, from `E i F i` to `1`. -/
  | counit (i : I)
  /-- The entry from `F j E i` to `E i F j` of the inverse comparison. -/
  | crossInv (i j : I)
  /-- An entry from `1` to `E i F i` of the inverse comparison. -/
  | cupInv (i : I) (m : ℕ)
  /-- An entry from `F i E i` to `1` of the inverse comparison. -/
  | capInv (i : I) (m : ℕ)

namespace Generator

open SignedIndex

/-- The bottom boundary of a generator. -/
def source : Generator I → SignedSequence I
  | dot i => [pos i]
  | cross i j => [pos i, pos j]
  | unit _ => []
  | counit i => [pos i, neg i]
  | crossInv i j => [neg j, pos i]
  | cupInv _ _ => []
  | capInv i _ => [neg i, pos i]

/-- The top boundary of a generator. -/
def target : Generator I → SignedSequence I
  | dot i => [pos i]
  | cross i j => [pos j, pos i]
  | unit i => [neg i, pos i]
  | counit _ => []
  | crossInv i j => [pos i, neg j]
  | cupInv i _ => [pos i, neg i]
  | capInv _ _ => []

/-- The degree of a generator with the weight `μ` to its right, for a symmetrised Cartan matrix: a
dot has degree `i · i`, a crossing `-(i · j)`, the unit and the counit `d_i (1 ± ⟨h_i, μ⟩)`, and
an entry of an inverse is homogeneous of the degree opposite to that of the 2-arrow it inverts:
`σ_{ij}` has degree `0` and the entries of the comparison at `i = j` have the shifts of its
summands.



-/
def degree {X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X) (μ : X) :
    Generator I → ℤ
  | dot i => D.dot i i
  | cross i j => -D.dot i j
  | unit i => D.d i * (1 + R.coroot i μ)
  | counit i => D.d i * (1 - R.coroot i μ)
  | crossInv _ _ => 0
  | cupInv i m => D.d i * (R.coroot i μ - 1 - 2 * m)
  | capInv i m => D.d i * (-R.coroot i μ - 1 - 2 * m)

lemma map_signedRoot_target {X : Type*} [AddCommGroup X] {C : GeneralizedCartanMatrix I}
    (R : GeneralizedRootDatum C X) (g : Generator I) :
    (g.target.map R.signedRoot).sum = (g.source.map R.signedRoot).sum := by
  cases g <;> simp [source, target, add_comm]

end Generator

variable {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} (R : GeneralizedRootDatum C X)

/-- The 2-quiver of a 2-Kac–Moody algebra with a given degree function. -/
abbrev quiver (deg : X → Generator I → Γ) : GradedTwoQuiver.{u} (SignedIndex I) X Γ where
  weight := R.signedRoot
  Gen := Generator I
  source := Generator.source
  target := Generator.target
  weight_target := Generator.map_signedRoot_target R
  degree := deg

variable (deg : X → Generator I → Γ)

open Generator SignedIndex

variable (k) in
/-- A dot on an upward strand with the strands `l` to its left and `r` to its right. -/
def dotAt (l : SignedSequence I) (i : I) (r : SignedSequence I) :
    (quiver R deg).DiagramAlgebra k :=
  (quiver R deg).slice k l (dot i) r

variable (k) in
/-- The comparison 2-arrow `σ` from `E i F j` to `F j E i`: the crossing from `E j E i` to
`E i E j` turned by the unit and the counit of colour `j`.

-/
def sigma (i j : I) : (quiver R deg).DiagramAlgebra k :=
  (quiver R deg).slice k [] (unit j) [pos i, neg j] *
    (quiver R deg).slice k [neg j] (cross j i) [neg j] *
      (quiver R deg).slice k [neg j, pos i] (counit j) []

variable (k) in
/-- The counit preceded by `m` dots on its upward strand. -/
def dottedCounit (i : I) (m : ℕ) : (quiver R deg).DiagramAlgebra k :=
  dotAt k R deg [] i [neg i] ^ m * (quiver R deg).slice k [] (counit i) []

variable (k) in
/-- The unit followed by `m` dots on its upward strand. -/
def dottedUnit (i : I) (m : ℕ) : (quiver R deg).DiagramAlgebra k :=
  (quiver R deg).slice k [] (unit i) [] * dotAt k R deg [neg i] i [] ^ m

end TwoKacMoody

end Canon

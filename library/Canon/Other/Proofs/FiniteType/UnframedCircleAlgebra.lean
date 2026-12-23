import Canon.Other.Proofs.FiniteType.CircleChordAlgebra

/-!
# The algebra of unframed chord diagrams on the circle

Chord diagrams modulo 4T and 1T form a commutative graded algebra under connected sum, the
quotient of the framed one, with its degree completion.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R)

/-- The space `A_n` of unframed chord diagrams of order `n` on the circle, the homogeneous part of
order `n` of their algebra: diagrams modulo the four-term and one-term relations.

-/
abbrev UnframedCircleSpace (n : ℕ) : Type _ := ChordSpace R Skeleton.circle n

/-- The algebra of unframed chord diagrams on the circle: the finite sums of classes of diagrams
of any orders modulo the four-term and one-term relations, multiplied by connected sum. -/
abbrev UnframedCircleSum : Type _ := ⨁ n, UnframedCircleSpace R n

instance : CommRing (UnframedCircleSum R) :=
  DirectSum.commRing _

/-- The part of order `n` of the algebra of unframed chord diagrams on the circle. -/
def unframedCircleGrading (n : ℕ) : Submodule R (UnframedCircleSum R) :=
  LinearMap.range (DirectSum.lof R ℕ (UnframedCircleSpace R) n)

instance : SetLike.GradedMonoid (unframedCircleGrading R) where
  one_mem := ⟨_, rfl⟩
  mul_mem i j := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (DirectSum.of_mul_of a b).symm⟩

/-- The degree completion of the algebra of unframed chord diagrams on the circle: the product of
its homogeneous parts, multiplied by the extension of the connected sum.


-/
abbrev UnframedCircleSeries : Type _ :=
  gradedCompletion (R := R) (A := UnframedCircleSum R) (unframedCircleGrading R)

/-- The monoid structure of series of unframed chord diagrams on the circle. -/
instance : AddCommMonoid (UnframedCircleSeries R) :=
  inferInstanceAs (AddCommMonoid (gradedCompletion (unframedCircleGrading R)))

/-- The commutative ring of series of unframed chord diagrams on the circle. -/
instance : CommRing (UnframedCircleSeries R) :=
  inferInstanceAs (CommRing (gradedCompletion (unframedCircleGrading R)))

/-- The module of series of unframed chord diagrams on the circle. -/
instance : Module R (UnframedCircleSeries R) :=
  inferInstanceAs (Module R (gradedCompletion (unframedCircleGrading R)))

/-- The algebra of series of unframed chord diagrams on the circle. -/
instance : Algebra R (UnframedCircleSeries R) :=
  inferInstanceAs (Algebra R (gradedCompletion (unframedCircleGrading R)))

namespace UnframedCircleSeries

/-- The homogeneous part of order `n` of a series of unframed chord diagrams on the circle.

-/
def component (n : ℕ) : UnframedCircleSeries R →ₗ[R] UnframedCircleSpace R n :=
  DirectSum.component R ℕ _ n ∘ₗ GradedCompletion.component n

theorem lof_mem_unframedCircleGrading {n : ℕ} (a : UnframedCircleSpace R n) :
    DirectSum.lof R ℕ (UnframedCircleSpace R) n a ∈ unframedCircleGrading R n :=
  ⟨a, rfl⟩

variable {R}

/-- The series with prescribed homogeneous parts. -/
def mk (a : ∀ n, UnframedCircleSpace R n) : UnframedCircleSeries R :=
  GradedCompletion.mk (fun n => DirectSum.lof R ℕ _ n (a n))
    fun n => lof_mem_unframedCircleGrading R (a n)

end UnframedCircleSeries

end Canon.FiniteType

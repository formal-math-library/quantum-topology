import Canon.Other.Proofs.FiniteType.UnframedConnectSumRing

/-!
# The algebra of chord diagrams on the circle

Under connected sum the framed chord diagrams on the circle (modulo 4T) form a commutative
graded algebra. Its degree completion is the algebra in which the Kontsevich integral of a framed
knot lives. The unframed algebra is in `Canon.FiniteType.UnframedCircleAlgebra`.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R)

/-- The homogeneous part of order `n` of the algebra of framed chord diagrams on the circle. -/
abbrev CircleChordSpace (n : ℕ) : Type _ := FramedChordSpace R Skeleton.circle n

/-- The algebra of framed chord diagrams on the circle: the finite sums of classes of diagrams of
any orders, multiplied by connected sum. -/
abbrev CircleChordSum : Type _ := ⨁ n, CircleChordSpace R n

instance : CommRing (CircleChordSum R) :=
  DirectSum.commRing _

/-- The part of order `n` of the algebra of chord diagrams on the circle. -/
def circleGrading (n : ℕ) : Submodule R (CircleChordSum R) :=
  LinearMap.range (DirectSum.lof R ℕ (CircleChordSpace R) n)

instance : SetLike.GradedMonoid (circleGrading R) where
  one_mem := ⟨_, rfl⟩
  mul_mem i j := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (DirectSum.of_mul_of a b).symm⟩

/-- The degree completion of the algebra of framed chord diagrams on the circle.


-/
abbrev CircleChordSeries : Type _ :=
  gradedCompletion (R := R) (A := CircleChordSum R) (circleGrading R)

/-- The monoid structure of series of chord diagrams on the circle. -/
instance : AddCommMonoid (CircleChordSeries R) :=
  inferInstanceAs (AddCommMonoid (gradedCompletion (circleGrading R)))

/-- The commutative ring of series of chord diagrams on the circle. -/
instance : CommRing (CircleChordSeries R) :=
  inferInstanceAs (CommRing (gradedCompletion (circleGrading R)))

/-- The module of series of chord diagrams on the circle. -/
instance : Module R (CircleChordSeries R) :=
  inferInstanceAs (Module R (gradedCompletion (circleGrading R)))

/-- The algebra of series of chord diagrams on the circle. -/
instance : Algebra R (CircleChordSeries R) :=
  inferInstanceAs (Algebra R (gradedCompletion (circleGrading R)))

namespace CircleChordSeries

/-- The homogeneous part of order `n` of a series of chord diagrams on the circle.

-/
def component (n : ℕ) : CircleChordSeries R →ₗ[R] FramedChordSpace R Skeleton.circle n :=
  DirectSum.component R ℕ _ n ∘ₗ GradedCompletion.component n

theorem lof_mem_circleGrading {n : ℕ} (a : CircleChordSpace R n) :
    DirectSum.lof R ℕ (CircleChordSpace R) n a ∈ circleGrading R n :=
  ⟨a, rfl⟩

variable {R}

/-- The series with prescribed homogeneous parts. -/
def mk (a : ∀ n, CircleChordSpace R n) : CircleChordSeries R :=
  GradedCompletion.mk (fun n => DirectSum.lof R ℕ _ n (a n))
    fun n => lof_mem_circleGrading R (a n)

end CircleChordSeries

end Canon.FiniteType

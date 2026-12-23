/-
Values and degrees of the cabling maps of chord diagrams on strands.
-/
import Mathlib.Tactic.FinCases
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.StrandChord.Cabling

/-!
# The cabling maps on classes of diagrams

The value of `ChordAlgebra.pull` on the class of a diagram is the sum of the classes of its
liftings, and `ChordAlgebra.pull` keeps the degree.

For the completed algebra: the exponential of a homogeneous element of degree one of a graded
completion has the exponential of its negative as inverse, and substituting elements of degree
one for the variables of a noncommutative polynomial keeps the degree.
-/

namespace StrandChord

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

variable [Fintype κ] (f : κ → Option ι)

/-- The cabling map sends the class of a diagram to the sum of the classes of its liftings. -/
theorem pull_of (D : Diagram ι) :
    pull R f (of R ι D) = ((D.lifts f).map (of R κ)).sum :=
  lift_of R (liftSum R f) _ D

/-- The cabling maps keep the degree. -/
theorem pull_mem_degreePart (d : ℕ) (a : ChordAlgebra R ι) (ha : a ∈ degreePart R ι d) :
    pull R f a ∈ degreePart R κ d := by
  unfold degreePart at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [pull_of]
    have := liftSum_mem_degreePart R f D
    rwa [show D.degree = d from hD] at this
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end ChordAlgebra

end StrandChord

namespace FreeAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {X : Type*}

/-- The algebra map from noncommutative polynomials that sends the variables to elements of
degree one carries homogeneous polynomials of degree `d` to elements of degree `d`. -/
theorem lift_mem_of_mem_gradedPart {g : X → A} (hg : ∀ x, g x ∈ 𝒜 1) (d : ℕ)
    (a : FreeAlgebra R X) (ha : a ∈ FreeAlgebra.gradedPart R X d) :
    FreeAlgebra.lift R g a ∈ 𝒜 d := by
  have key : ∀ d, FreeAlgebra.gradedPart R X d ≤
      Submodule.comap (FreeAlgebra.lift R g).toLinearMap (𝒜 d) := by
    intro d
    induction d with
    | zero =>
      rw [FreeAlgebra.gradedPart, pow_zero, Submodule.one_le]
      show FreeAlgebra.lift R g 1 ∈ 𝒜 0
      rw [map_one]
      exact SetLike.GradedOne.one_mem
    | succ d ih =>
      rw [FreeAlgebra.gradedPart, pow_succ, Submodule.mul_le]
      intro m hm n hn
      show FreeAlgebra.lift R g (m * n) ∈ 𝒜 (d + 1)
      rw [map_mul]
      refine SetLike.mul_mem_graded (ih hm) ?_
      have h1 : Submodule.span R (Set.range (FreeAlgebra.ι R)) ≤
          Submodule.comap (FreeAlgebra.lift R g).toLinearMap (𝒜 1) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        show FreeAlgebra.lift R g (FreeAlgebra.ι R x) ∈ 𝒜 1
        rw [FreeAlgebra.lift_ι_apply]
        exact hg x
      exact h1 hn
  exact key d ha

end FreeAlgebra

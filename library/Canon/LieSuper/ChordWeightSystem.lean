import Canon.LieSuper.ClosedWeightSystem
import Canon.Jacobi.ChordSpace

/-!
# The weight system of a representation on the algebra of chord diagrams

A metrized Lie algebra `g` with a representation `T` on a vector space of finite dimension gives
the linear form `φ_g^T = Tr ∘ U(T) ∘ φ_g` on the algebra of chord diagrams modulo the four-term
relations, where `φ_g` is the universal weight system with values in `U(g)` and `U(T)` is the
homomorphism of algebras from `U(g)` to the endomorphisms that extends `T`. Here it is defined
for a metrized Lie superalgebra with a representation on a super vector space, with the
supertrace, as the restriction to chord diagrams of the weight system on closed Jacobi diagrams.

## Main definition

* `LieSuperalgebraB.chordWeightSystem`: the weight system `φ_g^T` of a representation, a linear
  form on the algebra of chord diagrams on a circle.
-/

noncomputable section

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The **weight system of a representation on chord diagrams**, `φ_g^T = Tr ∘ U(T) ∘ φ_g`, for
a metrized Lie superalgebra `g` with form `B` and a representation `ρ` of `g` by matrices on a
super vector space with a basis of degrees `ε`: the linear form on the algebra of chord diagrams
on a circle modulo the four-term relations whose value on the class of a chord diagram `D` is
the supertrace of the image of `φ_g(D)` under `U(ρ)`. Here `φ_g(D)` in `U(g)` is the value of the
universal weight system and `U(ρ)` is the homomorphism of algebras from `U(g)` to the matrices
that extends `ρ`. It is the composition of `LieSuperalgebraB.weightSystem`, the weight system of
the representation on closed Jacobi diagrams, with the map `Jacobi.ofChordSpace` that regards a
chord diagram as a closed diagram without trivalent vertices. For a Lie algebra with a
representation on a vector space, the case of zero odd part and of even degrees, the supertrace
is the trace.

See more: cdm-vassiliev-book p.175
See more: cdm-vassiliev-book p.176
Convention: the zero map when ρ is not a representation of g, and when the form B does not metrize g; for a Lie superalgebra over a field of characteristic zero with a representation by matrices on a super vector space, where the source has a complex Lie algebra, a vector space and the trace. -/
def chordWeightSystem [FiniteDimensional K L] (k : Type*) [CommRing k] [Algebra k K]
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (ε : κ → ZMod 2)
    (ρ : L →ₗ[K] Matrix κ κ K) : ChordDiagram.Space k 1 →ₗ[k] K :=
  g.weightSystem k B ε ρ ∘ₗ Jacobi.ofChordSpace k

end LieSuperalgebraB

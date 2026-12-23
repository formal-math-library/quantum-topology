/-
Diffeomorphisms of a closed surface no power of which acts trivially on the skeins of the
thickened surface modulo the radical.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Surface.MappingClassGroup

/-!
# Diffeomorphisms acting with infinite order on skeins modulo the radical

Let `S` be a surface without marked points, `o` an orientation of `S` and `A` a non-zero complex
number.  A diffeomorphism `f` of `S` acts on the skein module of the thickened surface by
`f × id`, and this action preserves the radical.  The quantum representation of the class of `f`
is the action induced on the quotient, so the class of `f` has infinite order in the quantum
representation exactly when no positive power of `f` fixes all the classes of framed links
modulo the radical.  This file states that property of `f` without mentioning the quantum
representation, in the form in which it is proved for explicit diffeomorphisms and in which it
is carried from one surface to a diffeomorphic one.

## Main definitions

* `QuantumRep.ActsWithInfiniteOrder o A f`: for every `m ≥ 1` some framed link `K` of the
  thickened surface and its image under `f ^ m × id` have classes which differ modulo the
  radical.
-/

open scoped Manifold ContDiff

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- No positive power of the diffeomorphism `f` of the oriented surface `S` acts trivially on
the skeins of the thickened surface modulo the radical at the parameter `A`: for every `m ≥ 1`
there are framed links `K` and `K'` of `S × ℝ`, the second being the image of the first under
`f ^ m × id`, whose classes in the skein module do not differ by an element of the radical. -/
def ActsWithInfiniteOrder (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ)
    (f : Surface.diffeoGroup o (∅ : Set S)) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      shadow K' =
        Prod.map (((f ^ m : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S)) id '' shadow K ∧
      Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A K -
        Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A K' ∉
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A

end QuantumRep

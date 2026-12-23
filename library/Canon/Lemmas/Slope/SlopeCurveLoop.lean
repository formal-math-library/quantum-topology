/-
Slope curves on the boundary torus of a tube as loops of the torus, and their complement.
-/
import Canon.Slope.BoundarySlope
import Canon.Lemmas.Knot.TorusCoordCurve
import Canon.Lemmas.Topology.CircleDegree

/-!
# Slope curves as loops of the torus

The `i`-th boundary torus of a tube `T` has the angular coordinates `(u, w) ↦ T i (arg u, w)`,
with `u` and `w` on the unit circle.  A simple closed curve of slope `p/q` on the boundary torus
is, in these coordinates, an embedded circle of the torus `Circle × Circle` with degree `q` in
the first coordinate and `p` in the second.  Since `p` and `q` are coprime, its class is not zero
and it does not separate the torus.

## Main results

* `Knot.Tube.IsSlopeCurve.exists_loop`: a slope curve is the image, in the angular coordinates,
  of an embedded circle of the torus with degrees `(q, p)`.
-/

open scoped Manifold
open Set Metric Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **A slope curve is an embedded circle of the torus.**  A simple closed curve of slope `p/q`
on the `i`-th boundary torus of a tube is the image, in the angular coordinates
`(u, w) ↦ T i (arg u, w)`, of an injective loop of the torus `Circle × Circle` whose first
coordinate has degree `q` and whose second coordinate has degree `p`. -/
theorem IsSlopeCurve.exists_loop {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (hC : T.IsSlopeCurve i C p q) :
    ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
      (range fun u : Circle => T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) = C ∧
      Circle.degree (ContinuousMap.fst.comp γ) = q ∧
      Circle.degree (ContinuousMap.snd.comp γ) = p := by
  obtain ⟨-, a, b, ha, hb, hqa, hpb, hinj, rfl⟩ := hC
  exact T.exists_loop_of_lift i ha hb hqa hpb hinj

end Knot.Tube

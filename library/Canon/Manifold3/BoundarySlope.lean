/-
Curves of given coefficients on the boundary tori of a 3-manifold with boundary.
-/
import Canon.Manifold3.BoundaryTori

/-!
# Curves on boundary tori

A Dehn filling attaches a solid torus to a boundary torus `Tᵢ` so that its meridian is glued onto
a curve of the class `p mᵢ + q lᵢ`, where `mᵢ` and `lᵢ` are the chosen generators of the torus.

* `Manifold3.BoundaryTori.curve T i p q`: the closed curve of the class `p mᵢ + q lᵢ` on the
  `i`-th boundary torus, which runs `p` times around its meridian and `q` times around its
  longitude.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- The closed curve of the class `p mᵢ + q lᵢ` on the `i`-th boundary torus, onto which a Dehn
filling with the coefficients `(p, q)` glues the meridian of the solid torus. In the
parametrisation of the torus by `S¹ × S¹`, whose coordinate circles are the meridian `mᵢ` and the
longitude `lᵢ`, it is the curve `u ↦ (u ^ p, u ^ q)`, which runs `p` times around the meridian
and `q` times around the longitude. It is a simple closed curve exactly when `p` and `q` are
coprime, and the pairs `(p, q)` and `(-p, -q)` give the same curve run in its two directions.

See more: thurston-gt3m-notes p.68 ; purcell-hyperbolic-knot-theory p.127
Convention: the class `p m + q l` is given by a closed curve representing it, `u ↦ (u ^ p, u ^ q)` in the parametrisation with coordinate circles `m`, `l`; `(p, q)` and `(-p, -q)` give one slope, in its two directions; for a non-coprime pair the curve is not simple and no slope, constant for `(0, 0)`. -/
noncomputable def BoundaryTori.curve (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) (u : Circle) :
    M :=
  T.torus i (u ^ p, u ^ q)

end Manifold3

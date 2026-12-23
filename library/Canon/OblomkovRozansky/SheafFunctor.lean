import Canon.OblomkovRozansky.ClosurePullback
import Canon.OblomkovRozansky.Descent
import Canon.OblomkovRozansky.KnorrerReduction

/-!
# From factorizations to complexes on the free flag Hilbert scheme

The functor of Oblomkov and Rozansky from the homotopy category of factorizations of the potential
of `𝒳_2` to the periodic derived category of the free flag Hilbert scheme: the Knörrer reduction,
the pullback along the closure map and the descent to the quotient by the Borel subgroup.

## Main definitions

* `FurtherTheory.sheafComplex n`: the functor to the periodic complexes.
* `FurtherTheory.sheafFunctor n`: the functor on the homotopy category.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable (n : ℕ)

/-- The periodic complex of a factorization: its Knörrer reduction, pulled back along the closure
map `(X, Y, v) ↦ (X, 1, Y)` and descended to the quotient by the Borel subgroup. -/
abbrev sheafComplex :
    MixedFactorization (configurationSpace n 2) (potential n) ⥤ PeriodicComplex n :=
  knorrerReduction n ⋙ closurePullback (fun p => neg_eq_zero.2 (reducedPotential_unitPoint p)) ⋙
    descent n

/-- The functor of Oblomkov and Rozansky from the homotopy category of factorizations of the
potential of `𝒳_2` to the periodic derived category of the free flag Hilbert scheme: the Knörrer
reduction to `𝔟 × G × 𝔫`, the pullback `j_e^*` along `(X, Y, v) ↦ (X, 1, Y)` and the descent to the
quotient by the Borel subgroup.  It carries the factorization of a braid to the complex of the braid.

See more: oblomkov-rozansky-knot-homology-sheaves p.18, the complex of a braid
See more: oblomkov-rozansky-knot-homology-sheaves p.17, the closure map `j_e`
See more: oblomkov-rozansky-knot-homology-sheaves p.50, the reduction to `𝔟 × G × 𝔫`
Convention: `j_e^*` is taken on all triples `(X, Y, v)`; the derived category sees only the stable ones. -/
def sheafFunctor :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      DerivedCategory n :=
  CategoryTheory.Quotient.lift _ (sheafComplex n ⋙ (stableQuasiIsos n).Q) fun _ _ _ _ h =>
    map_descent_of_homotopic (homotopic_closurePullback _ (homotopic_knorrerReduction h))

end FurtherTheory

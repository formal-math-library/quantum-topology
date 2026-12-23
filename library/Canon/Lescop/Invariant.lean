/-
The Casson–Walker–Lescop invariant of closed oriented 3-manifolds.
-/
import Canon.Bordism.Basic
import Canon.Kirby.Surgery
import Canon.Lescop.Formula

/-!
# The Casson–Walker–Lescop invariant

Lescop's invariant of a closed oriented 3-manifold `M` is computed from a surgery presentation
`L` of `M` in the 3-sphere: it is `(-1)^(b₋) F(L)`, where `F` is the global surgery formula and
`b₋` the number of negative eigenvalues of the linking matrix.

## Main definitions

* `Lescop.IsLescopInvariant M z`: `z` is the invariant computed from some presentation of `M`.

That every presentation gives the same value is a theorem, so this is a relation.
-/

open scoped Manifold

namespace Lescop

/-- The value `(-1)^(N₋(L)) x` read from the value `x` of the formula on a presentation `L`, where
`N₋(L)` is the number of negative eigenvalues of the linking matrix. -/
noncomputable def IsLescopInvariant.ofFormulaValue {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : ℚ) : ℚ :=
  (-1) ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia * x

/-- The rational number `z` is the **Casson–Walker–Lescop invariant** `λ_L(M)` of the closed
oriented 3-manifold `M`, computed by Lescop's global surgery formula: some framed link `L` in the
3-sphere gives `M` by surgery, and `z = (-1)^(N₋(L)) F(L)`, where `N₋(L)` is the number of negative
eigenvalues of the linking matrix of `L`. Every connected `M` has exactly one such number
(`Lescop.wellDefined`). In Lescop's normalisation this is `0` for the 3-sphere, and `|H₁(M; ℤ)| / 2`
times Walker's invariant for a rational homology sphere
(`Lescop.isLescopInvariant_iff_walkerValue`). The number does not depend on `L`
(`Lescop.globalSurgeryFormula_wellDefined_proved`), and Walker's invariant is compared in
`Lescop.lescopInvariant_eq_walker_proved`.

See more: standard textbooks
See more: meilhan-borromean-casson p.2
See more: ohtsuki-problems-invariants p.142
Convention: a relation given by Lescop's own formula on any surgery presentation; that `z` exists and is unique for connected `M`, and the comparison with Walker's invariant, are her theorems and are not part of the definition. -/
def IsLescopInvariant (M : BordismB.ClosedOrientedManifold 3) (z : ℚ) : Prop :=
  ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : ℚ), Kirby.IsSurgery L M.carrier M.orientation ∧ IsFormulaValue L x ∧
      z = IsLescopInvariant.ofFormulaValue L x

end Lescop

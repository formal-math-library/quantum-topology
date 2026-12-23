/-
The central simple superalgebras `k[e] / (e ^ 2 - a)` with `e` odd.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Canon.Lemmas.Superalgebra.CliffordGrading

/-!
# The central simple superalgebras `k[e] / (e ^ 2 - a)` with `e` odd

For `a ≠ 0` in a field `k` with `2 ≠ 0`, the algebra `k[e] / (e ^ 2 - a)` with `e` odd is a
central simple superalgebra; for `a = 1` it is the Clifford algebra `Cliff(1)` of a line.

## Main definitions

* `BrauerWall.clifford a ha h2`: the central simple superalgebra `k[e] / (e ^ 2 - a)`.
-/

universe u

namespace BrauerWall

variable {k : Type u} [Field k] {a : k}

/-- The superalgebra `k[e] / (e ^ 2 - a)` with `e` odd is central simple when `a ≠ 0` and
`2 ≠ 0`. -/
theorem isCentralSimple_cliffordGrading (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    IsCentralSimple (cliffordGrading a) :=
  ⟨inferInstance, inferInstance, fun I _ hI => cliffordGrading_eq_bot_or_eq_top ha I hI,
    fun i z h1 h2' => cliffordGrading_supercentral ha h2 i z ⟨h1, h2'⟩⟩

/-- The superalgebra `k ⊕ k e` with `e` odd and `e ^ 2 = a`, for `a ≠ 0` and `2 ≠ 0` in `k`.
For `a = 1` this is `Cliff(1)`. -/
noncomputable def clifford (a : k) (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    CentralSimpleSuperalgebra k where
  carrier := QuadraticAlgebra k a 0
  grading := cliffordGrading a
  isCentralSimple := isCentralSimple_cliffordGrading ha h2

/-- The super-opposite of `k[e] / (e ^ 2 - a)` is isomorphic to `k[e] / (e ^ 2 + a)` as a
graded algebra. -/
theorem isomorphic_superOpposite_cliffordGrading (a : k) :
    GradedAlgebra.Isomorphic (Algebra.SuperOpposite.grading (cliffordGrading a))
      (cliffordGrading (-a)) :=
  exists_algEquiv_superOpposite_cliffordGrading a

end BrauerWall

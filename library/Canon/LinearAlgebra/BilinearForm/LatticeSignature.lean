/-
Signature of an integral bilinear form on a free abelian group of finite rank.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Signature of a symmetric unimodular form

For a free abelian group `V` of finite rank with a bilinear form `V × V → ℤ`, the Gram matrix
`Q i j = v i · v j` of the form in a basis `v` is an integer matrix; regarded as a real matrix it
has a signature, the number of its positive eigenvalues minus the number of its negative
eigenvalues.

## Main definition

* `LinearMap.BilinForm.latticeSignature B`: the signature of the Gram matrix of `B` in a basis of
  `V`.

For a symmetric form the value does not depend on the basis (Sylvester's law of inertia); this
and the values on the standard forms are proved in `LatticeSignature/Sanity.lean`.
-/

namespace LinearMap.BilinForm

/-- The **signature** of a bilinear form `B : V × V → ℤ` on a free abelian group `V` of finite
rank: the number of positive eigenvalues minus the number of negative eigenvalues, counted with
multiplicity, of the Gram matrix `Q i j = B (v i) (v j)` of `B` in a basis `v` of `V`, the
integer matrix `Q` being regarded as a real matrix.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.86.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §101.3, Definitions p.2447 and p.2449–2450,
Proposition 101.8; Benedetti, Lectures on Differential Topology, arXiv:1907.10297
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.85.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §101.3, Definitions p.2447 and p.2449–2450,
Proposition 101.8; Benedetti, Lectures on Differential Topology, arXiv:1907.10297
Convention: the basis is Mathlib's chosen basis of the free module `V`; for a symmetric form every basis gives the same number. Symmetry and unimodularity are not assumed: for a form that is not symmetric the real roots of the characteristic polynomial of the Gram matrix in the chosen basis are counted. -/
noncomputable def latticeSignature {V : Type*} [AddCommGroup V] [Module.Free ℤ V]
    [Module.Finite ℤ V] (B : LinearMap.BilinForm ℤ V) : ℤ :=
  ((LinearMap.BilinForm.toMatrix (Module.Free.chooseBasis ℤ V) B).map (Int.cast : ℤ → ℝ)).signature

end LinearMap.BilinForm

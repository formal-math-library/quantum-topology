/-
Statement: finite type invariants distinguish integral homology 3-spheres (open conjecture).
-/
import Canon.Manifold3.FiniteType

universe u

/-- **Finite type invariants distinguish integral homology 3-spheres** (open conjecture).  Let
`c` and `c'` be two elements of the set `ℳ` of oriented integral homology 3-spheres, taken up to
orientation-preserving diffeomorphism.  Suppose that for every commutative ring `R`, every
integer `d ≥ 0` and every linear form `v` on the free `R`-module on `ℳ` which is a finite type
invariant of `F^as`-degree `d`, of `F^b`-degree `d` or of `F^Y`-degree `d`, that is, which
vanishes on the submodule of index `d + 1` of the filtration by algebraically split links, by
boundary links or by Y-graphs, the values of `v` on `c` and on `c'` are equal.  Then `c = c'`:
the two homology spheres are related by an orientation-preserving diffeomorphism.

Catalogue: qt-prop-finite-type-invariants-distinguish-integral-homology-3-spher
First proved or stated (we believe): Ohtsuki (ed.) (2002), Problems on invariants of knots and 3-manifolds. -/
theorem Manifold3.eq_of_forall_isFiniteType_eq (c c' : Manifold3.HomologySphereClass)
    (h : ∀ (R : Type u) [CommRing R] (v : (Manifold3.HomologySphereClass →₀ R) →ₗ[R] R) (d : ℕ),
      Manifold3.IsFiniteTypeOfDegree (Manifold3.asFiltration R) d v ∨
        Manifold3.IsFiniteTypeOfDegree (Manifold3.boundaryFiltration R) d v ∨
        Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration R) d v →
      v (Finsupp.single c 1) = v (Finsupp.single c' 1)) :
    c = c' := sorry

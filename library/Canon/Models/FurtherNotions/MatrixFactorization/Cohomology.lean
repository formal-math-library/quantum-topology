import Canon.Algebra.Homology.MatrixFactorization.Basic

/-!
# The cohomology of a factorization of zero given by a matrix
-/

universe u

namespace FreeFactorization

variable {R : Type u} [CommRing R] {w : R}

/-- The cohomology `ker d / im d` of a factorization. It is used for factorizations of zero, for
which `im d` lies in `ker d`. -/
abbrev Cohomology (M : FreeFactorization R w) : Type u :=
  LinearMap.ker M.d.mulVecLin ⧸
    (LinearMap.range M.d.mulVecLin).submoduleOf (LinearMap.ker M.d.mulVecLin)

end FreeFactorization

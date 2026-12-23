/-
A spanning family that is detected by linear forms is a basis.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# A basis from a nondegenerate pairing

The relative Kauffman skein module of the cylinder is spanned by the classes of one relative
framed link for each matching of the framed points, and the closure pairing gives as many linear
forms on it.  This file has the linear algebra which turns these two facts into a basis: over a
domain, a finite spanning family `v` together with linear forms `Φ i` whose matrix of values
`Φ i (v j)` has a nonzero determinant is linearly independent, hence a basis.

## Main results

* `Skein.RelKauffmanCylinder.nonempty_basis_of_det_ne_zero`: a module over a domain with such a
  family and such forms has a basis indexed like the family.
-/

namespace Skein

namespace RelKauffmanCylinder

/-- **A spanning family detected by linear forms is a basis.**  Let `v` be a finite family
spanning the module `M` over the domain `R`, and let `Φ i` be linear forms on `M`, one for each
index.  If the determinant of the matrix of values `Φ i (v j)` is not zero, then `v` is linearly
independent, and so `M` has a basis with the index type of `v`. -/
theorem nonempty_basis_of_det_ne_zero {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤)
    (Φ : ι → M →ₗ[R] R) (hdet : (Matrix.of fun i j => Φ i (v j)).det ≠ 0) :
    Nonempty (Module.Basis ι R M) := by
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (Matrix.of fun i j => Φ i (v j)).mulVec c = 0 := by
      funext i
      have hi := congrArg (Φ i) hc
      rw [map_sum, map_zero] at hi
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) i
  exact ⟨Module.Basis.mk hli hv.ge⟩

end RelKauffmanCylinder

end Skein

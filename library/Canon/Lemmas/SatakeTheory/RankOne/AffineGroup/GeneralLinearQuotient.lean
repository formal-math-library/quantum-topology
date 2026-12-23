import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGroup.GeneralLinear

/-!
# The affine quotient `GL_n / G`

Let `c` be an `n × n` matrix of coefficients generating a commutative Hopf algebra `H` over a
field `k`, that is, a closed embedding of `G = Spec H` in `GL_n`. Then `G` acts on `GL_n` by
right translation, `x ↦ x c`, and this action is free. If `H` has a normalised integral, then the
invariant functions form a finitely generated algebra `B`, the coordinate ring of `GL_n` is
faithfully flat over `B` and the shear map is bijective: `GL_n → Spec B` is a `G`-torsor, so the
quotient `GL_n / G` is affine and of finite type.
-/

noncomputable section

open TensorProduct Coalgebra SatakeTheory.RankOne.Module.GeneralLinearBasis

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.GeneralLinearQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

variable (k n) in
/-- The coordinate function `x_{ij}` of the general linear group. -/
def entry (i j : Fin n) : CoordRing k n :=
  Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))

/-- Two algebra maps out of the coordinate ring of `GL_n` that agree on the entries `x_{ij}` are
equal. -/
theorem algHom_ext {Y : Type u} [CommRing Y] [Algebra k Y] {f g : CoordRing k n →ₐ[k] Y}
    (h : ∀ i j, f (entry k n i j) = g (entry k n i j)) : f = g :=
  (points k n Y).injective (Units.ext (Matrix.ext h))

/-- A generating matrix of coefficients as an invertible matrix. -/
def comatrixUnit : (Matrix (Fin n) (Fin n) H)ˣ where
  val := Matrix.of c
  inv := Matrix.of fun i j ↦ HopfAlgebra.antipode k (c i j)
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_mul_antipode]
  inv_val := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_antipode_mul]

end SatakeTheory.RankOne.HopfAlgebra.GeneralLinearQuotient

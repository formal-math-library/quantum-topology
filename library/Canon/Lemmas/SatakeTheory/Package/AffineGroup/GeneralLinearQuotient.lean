import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.Lemmas.SatakeTheory.Package.AlgebraicGroup.GeneralLinear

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

open TensorProduct Coalgebra SatakePackage.Module.GeneralLinearBasis

universe u

namespace SatakePackage.HopfAlgebra.GeneralLinearQuotient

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

/-- The universal invertible matrix. -/
def universalMatrix (k : Type u) [Field k] (n : ℕ) : (Matrix (Fin n) (Fin n) (CoordRing k n))ˣ :=
  points k n _ (AlgHom.id k _)

/-- The entries of the universal matrix are the functions `x_{ij}`. -/
theorem universalMatrix_apply (i j : Fin n) :
    (universalMatrix k n : Matrix (Fin n) (Fin n) (CoordRing k n)) i j = entry k n i j :=
  rfl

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

/-- Right translation `x ↦ x c` on functions. -/
def translate : CoordRing k n →ₐ[k] CoordRing k n ⊗[k] H :=
  (points k n (CoordRing k n ⊗[k] H)).symm
    (Units.map ((Algebra.TensorProduct.includeLeft :
        CoordRing k n →ₐ[k] CoordRing k n ⊗[k] H).toRingHom.mapMatrix).toMonoidHom
      (universalMatrix k n) *
    Units.map ((Algebra.TensorProduct.includeRight :
        H →ₐ[k] CoordRing k n ⊗[k] H).toRingHom.mapMatrix).toMonoidHom (comatrixUnit hc))

/-- Right translation on an entry: `x_{ij} ↦ ∑ x_{il} ⊗ c_{lj}`. -/
theorem translate_entry (i j : Fin n) :
    translate hc (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] c l j := by
  refine (points_symm_apply (k := k) _ _ false i j).trans ?_
  simp [Matrix.mul_apply, universalMatrix_apply, comatrixUnit]

/-- The coaction of right translation. -/
def coaction : RightComodule k H (CoordRing k n) :=
  RightComodule.ofAlgHom (translate hc)
    (by
      have key : (Algebra.TensorProduct.assoc k k k (CoordRing k n) H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (translate hc) (AlgHom.id k H)).comp (translate hc)) =
          (Algebra.TensorProduct.map (AlgHom.id k (CoordRing k n))
            (Bialgebra.comulAlgHom k H)).comp (translate hc) := by
        refine algHom_ext (k := k) (Y := CoordRing k n ⊗[k] (H ⊗[k] H)) fun i j ↦ ?_
        simp [translate_entry, hc.1, sum_tmul, tmul_sum]
        exact Finset.sum_comm
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun key a)
    (by
      have key : (Algebra.TensorProduct.rid k k (CoordRing k n)).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k (CoordRing k n))
            (Bialgebra.counitAlgHom k H)).comp (translate hc)) = AlgHom.id k _ := by
        refine algHom_ext fun i j ↦ ?_
        simp [translate_entry, hc.2]
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun key a)

/-- Right translation is a comodule algebra. -/
theorem isAlgebraCoaction : (coaction hc).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- The coaction on an entry. -/
theorem coaction_entry (i j : Fin n) :
    (coaction hc).coact (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] c l j :=
  translate_entry hc i j

end SatakePackage.HopfAlgebra.GeneralLinearQuotient

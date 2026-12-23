import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent

/-!
# Tangent vectors of a group as matrices

A representation with a weight basis turns tangent vectors at the unit into matrices.  The adjoint
action becomes conjugation, and the velocity of a point along the flow of a derivation `D` becomes
`D (g) g⁻¹`.

## Main definitions and results

* `HopfAlgebra.velocity`: the velocity of a point.
* `HopfAlgebra.WeightRep.tangentMat`: the matrix of a tangent vector.
* `HopfAlgebra.WeightRep.tangentMat_tangentAdjoint`, `HopfAlgebra.WeightRep.tangentMat_velocity`
-/

noncomputable section

open TrivSqZeroExt

universe u

namespace HopfAlgebra

section Velocity

variable {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- The first order `f ↦ f + ε D f` of the flow of a derivation. -/
def flowAlgHom (D : Derivation k R R) : R →ₐ[k] DualNumber R :=
  { toFun := fun f ↦ inl f + inr (D f)
    map_one' := by simp
    map_mul' := fun f g ↦ TrivSqZeroExt.ext (by simp) (by simp; ring)
    map_zero' := by simp
    map_add' := fun f g ↦ TrivSqZeroExt.ext (by simp) (by simp)
    commutes' := fun c ↦ TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
      (by simp [algebraMap_eq_inl']) }

@[simp]
theorem fst_flowAlgHom (D : Derivation k R R) (f : R) : (flowAlgHom D f).fst = f := by
  simp [flowAlgHom]

@[simp]
theorem snd_flowAlgHom (D : Derivation k R R) (f : R) : (flowAlgHom D f).snd = D f := by
  simp [flowAlgHom]

/-- The velocity of a point along the flow of a derivation is a tangent vector. -/
theorem exists_tangentPoint_eq_flow (D : Derivation k R R) (g : Points k H R) :
    ∃ v : tangentSpace k H R, tangentPoint v = pointsMap k H (flowAlgHom D) g *
      (pointsMap k H (inlAlgHom k R) g)⁻¹ :=
  exists_tangentPoint_eq (by
    have h : (fstAlgHom k R).comp (flowAlgHom D) = AlgHom.id k _ := AlgHom.ext fun f ↦ by simp
    have h' : (fstAlgHom k R).comp (inlAlgHom k R) = AlgHom.id k _ := AlgHom.ext fun f ↦ by simp
    rw [map_mul, map_inv, pointsMap_pointsMap, pointsMap_pointsMap, h, h', mul_inv_cancel])

/-- The logarithmic derivative `D (g) g⁻¹` of a point. -/
def velocity (D : Derivation k R R) (g : Points k H R) : tangentSpace k H R :=
  (exists_tangentPoint_eq_flow D g).choose

/-- The point of the velocity. -/
theorem tangentPoint_velocity (D : Derivation k R R) (g : Points k H R) :
    tangentPoint (velocity D g) = pointsMap k H (flowAlgHom D) g *
      (pointsMap k H (inlAlgHom k R) g)⁻¹ :=
  (exists_tangentPoint_eq_flow D g).choose_spec

end Velocity

namespace WeightRep

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*} [AddCommGroup X]
  {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)
  {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The matrix of a tangent vector. -/
def tangentMat : tangentSpace k H R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun v := Matrix.of fun i j ↦ (v : H →ₗ[k] R) (V.c i j)
  map_add' v w := by ext; simp
  map_smul' r v := by ext; simp

/-- The entries of the matrix of a tangent vector. -/
theorem tangentMat_apply (v : tangentSpace k H R) (i j : Fin n) :
    V.tangentMat v i j = (v : H →ₗ[k] R) (V.c i j) :=
  rfl

/-- The matrix is natural. -/
theorem map_tangentMat (φ : R →ₐ[k] S) (v : tangentSpace k H R) :
    V.tangentMat (tangentBaseChange φ v) = (V.tangentMat v).map φ :=
  rfl

/-- The matrix of a point over the dual numbers that lies over `g` and moves with `v`. -/
theorem map_snd_mat_tangentPoint_mul (v : tangentSpace k H R) (g : Points k H R) :
    (V.mat (tangentPoint v * pointsMap k H (inlAlgHom k R) g)).map snd =
      V.tangentMat v * V.mat g := by
  ext i j
  rw [mat_mul, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [snd_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [snd_mul]
  have h1 : (V.mat (tangentPoint v) i l).snd = V.tangentMat v i l := snd_tangentAlgHom v (V.c i l)
  have h2 : (V.mat (pointsMap k H (inlAlgHom k R) g) l j).snd = 0 := snd_inl _ _
  have h3 : (V.mat (pointsMap k H (inlAlgHom k R) g) l j).fst = V.mat g l j := fst_inl _ _
  rw [h1, h2, h3]
  simp [mul_comm]

/-- **The adjoint action is conjugation.** -/
theorem tangentMat_tangentAdjoint (g : Points k H R) (v : tangentSpace k H R) :
    V.tangentMat (tangentAdjoint g v) = V.mat g * V.tangentMat v * V.mat g⁻¹ := by
  have h := V.map_snd_mat_tangentPoint_mul (tangentAdjoint g v) g
  rw [tangentPoint_tangentAdjoint, inv_mul_cancel_right] at h
  have h' : (V.mat (pointsMap k H (inlAlgHom k R) g * tangentPoint v)).map snd =
      V.mat g * V.tangentMat v := by
    ext i j
    rw [mat_mul, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [snd_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [snd_mul]
    have h1 : (V.mat (tangentPoint v) l j).snd = V.tangentMat v l j := snd_tangentAlgHom v (V.c l j)
    have h2 : (V.mat (pointsMap k H (inlAlgHom k R) g) i l).snd = 0 := snd_inl _ _
    have h3 : (V.mat (pointsMap k H (inlAlgHom k R) g) i l).fst = V.mat g i l := fst_inl _ _
    rw [h1, h2, h3]
    simp
  rw [h'] at h
  rw [h, mul_assoc, V.mat_mul_inv, mul_one]

/-- **The velocity is the logarithmic derivative.** -/
theorem tangentMat_velocity (D : Derivation k R R) (g : Points k H R) :
    V.tangentMat (velocity D g) = (V.mat g).map D * V.mat g⁻¹ := by
  have h := V.map_snd_mat_tangentPoint_mul (velocity D g) g
  rw [tangentPoint_velocity, inv_mul_cancel_right] at h
  have h' : (V.mat (pointsMap k H (flowAlgHom D) g)).map snd = (V.mat g).map D :=
    Matrix.ext fun i j ↦ snd_flowAlgHom D _
  rw [← h', h, mul_assoc, V.mat_mul_inv, mul_one]

end WeightRep

end HopfAlgebra

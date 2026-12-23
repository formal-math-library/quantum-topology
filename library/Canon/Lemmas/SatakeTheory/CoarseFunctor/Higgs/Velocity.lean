import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.TangentMatrix

/-!
# Velocities of points of a group

A point `g` of a group with values in an algebra with a derivation `D` has a velocity `D (g) g⁻¹`, a
tangent vector at the unit.

## Main definitions and results

* `HopfAlgebra.velocity`: the velocity of a point.
* `HopfAlgebra.WeightRep.tangentMat_velocity`: its matrix.
* `HopfAlgebra.WeightRep.trace_tangentBaseChange`: the trace form is natural.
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

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)
  {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The trace form is natural. -/
theorem trace_tangentBaseChange (φ : R →ₐ[k] S) (v w : tangentSpace k H R) :
    (V.tangentMat (tangentBaseChange φ v) * V.tangentMat (tangentBaseChange φ w)).trace =
      φ (V.tangentMat v * V.tangentMat w).trace := by
  rw [V.tangentMat_baseChange, V.tangentMat_baseChange]
  exact (congrArg Matrix.trace (Matrix.map_mul (f := (φ : R →+* S))).symm).trans
    (AddMonoidHom.map_trace (φ : R →+ S) _).symm

/-- **The velocity is the logarithmic derivative.** -/
theorem tangentMat_velocity (D : Derivation k R R) (g : Points k H R) :
    V.tangentMat (velocity D g) = (V.mat g).map D * V.mat g⁻¹ := by
  have h (g : Points k H R) : (V.mat (pointsMap k H (inlAlgHom k R) g)).map fst = V.mat g ∧
      (V.mat (pointsMap k H (inlAlgHom k R) g)).map snd = 0 := ⟨rfl, rfl⟩
  have h' : (V.mat (pointsMap k H (flowAlgHom D) g)).map snd = (V.mat g).map D :=
    Matrix.ext fun i j ↦ snd_flowAlgHom D _
  rw [← map_snd_mat_tangentPoint, tangentPoint_velocity, mat_mul, ← map_inv, Matrix.map_snd_mul,
    (h _).1, (h _).2, mul_zero, zero_add, h']

end WeightRep

end HopfAlgebra

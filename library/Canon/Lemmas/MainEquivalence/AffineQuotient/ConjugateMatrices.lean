import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.MainEquivalence.AffineQuotient.TangentProjection
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Conjugation of matrices by the points of a group

The points of an affine group `G` act on matrices by conjugation through a matrix representation.
The tangent space of the unit element goes to a space of matrices, which is stable.

## Main definitions

* `MainEquivalence.GroupNeighbourhood.pointMatrix hv T`: the matrix of a point.
* `MainEquivalence.GroupNeighbourhood.conjMatrix hv T`: conjugation by this matrix.
* `MainEquivalence.GroupNeighbourhood.IsTangentProjection hv P`: `P` is a projection to the image
  of the tangent space.

## Main results

* `MainEquivalence.GroupNeighbourhood.exists_isTangentProjection`: such a projection exists.
* `MainEquivalence.GroupNeighbourhood.IsTangentProjection.mul_conjMatrix_mul`: the image is stable.
-/

noncomputable section

universe u

open HopfAlgebra
open scoped Kronecker Matrix

namespace MainEquivalence.GroupNeighbourhood

section Points

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {v : Fin n → Fin n → H}
  (hv : FDComod.IsComatrix (k := k) v) (T : Type*) [CommRing T] [Algebra k T]

/-- The matrices of the points of a group in a representation. -/
def pointMatrix : Points k H T →* Matrix (Fin n) (Fin n) T where
  toFun g := (Matrix.of v).map g.val.ofConv
  map_one' := map_comatrix_convOne hv
  map_mul' g h := map_comatrix_convMul hv g.val h.val

/-- The points of a group act on matrices by conjugation. -/
def conjMatrix : Points k H T →* Matrix (Fin n × Fin n) (Fin n × Fin n) T where
  toFun g := (pointMatrix hv T g⁻¹)ᵀ ⊗ₖ pointMatrix hv T g
  map_one' := by simp
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

variable {T}

/-- The matrix `conjMatrix hv T g` acts by conjugation. -/
theorem conjMatrix_mulVec (g : Points k H T) (x : Matrix (Fin n) (Fin n) T) :
    conjMatrix hv T g *ᵥ x.vec = (pointMatrix hv T g * x * pointMatrix hv T g⁻¹).vec :=
  (Matrix.kronecker_mulVec_vec _ _ _).trans (by rw [Matrix.transpose_transpose])

variable {T' : Type*} [CommRing T'] [Algebra k T']

/-- Matrices of points commute with maps of algebras. -/
theorem pointMatrix_pointsMap (f : T →ₐ[k] T') (g : Points k H T) :
    pointMatrix hv T' (pointsMap k H f g) = (pointMatrix hv T g).map f :=
  rfl

/-- Conjugation commutes with maps of algebras. -/
theorem conjMatrix_pointsMap (f : T →ₐ[k] T') (g : Points k H T) :
    conjMatrix hv T' (pointsMap k H f g) = (conjMatrix hv T g).map f := by
  ext p q
  change _ * _ = f (_ * _)
  rw [map_mul, ← map_inv]
  rfl

end Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {v : Fin n → Fin n → H}
  (hv : FDComod.IsComatrix (k := k) v)

/-- The points near the unit element. -/
theorem pointsMap_mk_eq_one_iff {B : Type*} [CommRing B] [Algebra k B] (I : Ideal B)
    (c : Points k H B) : pointsMap k H (Ideal.Quotient.mkₐ k I) c = 1 ↔
      ∀ h, c.val.ofConv h - algebraMap k B (Bialgebra.counitAlgHom k H h) ∈ I := by
  have h₁ : pointsMap k H (Ideal.Quotient.mkₐ k I) c = 1 ↔
      (Ideal.Quotient.mkₐ k I).comp c.val.ofConv = (1 : WithConv (H →ₐ[k] B ⧸ I)).ofConv :=
    ⟨fun h => congrArg (fun g : Points k H (B ⧸ I) => g.val.ofConv) h,
      fun h => Units.ext (WithConv.ofConv_injective h)⟩
  rw [h₁, AlgHom.ext_iff]
  exact forall_congr' fun h => Ideal.Quotient.eq

/-- `P` is a projection to the space of matrices tangent to the group at the unit element: over an
algebra with an ideal of square zero, the points near the unit element are the matrices `1 + P z`
for the `z` with entries in the ideal. -/
def IsTangentProjection (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) : Prop :=
  ∀ {B : Type u} [CommRing B] [Algebra k B] {I : Ideal B}, I ^ 2 = ⊥ →
    (∀ c, pointsMap k H (Ideal.Quotient.mkₐ k I) c = 1 →
      P.map (algebraMap k B) *ᵥ (pointMatrix hv B c - 1).vec = (pointMatrix hv B c - 1).vec) ∧
    ∀ z : Fin n × Fin n → B, (∀ p, z p ∈ I) → ∃ c, pointsMap k H (Ideal.Quotient.mkₐ k I) c = 1 ∧
      (pointMatrix hv B c - 1).vec = P.map (algebraMap k B) *ᵥ z

/-- There is a projection to the tangent space. -/
theorem exists_isTangentProjection : ∃ P, IsTangentProjection hv P := by
  obtain ⟨P, hP⟩ := exists_tangentProjection (Bialgebra.counitAlgHom k H)
    fun p : Fin n × Fin n => v p.2 p.1
  have h {B : Type u} [CommRing B] [Algebra k B] (c : Points k H B) :
      (pointMatrix hv B c - 1).vec = fun p => c.val.ofConv (v p.2 p.1) -
        algebraMap k B (Bialgebra.counitAlgHom k H (v p.2 p.1)) := by
    ext p
    change c.val.ofConv (v p.2 p.1) - (1 : Matrix (Fin n) (Fin n) B) p.2 p.1 = _
    rw [Bialgebra.counitAlgHom_apply, hv.2, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨P, fun {B _ _ I} hI => ⟨fun c hc => ?_, fun z hz => ?_⟩⟩
  · rw [h]
    exact (hP hI).1 _ ((pointsMap_mk_eq_one_iff I c).1 hc)
  · obtain ⟨c, hc, hc'⟩ := (hP hI).2 z hz
    exact ⟨Points.ofAlgHom k H c, (pointsMap_mk_eq_one_iff I _).2 hc, (h _).trans hc'⟩

variable {P : Matrix (Fin n × Fin n) (Fin n × Fin n) k}

variable {hv} in
/-- Conjugates of tangent vectors are tangent vectors. -/
theorem IsTangentProjection.mul_conjMatrix_mul (hP : IsTangentProjection hv P) {T : Type u}
    [CommRing T] [Algebra k T] (g : Points k H T) :
    P.map (algebraMap k T) * conjMatrix hv T g * P.map (algebraMap k T) =
      conjMatrix hv T g * P.map (algebraMap k T) := by
  let B := TrivSqZeroExt T T
  let i : T →ₐ[k] B := TrivSqZeroExt.inlAlgHom k T T
  let I := TrivSqZeroExt.kerIdeal T T
  have hI : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ..
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨c, hc, hc'⟩ := (hP hI).2 (fun p => TrivSqZeroExt.inr ((Pi.single q 1 : _ → T) p))
    fun p => by simp [I, TrivSqZeroExt.mem_kerIdeal_iff_inr]
  let g' := pointsMap k H i g
  have h₁ := (hP hI).1 (g' * c * g'⁻¹) (by
    rw [map_mul, map_mul, hc, mul_one, map_inv, mul_inv_cancel])
  have h₂ : (pointMatrix hv B (g' * c * g'⁻¹) - 1).vec =
      conjMatrix hv B g' *ᵥ (pointMatrix hv B c - 1).vec := by
    rw [conjMatrix_mulVec, mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one]
  have h₃ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) T) (x : Fin n × Fin n → T) :
      A.map i *ᵥ (fun p => TrivSqZeroExt.inr (x p) : _ → B) =
        fun p => TrivSqZeroExt.inr ((A *ᵥ x) p) := by
    funext p
    refine Eq.trans ?_ (map_sum (TrivSqZeroExt.inrHom T T) _ _).symm
    exact Finset.sum_congr rfl fun q _ => TrivSqZeroExt.inl_mul_inr _ _
  have h₄ : P.map (algebraMap k B) = (P.map (algebraMap k T)).map i :=
    Matrix.ext fun p q => (i.commutes _).symm
  rw [h₂, hc', conjMatrix_pointsMap, h₄, h₃, h₃, h₃] at h₁
  ext p
  have h₅ := congrArg TrivSqZeroExt.snd (congrFun h₁ p)
  simpa only [TrivSqZeroExt.snd_inr, Matrix.mulVec_mulVec, mul_assoc] using h₅

end MainEquivalence.GroupNeighbourhood

end

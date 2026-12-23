import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# Matrices of points

An isomorphism of a group with the special linear group gives each point of the group a matrix of
determinant one.

## Main definitions and results

* `HopfAlgebra.SpecialLinearFunctions.pointMatrix`: the matrix of a point.
* `HopfAlgebra.SpecialLinearFunctions.pointMatrix_mul`: products.
* `HopfAlgebra.SpecialLinearFunctions.pointMatrix_injective` and
  `HopfAlgebra.SpecialLinearFunctions.exists_pointMatrix_eq`: points are matrices of determinant
  one.
-/

noncomputable section

open Matrix TensorProduct

namespace HopfAlgebra.SpecialLinearFunctions

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] {n : ℕ} (e : SpecialLinearFunctions k n ≃ₐc[k] H)

/-- **The matrix of a point** of a group that is isomorphic to the special linear group. -/
def pointMatrix (g : Points k H R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => g.toAlgHom (e (entry k n i j))

theorem pointMatrix_apply (g : Points k H R) (i j : Fin n) :
    pointMatrix e g i j = g.toAlgHom (e (entry k n i j)) :=
  rfl

/-- Products of points are products of matrices. -/
theorem pointMatrix_mul (g h : Points k H R) :
    pointMatrix e (g * h) = pointMatrix e g * pointMatrix e h := by
  ext i j
  have h1 : (g * h).toAlgHom (e (entry k n i j)) =
      Algebra.TensorProduct.lift g.toAlgHom h.toAlgHom (fun _ _ => .all _ _)
        (Coalgebra.comul (R := k) (e (entry k n i j))) := AlgHom.convMul_apply _ _ _
  have h2 : Coalgebra.comul (R := k) (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] entry k n l j :=
    comulAlg_entry k n i j
  rw [pointMatrix_apply, h1, ← CoalgHomClass.map_comp_comul_apply e, h2, map_sum, map_sum,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by simp [pointMatrix_apply]

theorem det_pointMatrix (g : Points k H R) : (pointMatrix e g).det = 1 := by
  have h : pointMatrix e g =
    (g.toAlgHom.comp (e : SpecialLinearFunctions k n →ₐ[k] H)).mapMatrix (generic k n) := rfl
  rw [h, ← AlgHom.map_det, det_generic, map_one]

/-- A point is determined by its matrix. -/
theorem pointMatrix_injective : Function.Injective (pointMatrix e : Points k H R → _) :=
  fun g h hg => by
    have h1 : g.toAlgHom.comp (e : SpecialLinearFunctions k n →ₐ[k] H) =
        h.toAlgHom.comp (e : SpecialLinearFunctions k n →ₐ[k] H) :=
      algHom_ext fun i j => congrFun (congrFun hg i) j
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
    obtain ⟨y, rfl⟩ := EquivLike.surjective e x
    exact DFunLike.congr_fun h1 y

/-- Every matrix of determinant one is the matrix of a point. -/
theorem exists_pointMatrix_eq {M : Matrix (Fin n) (Fin n) R} (hM : M.det = 1) :
    ∃ g : Points k H R, pointMatrix e g = M :=
  ⟨Points.ofAlgHom k H ((lift M hM).comp (e.symm : H →ₐ[k] SpecialLinearFunctions k n)), by
    ext i j
    have h : e.symm (e (entry k n i j)) = entry k n i j := EquivLike.left_inv e _
    exact (congrArg (lift M hM) h).trans (lift_entry M hM i j)⟩

/-- Change of the ring. -/
theorem pointMatrix_pointsMap (f : R →ₐ[k] S) (g : Points k H R) :
    pointMatrix e (pointsMap k H f g) = (pointMatrix e g).map f :=
  rfl

end HopfAlgebra.SpecialLinearFunctions

end

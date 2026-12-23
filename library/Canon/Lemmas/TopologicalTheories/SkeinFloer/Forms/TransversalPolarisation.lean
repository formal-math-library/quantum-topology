/-
Polarisations transversal to two Lagrangian subspaces.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic

/-!
# Polarisations transversal to two Lagrangian subspaces

In the symplectic space with coordinates `(q, p)` a Lagrangian subspace is the image of a matrix
pair `(Q, P)` with `Pᵀ * Q` symmetric and no common kernel, and the complements of `{p = 0}`
that are Lagrangian are the subspaces `q = -S p` with `S` symmetric. Such a complement is
transversal to the image of `(Q, P)` exactly when `det (Q + S * P) ≠ 0`. There is always one,
and over the complex numbers they form a connected set: so every point of a Lagrangian
intersection has a chart, and the family of charts at a point is connected.

## Main results

* `FarTopology.SkeinFloer.exists_isSymm_det_add_mul_ne_zero`
* `FarTopology.SkeinFloer.isPathConnected_setOf_det_add_mul_ne_zero`
-/

open Matrix

namespace FarTopology.SkeinFloer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A Lagrangian complement transversal to a second Lagrangian subspace exists.** -/
theorem exists_isSymm_det_add_mul_ne_zero {K : Type*} [Field K] {Q P : Matrix n n K}
    (hQP : (Pᵀ * Q).IsSymm) (hker : ∀ v, Q *ᵥ v = 0 → P *ᵥ v = 0 → v = 0) :
    ∃ S : Matrix n n K, S.IsSymm ∧ (Q + S * P).det ≠ 0 := by
  let f := P.mulVecLin
  -- a projection to the range of `P`, coordinates there, and a section
  obtain ⟨E, hE⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let b := Module.finBasis K f.range
  let R : Matrix n n K := LinearMap.toMatrix' (s.comp E)
  let J : Matrix (Fin (Module.finrank K f.range)) n K :=
    LinearMap.toMatrix' (b.equivFun.toLinearMap.comp E)
  have hEf : ∀ v, E (P *ᵥ v) = f.rangeRestrict v := fun v =>
    LinearMap.congr_fun hE (f.rangeRestrict v)
  have hPRP : P * (R * P) = P := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, R, LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply, hEf]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
  have hM : Pᵀ * Q = Qᵀ * P := by
    rw [← hQP.eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨-(Rᵀ * (Pᵀ * Q) * R) + Jᵀ * J, ?_, ?_⟩
  · simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [← hM, Matrix.mul_assoc Rᵀ]
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hkey : Pᵀ * (Q + (-(Rᵀ * (Pᵀ * Q) * R) + Jᵀ * J) * P) = (J * P)ᵀ * (J * P) := by
    have h1 : Pᵀ * Q * (R * P) = Pᵀ * Q := by rw [hM, Matrix.mul_assoc, hPRP]
    have h2 : Pᵀ * Rᵀ * (Pᵀ * Q) = Pᵀ * Q := by
      conv_rhs => rw [← hQP.eq, ← h1]
      rw [Matrix.transpose_mul, hQP.eq, Matrix.transpose_mul]
    calc Pᵀ * (Q + (-(Rᵀ * (Pᵀ * Q) * R) + Jᵀ * J) * P)
        = Pᵀ * Q - Pᵀ * Rᵀ * (Pᵀ * Q) * (R * P) + (J * P)ᵀ * (J * P) := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc, sub_eq_add_neg, add_assoc]
      _ = (J * P)ᵀ * (J * P) := by rw [h2, h1, sub_self, zero_add]
  have hzero : (J * P)ᵀ *ᵥ ((J * P) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hkey, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  have hJ : ∀ w, (J * P) *ᵥ w = b.equivFun (f.rangeRestrict w) := fun w => by
    simp only [← Matrix.mulVec_mulVec, J, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hEf,
      LinearEquiv.coe_coe]
  -- the coordinates of the range are all values of `J * P`
  have hdot : ∀ x, x ⬝ᵥ ((J * P) *ᵥ v) = 0 := by
    intro x
    obtain ⟨w, hw⟩ := f.surjective_rangeRestrict (b.equivFun.symm x)
    have hx : (J * P) *ᵥ w = x := by rw [hJ, hw, LinearEquiv.apply_symm_apply]
    rw [← hx, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hzero,
      zero_dotProduct]
  have hJv : (J * P) *ᵥ v = 0 := dotProduct_eq_zero_iff.1 fun x => by
    rw [dotProduct_comm]
    exact hdot x
  have hPv : P *ᵥ v = 0 := congrArg Subtype.val
    (b.equivFun.map_eq_zero_iff.1 (by rw [← hJ, hJv] : b.equivFun (f.rangeRestrict v) = 0))
  refine hv (hker v ?_ hPv)
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero, add_zero] at hv0
  exact hv0

/-- **The transversal complements form a connected set**: in the space of symmetric matrices the
complement of the zero set of `det (Q + S * P)` is path connected. -/
theorem isPathConnected_setOf_det_add_mul_ne_zero {Q P : Matrix n n ℂ}
    (hQP : (Pᵀ * Q).IsSymm) (hker : ∀ v, Q *ᵥ v = 0 → P *ᵥ v = 0 → v = 0) :
    IsPathConnected {S : Matrix n n ℂ | S.IsSymm ∧ (Q + S * P).det ≠ 0} := by
  obtain ⟨S₀, hS₀⟩ := exists_isSymm_det_add_mul_ne_zero hQP hker
  refine ⟨S₀, hS₀, fun S₁ hS₁ => ?_⟩
  -- the determinant on the complex line through the two points is a polynomial
  let π : Polynomial ℂ :=
    (((Q + S₀ * P).map Polynomial.C : Matrix n n (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ)
      • (((S₁ - S₀) * P).map Polynomial.C : Matrix n n (Polynomial ℂ))).det
  have hπ : ∀ z : ℂ, π.eval z = (Q + (S₀ + z • (S₁ - S₀)) * P).det := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.add_mul, add_assoc, mul_comm z, -Matrix.map_mul]
  have hπ0 : π ≠ 0 := fun h => hS₀.2 (by simpa [h] using (hπ 0).symm)
  have hfin : {z : ℂ | π.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hπ0
  have hconn : IsPathConnected {z : ℂ | π.IsRoot z}ᶜ :=
    hfin.countable.isPathConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex]) 
  have hjoin := (hconn.joinedIn 0 (by simpa [Polynomial.IsRoot, hπ] using hS₀.2)
    1 (by simpa [Polynomial.IsRoot, hπ] using hS₁.2)).map
      (f := fun z : ℂ => S₀ + z • (S₁ - S₀)) (by fun_prop)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hjoin
  refine hjoin.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨hS₀.1.add ((hS₁.1.sub hS₀.1).smul z), by simpa [Polynomial.IsRoot, hπ] using hz⟩

end FarTopology.SkeinFloer

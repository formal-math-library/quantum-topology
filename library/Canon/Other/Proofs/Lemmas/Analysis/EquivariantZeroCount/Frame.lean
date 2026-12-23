import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Sign.Basic

/-!
# Signs of zeros of equivariant maps

A group acts on `ι → ℝ` and on `κ → ℝ` by orthogonal matrices of positive determinant, with orbits
of dimension `card γ`, and `ι` has as many members as `κ` and `γ` together. The differential of an
equivariant map at a zero kills the tangents of the orbit, so these complete it to a square matrix;
the sign of its determinant is the sign of the zero, constant along the orbit. Any other
completion by coordinates positive on the orbit gives the same sign.

## Main definitions

* `Canon.OrbitAction`
* `Canon.OrbitAction.zeroSign`

## Main results

* `Canon.OrbitAction.jacobian_mul_orbit`
* `Canon.OrbitAction.zeroSign_act`
* `Canon.OrbitAction.sign_det_slice`
-/

noncomputable section

open Matrix Set Filter Topology

namespace Canon

/-- The matrix of the differential of a map between coordinate spaces. -/
def jacobianMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (z : ι → ℝ) : Matrix κ ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F z).toLinearMap

theorem jacobianMatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F : (ι → ℝ) → κ → ℝ) (z v : ι → ℝ) : jacobianMatrix F z *ᵥ v = fderiv ℝ F z v :=
  LinearMap.toMatrix'_mulVec _ _

/-- An action of a group `K` by orthogonal matrices of positive determinant on unknowns `ι` and
equations `κ`, with the tangents of its orbits, `ι` having the size of `κ` and `γ` together. -/
structure OrbitAction (K : Type*) [Group K] (ι κ γ : Type*) [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq γ] where
  /-- The action on the unknowns. -/
  act : K →* Matrix ι ι ℝ
  /-- The action on the equations. -/
  actEq : K →* Matrix κ κ ℝ
  /-- The action on the tangents of the orbits. -/
  actOrbit : K →* Matrix γ γ ℝ
  /-- The tangents of the orbit of a point. -/
  orbit : (ι → ℝ) → Matrix ι γ ℝ
  /-- The order of the rows of the completed differential. -/
  frame : κ ⊕ γ ≃ ι
  /-- The action on the unknowns is orthogonal. -/
  act_orth : ∀ k, (act k)ᵀ = act k⁻¹
  /-- The action on the unknowns is positive. -/
  det_act_pos : ∀ k, 0 < (act k).det
  /-- The action on the equations is positive. -/
  det_actEq_pos : ∀ k, 0 < (actEq k).det
  /-- The action on the tangents is positive. -/
  det_actOrbit_pos : ∀ k, 0 < (actOrbit k).det
  /-- The action on the tangents is orthogonal. -/
  actOrbit_orth : ∀ k, (actOrbit k)ᵀ = actOrbit k⁻¹
  /-- The tangents are moved by the action. -/
  orbit_act : ∀ k z, orbit (act k *ᵥ z) * actOrbit k = act k * orbit z
  /-- The tangents are the velocities of curves in the group. -/
  orbit_velocity : ∀ z l, ∃ c : ℝ → K, c 0 = 1 ∧
    HasDerivAt (fun t => act (c t) *ᵥ z) ((orbit z).col l) 0

namespace OrbitAction

variable {K : Type*} [Group K] {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq γ] (A : OrbitAction K ι κ γ)

/-- The map commutes with the action at the points of the set. -/
def Commutes (F : (ι → ℝ) → κ → ℝ) (D : Set (ι → ℝ)) : Prop :=
  ∀ k, ∀ z ∈ D, F (A.act k *ᵥ z) = A.actEq k *ᵥ F z

/-- The differential completed by the tangents of the orbit. -/
def completedMatrix (F : (ι → ℝ) → κ → ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  (fromRows (jacobianMatrix F z) (A.orbit z)ᵀ).submatrix A.frame.symm id

/-- The sign of a zero. -/
def zeroSign (F : (ι → ℝ) → κ → ℝ) (z : ι → ℝ) : ℤ :=
  SignType.sign (A.completedMatrix F z).det

theorem act_mulVec_inv (k : K) (z : ι → ℝ) : A.act k⁻¹ *ᵥ (A.act k *ᵥ z) = z := by
  rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

theorem act_mulVec_act (k l : K) (z : ι → ℝ) :
    A.act k *ᵥ (A.act l *ᵥ z) = A.act (k * l) *ᵥ z := by
  rw [mulVec_mulVec, ← map_mul]

variable {F G : (ι → ℝ) → κ → ℝ} {D : Set (ι → ℝ)}

/-- The differential at a zero kills the tangents of the orbit. -/
theorem jacobian_mul_orbit (hF : A.Commutes F D) {z : ι → ℝ} (hz : z ∈ D) (h0 : F z = 0)
    (hd : DifferentiableAt ℝ F z) : jacobianMatrix F z * A.orbit z = 0 := by
  refine Matrix.ext fun r l => ?_
  obtain ⟨c, hc, hv⟩ := A.orbit_velocity z l
  have hc0 : A.act (c 0) *ᵥ z = z := by rw [hc, map_one, one_mulVec]
  have h1 : HasDerivAt (fun t => F (A.act (c t) *ᵥ z)) (fderiv ℝ F z ((A.orbit z).col l)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (f := fun t => A.act (c t) *ᵥ z)
      (by rw [hc0]; exact hd.hasFDerivAt) hv
  have h2 : (fun t => F (A.act (c t) *ᵥ z)) = fun _ => 0 :=
    funext fun t => by rw [hF _ z hz, h0, mulVec_zero]
  rw [h2] at h1
  have h3 := congrFun ((hasDerivAt_const (0 : ℝ) (0 : κ → ℝ)).unique h1) r
  rw [← jacobianMatrix_mulVec] at h3
  exact h3.symm

/-- The differential at a point of an open invariant set commutes with the action. -/
theorem jacobianMatrix_act (hD : IsOpen D) (hDi : ∀ k, ∀ z ∈ D, A.act k *ᵥ z ∈ D)
    (hF : A.Commutes F D) (hd : DifferentiableOn ℝ F D) (k : K) {z : ι → ℝ} (hz : z ∈ D) :
    jacobianMatrix F (A.act k *ᵥ z) * A.act k = A.actEq k * jacobianMatrix F z := by
  let L : (ι → ℝ) →L[ℝ] ι → ℝ := (A.act k).mulVecLin.toContinuousLinearMap
  let L' : (κ → ℝ) →L[ℝ] κ → ℝ := (A.actEq k).mulVecLin.toContinuousLinearMap
  have hL : HasFDerivAt (fun x => A.act k *ᵥ x) L z := L.hasFDerivAt
  have h1 : HasFDerivAt (fun x => F (A.act k *ᵥ x))
      ((fderiv ℝ F (A.act k *ᵥ z)).comp L) z :=
    ((hd.differentiableAt (hD.mem_nhds (hDi k z hz))).hasFDerivAt).comp z hL
  have h2 : HasFDerivAt (fun x => F (A.act k *ᵥ x)) (L'.comp (fderiv ℝ F z)) z :=
    (L'.hasFDerivAt.comp z (hd.differentiableAt (hD.mem_nhds hz)).hasFDerivAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hD.mem_nhds hz) fun x hx => hF k x hx)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := DFunLike.congr_fun (h1.unique h2) v
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec, jacobianMatrix_mulVec]
  exact this

/-- The completed differential at a moved point. -/
theorem completedMatrix_act (hD : IsOpen D) (hDi : ∀ k, ∀ z ∈ D, A.act k *ᵥ z ∈ D)
    (hF : A.Commutes F D) (hd : DifferentiableOn ℝ F D) (k : K) {z : ι → ℝ} (hz : z ∈ D) :
    A.completedMatrix F (A.act k *ᵥ z) * A.act k =
      (fromBlocks (A.actEq k) 0 0 (A.actOrbit k)).submatrix A.frame.symm A.frame.symm *
        A.completedMatrix F z := by
  have h1 : A.act k⁻¹ * A.act k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : (A.orbit (A.act k *ᵥ z))ᵀ * A.act k = A.actOrbit k * (A.orbit z)ᵀ := by
    have h3 : A.orbit (A.act k *ᵥ z) = A.act k * A.orbit z * A.actOrbit k⁻¹ := by
      rw [← A.orbit_act, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    rw [h3, transpose_mul, transpose_mul, A.actOrbit_orth, inv_inv, A.act_orth, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, Matrix.mul_one]
  have h3 : fromRows (jacobianMatrix F (A.act k *ᵥ z)) (A.orbit (A.act k *ᵥ z))ᵀ * A.act k =
      fromBlocks (A.actEq k) 0 0 (A.actOrbit k) *
        fromRows (jacobianMatrix F z) (A.orbit z)ᵀ := by
    rw [fromRows_mul, A.jacobianMatrix_act hD hDi hF hd k hz, h2, fromBlocks_mul_fromRows]
    simp
  calc A.completedMatrix F (A.act k *ᵥ z) * A.act k
      = (fromRows (jacobianMatrix F (A.act k *ᵥ z)) (A.orbit (A.act k *ᵥ z))ᵀ).submatrix
          A.frame.symm id * (A.act k).submatrix id id := by rw [completedMatrix, submatrix_id_id]
    _ = _ := by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h3,
        submatrix_mul _ _ _ _ _ A.frame.symm.bijective, completedMatrix]

/-- The sign of a zero is constant along its orbit. -/
theorem zeroSign_act (hD : IsOpen D) (hDi : ∀ k, ∀ z ∈ D, A.act k *ᵥ z ∈ D)
    (hF : A.Commutes F D) (hd : DifferentiableOn ℝ F D) (k : K) {z : ι → ℝ} (hz : z ∈ D) :
    A.zeroSign F (A.act k *ᵥ z) = A.zeroSign F z := by
  have h := congrArg (SignType.sign ∘ det) (A.completedMatrix_act hD hDi hF hd k hz)
  simp only [Function.comp_apply, det_mul, sign_mul, det_submatrix_equiv_self,
    det_fromBlocks_zero₂₁, sign_pos (A.det_act_pos k), sign_pos (A.det_actEq_pos k),
    sign_pos (A.det_actOrbit_pos k), mul_one, one_mul] at h
  rw [zeroSign, zeroSign, h]

/-- At points near which two maps agree their completed differentials agree. -/
theorem completedMatrix_congr {z : ι → ℝ} (h : F =ᶠ[𝓝 z] G) :
    A.completedMatrix F z = A.completedMatrix G z := by
  rw [completedMatrix, completedMatrix, jacobianMatrix, jacobianMatrix, h.fderiv_eq]

/-- The coordinates in the range of `e` on `γ` complete the differential with the same sign, up to
the order of the rows, when they are positive on the orbit. -/
theorem sign_det_slice (e : κ ⊕ γ ≃ ι) {J : Matrix κ ι ℝ} {O : Matrix ι γ ℝ} (hJO : J * O = 0)
    (hpos : 0 < (O.submatrix (e ∘ Sum.inr) id).det) :
    SignType.sign ((fromRows J Oᵀ).submatrix id e).det =
      SignType.sign (J.submatrix id (e ∘ Sum.inl)).det := by
  classical
  let Γ : Matrix γ ι ℝ := Matrix.of fun l i => if e (Sum.inr l) = i then 1 else 0
  have hΓO : Γ * O = O.submatrix (e ∘ Sum.inr) id := by
    ext l m; simp [Γ, Matrix.mul_apply]
  let X := (fromRows J Γ).submatrix id e
  let Y := (fromRows J Oᵀ).submatrix id e
  have hX : X.det = (J.submatrix id (e ∘ Sum.inl)).det := by
    have : X = fromBlocks (J.submatrix id (e ∘ Sum.inl)) (J.submatrix id (e ∘ Sum.inr)) 0 1 := by
      ext (r | r) (c | c) <;> simp [X, Γ, Matrix.one_apply]
    rw [this, det_fromBlocks_zero₂₁, det_one, mul_one]
  have hY : ∀ Z : Matrix γ ι ℝ, (fromRows J Z).submatrix id e * Yᵀ =
      fromBlocks (J * Jᵀ) 0 (Z * Jᵀ) (Z * O) := fun Z => by
    rw [show Yᵀ = (fromCols Jᵀ O).submatrix e id by
        simp [Y, transpose_submatrix, transpose_fromRows],
      submatrix_mul_equiv, submatrix_id_id, fromRows_mul_fromCols, hJO]
  have hinj : Function.Injective O.mulVec := fun v w h => by
    have h' : (Γ * O) *ᵥ v = (Γ * O) *ᵥ w := by rw [← mulVec_mulVec, h, mulVec_mulVec]
    exact mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (hΓO ▸ hpos).ne')) h'
  have hgram : 0 < (Oᵀ * O).det := (Matrix.PosDef.conjTranspose_mul_self O hinj).det_pos
  have hOJ : Oᵀ * Jᵀ = 0 := by rw [← transpose_mul, hJO, transpose_zero]
  have eX : X.det * Y.det = (J * Jᵀ).det * (O.submatrix (e ∘ Sum.inr) id).det := by
    rw [← det_transpose Y, ← det_mul, hY Γ, det_fromBlocks_zero₁₂, hΓO]
  have eY : Y.det * Y.det = (J * Jᵀ).det * (Oᵀ * O).det := by
    nth_rw 2 [← det_transpose Y]
    rw [← det_mul, hY Oᵀ, det_fromBlocks_zero₁₂]
  rw [show (fromRows J Oᵀ).submatrix id e = Y from rfl, ← hX]
  by_cases hy : Y.det = 0
  · have hJ : (J * Jᵀ).det = 0 := by
      rw [hy, mul_zero] at eY
      exact (mul_eq_zero.1 eY.symm).resolve_right hgram.ne'
    obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.2 hJ
    have hvJ : v ᵥ* J = 0 := by
      rw [← dotProduct_self_eq_zero]
      nth_rw 2 [← mulVec_transpose]
      rw [dotProduct_mulVec, vecMul_vecMul, hv, zero_dotProduct]
    have hX0 : X.det = 0 := by
      refine exists_vecMul_eq_zero_iff.1 ⟨Sum.elim v 0, fun h => hv0 (funext fun i => ?_), ?_⟩
      · simpa using congrFun h (Sum.inl i)
      · funext c
        have := congrFun hvJ (e c)
        simpa [X, vecMul, dotProduct, Fintype.sum_sum_type] using this
    rw [hy, hX0]
  · have hJ : 0 < (J * Jᵀ).det := by
      have : 0 < (J * Jᵀ).det * (Oᵀ * O).det := eY ▸ mul_self_pos.2 hy
      exact (pos_iff_pos_of_mul_pos this).2 hgram
    have h0 : 0 < X.det * Y.det := by rw [eX]; positivity
    rcases lt_or_gt_of_ne hy with hn | hp
    · rw [sign_neg hn, sign_neg (by nlinarith)]
    · rw [sign_pos hp, sign_pos (by nlinarith)]

end OrbitAction

end Canon

end

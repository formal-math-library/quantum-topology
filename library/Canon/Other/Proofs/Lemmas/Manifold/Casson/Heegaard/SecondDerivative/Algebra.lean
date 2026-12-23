import Canon.Other.Proofs.Lemmas.GroupTheory.HeisenbergRelation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Normalization
import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The block of the first handle in the projection along the kernels of a splitting pair

For a splitting pair with matrix of homology `H` the conjugate by `H` of the projection to the
rows of the second handlebody is a projection. Its block at the first two columns has trace one,
because the relator dies in both free groups, and `1` less it has determinant `twistDet`. So a
normalised symmetric polynomial associated to `det (P - T⁻¹ (P - 1))` has second derivative
`2 * twistDet` at one.

## Main definitions

* `Canon.CassonHeegaard.rightRows`, `Canon.CassonHeegaard.rightProjection`,
  `Canon.CassonHeegaard.handleBlock`

## Main results

* `Canon.CassonHeegaard.IsSplittingPair.trace_handleBlock`
* `Canon.CassonHeegaard.IsSplittingPair.twistDet_eq_det`
* `Canon.CassonHeegaard.IsSplittingPair.secondDerivAtOne_eq`
-/

noncomputable section

open Matrix
open Canon.KnotPolynomial (qSubOneExpansion)
open scoped LaurentPolynomial

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- `1` on the rows of the matrix of homology that belong to the second handlebody, `0` on the
others. -/
def rightRows (g : ℕ) (r : Fin g × Fin 2) : ℤ := if 2 * (r.1 : ℕ) + r.2 < g then 0 else 1

/-- The projection of the homology of the surface along the kernel of the first handlebody's map
onto that of the second's complement. -/
def rightProjection (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℤ :=
  (homologyMatrix wU wV)⁻¹ * Matrix.diagonal (rightRows g) * homologyMatrix wU wV

/-- The block of the projection at the first handle. -/
def handleBlock (hg : 0 < g) (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  (rightProjection wU wV).submatrix (fun k => (⟨0, hg⟩, k)) fun k => (⟨0, hg⟩, k)

/-- The intersection form in the basis `aᵢ, bᵢ`. -/
def handleForm (g : ℕ) : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℤ :=
  Matrix.of fun i j => if i.1 = j.1 then (if i.2 = 0 then (if j.2 = 1 then 1 else 0)
    else if j.2 = 0 then -1 else 0) else 0

/-- The rows of one handlebody are orthogonal when its words kill the relator. -/
private theorem sum_exponentSum_det {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) (k l : Fin g) :
    ∑ i, (exponentSum k (w (i, 0)) * exponentSum l (w (i, 1)) -
      exponentSum k (w (i, 1)) * exponentSum l (w (i, 0))) = 0 := by
  let φ : FreeGroup (Fin g) →* HeisenbergTriple ℤ := FreeGroup.lift fun i =>
    ⟨if i = k then 1 else 0, if i = l then 1 else 0, 0⟩
  have hx : ∀ v, (φ v).x = exponentSum k v ∧ (φ v).y = exponentSum l v := fun v => by
    induction v using FreeGroup.induction_on with
    | C1 => simp [exponentSum]
    | of i => simp [φ, exponentSum_of]
    | inv_of i _ => simp [φ, exponentSum_inv, exponentSum_of]
    | mul u v hu hv => simp [map_mul, exponentSum_mul, hu.1, hu.2, hv.1, hv.2]
  simpa [hx] using HeisenbergTriple.sum_det_eq_zero φ w hw

namespace IsSplittingPair

variable (h : IsSplittingPair wU wV)
include h

private theorem side_orth (r r' : Fin g × Fin 2) (hr : rightRows g r = rightRows g r') :
    (homologyMatrix wU wV * handleForm g * (homologyMatrix wU wV)ᵀ) r r' = 0 := by
  have hsum : ∀ (u v : Fin g × Fin 2 → ℤ), (∑ c, (∑ d, u d * handleForm g d c) * v c) =
      ∑ i, (u (i, 0) * v (i, 1) - u (i, 1) * v (i, 0)) := fun u v => by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, handleForm, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq']
    ring
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum]
  unfold rightRows at hr
  simp only [homologyMatrix, of_apply]
  by_cases h1 : 2 * (r.1 : ℕ) + r.2 < g
  · have h2 : 2 * (r'.1 : ℕ) + r'.2 < g := by
      by_contra h2; simp [h1, h2] at hr
    simp only [h1, h2, ↓reduceDIte]
    exact sum_exponentSum_det h.relator_left _ _
  · have h2 : ¬ 2 * (r'.1 : ℕ) + r'.2 < g := by
      intro h2; simp [h1, h2] at hr
    simp only [h1, h2, ↓reduceDIte]
    exact sum_exponentSum_det h.relator_right _ _

/-- The projection is adjoint to its complement for the intersection form. -/
theorem projection_form : rightProjection wU wV * handleForm g +
    handleForm g * (rightProjection wU wV)ᵀ = handleForm g := by
  set H := homologyMatrix wU wV
  set D := Matrix.diagonal (rightRows g)
  set Q := H * handleForm g * Hᵀ
  have hH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H h.isUnit_det
  have hHt : Hᵀ * (H⁻¹)ᵀ = 1 := by rw [← transpose_mul, hH, transpose_one]
  have hQ : D * Q + Q * D = Q := by
    ext r r'
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
    by_cases he : rightRows g r = rightRows g r'
    · rw [show Q r r' = 0 from side_orth h r r' he]; ring
    · have : rightRows g r + rightRows g r' = 1 := by
        unfold rightRows at he ⊢
        split_ifs at he ⊢ <;> simp at he ⊢
      linear_combination Q r r' * this
  calc rightProjection wU wV * handleForm g + handleForm g * (rightProjection wU wV)ᵀ
      = H⁻¹ * (D * Q + Q * D) * (H⁻¹)ᵀ := by
        simp only [rightProjection, transpose_mul, D, diagonal_transpose, Q, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_assoc]
        congr 1
        · rw [hHt, Matrix.mul_one]
        · rw [← Matrix.mul_assoc H⁻¹ H, hH, Matrix.one_mul]
    _ = handleForm g := by
        rw [hQ]
        simp only [Q, Matrix.mul_assoc]
        rw [hHt, Matrix.mul_one, ← Matrix.mul_assoc, hH, Matrix.one_mul]

/-- The block at the first handle has trace one. -/
theorem trace_handleBlock (hg : 0 < g) : (handleBlock hg wU wV).trace = 1 := by
  have h01 := congrFun (congrFun h.projection_form (⟨0, hg⟩, 0)) (⟨0, hg⟩, 1)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, handleForm, of_apply] at h01
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq] at h01
  rw [trace_fin_two]
  exact h01

/-- The determinant of the homology with the second handlebody blind to the first handle, with
the sign of the pair, is that of `1` less the block. -/
theorem twistDet_eq_det (hg : 0 < g) :
    twistDet wU wV = (1 - handleBlock hg wU wV).det := by
  set H := homologyMatrix wU wV
  set D := Matrix.diagonal (rightRows g)
  let J : Matrix (Fin g × Fin 2) (Fin 2) ℤ := of fun r k => if r = (⟨0, hg⟩, k) then 1 else 0
  have hzero : homologyMatrix wU (fun j => if (j.1 : ℕ) = 0 then 1 else wV j) =
      H - D * H * J * Jᵀ := by
    ext r c
    have hJ : ∀ A : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℤ,
        (A * J * Jᵀ) r c = if (c.1 : ℕ) = 0 then A r c else 0 := fun A => by
      obtain ⟨i, k⟩ := c
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J, of_apply, Prod.mk.injEq, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rcases eq_or_ne (i : ℕ) 0 with hi | hi
      · rw [if_pos hi, Finset.sum_eq_single k]
        · obtain rfl : i = ⟨0, hg⟩ := Fin.ext hi
          simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · rw [if_neg hi]
        exact Finset.sum_eq_zero fun b _ => if_neg fun e => hi (by rw [e.1])
    rw [Matrix.sub_apply, hJ, diagonal_mul]
    simp only [H, homologyMatrix, of_apply, rightRows]
    by_cases h1 : 2 * (r.1 : ℕ) + r.2 < g
    · simp [h1]
    · simp only [h1, ↓reduceDIte, ↓reduceIte, one_mul]
      by_cases hc : (c.1 : ℕ) = 0
      · simp [hc, exponentSum]
      · simp [hc]
  have hHH : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H h.isUnit_det
  have hfac : H - D * H * J * Jᵀ = H * (1 + (-(rightProjection wU wV * J)) * Jᵀ) := by
    have : H * rightProjection wU wV = D * H := by
      rw [rightProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHH, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, this, sub_eq_add_neg]
  have hblock : Jᵀ * (rightProjection wU wV * J) = handleBlock hg wU wV := by
    ext a b
    simp [Matrix.mul_apply, J, handleBlock]
  rw [twistDet, hzero, hfac, det_mul, det_one_add_mul_comm, Matrix.mul_neg, hblock, ← mul_assoc,
    ← sub_eq_add_neg]
  rcases Int.isUnit_iff.1 h.isUnit_det with hd | hd <;> simp [H, hd]

open LaurentPolynomial in
/-- A normalised symmetric polynomial associated to the pencil of the block has second derivative
`2 * twistDet` at one. -/
theorem secondDerivAtOne_eq (hg : 0 < g) {p Δ : ℤ[T;T⁻¹]}
    (hp : Associated p (1 + ((T 1 : ℤ[T;T⁻¹]) - 1) • (handleBlock hg wU wV).map C).det)
    (hΔ : Associated p Δ) (hsym : invert Δ = Δ) (hone : eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = 1) :
    secondDerivAtOne Δ = 2 * twistDet wU wV := by
  rw [secondDerivAtOne_of_associated (hp.symm.trans hΔ) hsym hone, h.twistDet_eq_det hg]
  have htr := h.trace_handleBlock hg
  rw [trace_fin_two] at htr
  set P := handleBlock hg wU wV
  obtain ⟨hT0, hT1, hT2⟩ := coeff_qSubOneExpansion_T 1
  have hC : ∀ a : ℤ, qSubOneExpansion (C a) = PowerSeries.C a := fun a => by
    rw [eq_intCast C a, map_intCast, eq_intCast PowerSeries.C a]
  have hT : qSubOneExpansion (T 1) = 1 + PowerSeries.X := by
    simp [qSubOneExpansion, KnotPolynomial.oneAddX]
  rw [det_fin_two, det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.sub_apply, map_sub, map_add, map_mul, map_one, zero_add, one_ne_zero, zero_ne_one,
    ↓reduceIte, hC, hT, add_sub_cancel_left]
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_C,
    PowerSeries.coeff_X, PowerSeries.coeff_one, -eq_intCast]
  linear_combination (2 - P 0 0 - P 1 1) * htr

end IsSplittingPair

end Canon.CassonHeegaard

end

/-
The involution of the pairs along a vortex line.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Massive
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode

/-!
# The parity of pairs along a vortex line

The pairs `(x, y)` of the components across and along a vortex line have the involution `(-x, y)`.
The symbol of the extended Hessian along the line respects it, the other two symbols change the
sign, and the product of pairs in the extended Hessian respects it.

## Main definitions

* `SeibergWitten.VortexLine.parity`: the involution.
* `SeibergWitten.VortexLine.pairTerm`: the product of pairs in the extended Hessian.
* `SeibergWitten.VortexLine.evenPart`: the part of a pair that the involution fixes.

## Main results

* `SeibergWitten.VortexLine.parity_pairTerm`: the product respects the involution.
* `SeibergWitten.VortexLine.norm_pairTerm_self_sub_le`: the square of a pair is even up to the size
  of the even part of the pair.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

/-- The involution of the pairs `(x, y)` that changes the sign of `x`. -/
def parity : SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (-(imQ ![1, 0, 0] * v.fst * imQ ![1, 0, 0]),
        -(imQ ![1, 0, 0] * v.snd * imQ ![1, 0, 0]))
      map_add' := fun v w => (WithLp.ofLp_injective 2) (Prod.ext
        (by simp [mul_add, add_mul, add_comm]) (by simp [mul_add, add_mul, add_comm]))
      map_smul' := fun c v => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp)) }

/-- The value of the involution. -/
theorem parity_apply (v : SpinorPair) : parity v =
    WithLp.toLp 2 (-(imQ ![1, 0, 0] * v.fst * imQ ![1, 0, 0]),
      -(imQ ![1, 0, 0] * v.snd * imQ ![1, 0, 0])) :=
  rfl

/-- The involution is one. -/
theorem parity_parity (v : SpinorPair) : parity (parity v) = v := by
  have h : imQ ![1, 0, 0] * imQ ![1, 0, 0] = -1 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h1 (p : ℍ[ℝ]) : -(imQ ![1, 0, 0] * -(imQ ![1, 0, 0] * p * imQ ![1, 0, 0]) *
      imQ ![1, 0, 0]) = p := by
    have h2 : imQ ![1, 0, 0] * (imQ ![1, 0, 0] * p * imQ ![1, 0, 0]) * imQ ![1, 0, 0] =
        imQ ![1, 0, 0] * imQ ![1, 0, 0] * p * (imQ ![1, 0, 0] * imQ ![1, 0, 0]) := by
      simp only [mul_assoc]
    rw [mul_neg, neg_mul, neg_neg, h2, h, neg_one_mul, neg_mul_neg, mul_one]
  exact pair_ext (h1 _) (h1 _)

/-- The involution on the components. -/
theorem parity_pairValue (x y : EuclideanSpace ℂ (Fin 2)) :
    parity (pairValue x y) = pairValue (-x) y := by
  exact pair_ext
    (by ext <;> simp [parity_apply, pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK])
    (by ext <;> simp [parity_apply, pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK])

/-- The part of order zero of the extended Hessian at a pair `W` that is linear in `W`, for a vector
field opposite to the first frame field. -/
def pairTerm : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun W v => massTerm (W.snd * imQ ![-1, 0, 0]) v +
        WithLp.toLp 2 (0, W.fst * v.snd * imQ ![-1, 0, 0]))
      (fun W W' v => (WithLp.ofLp_injective 2) (Prod.ext (by simp [massTerm_apply, add_mul])
        (by simp [massTerm_apply, add_mul]; abel)))
      (fun c W v => (WithLp.ofLp_injective 2) (Prod.ext (by simp [massTerm_apply])
        (by simp [massTerm_apply])))
      (fun W v w => (WithLp.ofLp_injective 2) (Prod.ext (by simp [massTerm_apply, add_mul])
        (by simp [massTerm_apply, add_mul, mul_add]; abel)))
      (fun c W v => (WithLp.ofLp_injective 2) (Prod.ext (by simp [massTerm_apply])
        (by simp [massTerm_apply])))))

/-- The value of the product. -/
theorem pairTerm_apply (W v : SpinorPair) : pairTerm W v =
    massTerm (W.snd * imQ ![-1, 0, 0]) v + WithLp.toLp 2 (0, W.fst * v.snd * imQ ![-1, 0, 0]) :=
  rfl

variable {v w W : SpinorPair}

/-- The product is bounded. -/
theorem norm_pairTerm_le (W v : SpinorPair) : ‖pairTerm W v‖ ≤ 2 * ‖W‖ * ‖v‖ := by
  have h0 : ‖imQ ![-1, 0, 0]‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self (imQ ![-1, 0, 0])
    rw [Quaternion.normSq_def'] at h
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h
    nlinarith [norm_nonneg (imQ ![-1, 0, 0])]
  have h1 : ‖massTerm (W.snd * imQ ![-1, 0, 0]) v‖ = ‖W.snd‖ * ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_massTerm_sq, norm_mul, h0, mul_one, mul_pow]
  refine (norm_add_le _ _).trans ?_
  rw [h1, WithLp.norm_toLp_snd, norm_mul, norm_mul, h0, mul_one]
  have h2 := mul_le_mul_of_nonneg_right (WithLp.norm_snd_le _ W) (norm_nonneg v)
  have h3 := mul_le_mul (WithLp.norm_fst_le _ W) (WithLp.norm_snd_le _ v) (norm_nonneg _)
    (norm_nonneg W)
  linarith

/-- The involution is symmetric. -/
theorem inner_parity : ⟪parity v, w⟫ = ⟪v, parity w⟫ := by
  simp only [parity_apply, WithLp.prod_inner_apply, Quaternion.inner_def]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The symbol along the line respects the involution. -/
theorem parity_sliceSymbol_zero : parity (sliceSymbol 0 v) = sliceSymbol 0 (parity v) := by
  obtain ⟨p, q⟩ := v
  simp only [parity_apply, sliceSymbol_apply, sliceClifford_apply]
  exact pair_ext (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])
    (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])

/-- The symbols across the line change the sign under the involution. -/
theorem parity_sliceSymbol (v : SpinorPair) {k : Fin 3} (hk : k ≠ 0) :
    parity (sliceSymbol k v) = -sliceSymbol k (parity v) := by
  obtain ⟨p, q⟩ := v
  simp only [parity_apply, sliceSymbol_apply, sliceClifford_apply]
  have h : k = 1 ∨ k = 2 := by revert hk; fin_cases k <;> simp
  obtain rfl | rfl := h
  · exact pair_ext (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])
      (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])
  · exact pair_ext (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])
      (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])

/-- The components of odd pairs that vanish. -/
theorem components_eq_zero_of_parity (hW : parity W = -W) :
    W.fst.re = 0 ∧ W.fst.imI = 0 ∧ W.snd.re = 0 ∧ W.snd.imI = 0 := by
  have h1 := congrArg WithLp.fst hW
  have h2 := congrArg WithLp.snd hW
  rw [parity_apply] at h1 h2
  have a1 := congrArg QuaternionAlgebra.re h1
  have a2 := congrArg QuaternionAlgebra.imI h1
  have a3 := congrArg QuaternionAlgebra.re h2
  have a4 := congrArg QuaternionAlgebra.imI h2
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at a1 a2 a3 a4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The product respects the involution. -/
theorem parity_pairTerm (W v : SpinorPair) :
    parity (pairTerm W v) = pairTerm (parity W) (parity v) := by
  obtain ⟨p, q⟩ := v
  obtain ⟨p', q'⟩ := W
  simp only [pairTerm_apply, massTerm_apply, parity_apply]
  exact pair_ext (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring)
    (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring)

/-- The product with an odd pair is symmetric. -/
theorem inner_pairTerm (hW : parity W = -W) : ⟪pairTerm W v, w⟫ = ⟪v, pairTerm W w⟫ := by
  obtain ⟨h1, h2, h3, h4⟩ := components_eq_zero_of_parity hW
  obtain ⟨p, q⟩ := v
  obtain ⟨p', q'⟩ := w
  simp only [pairTerm_apply, massTerm_apply, WithLp.prod_inner_apply, Quaternion.inner_def]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h1, h2, h3, h4]
  ring

/-- The product with an odd pair anticommutes with the symbol along the line. -/
theorem sliceSymbol_pairTerm (hW : parity W = -W) :
    sliceSymbol 0 (pairTerm W v) = -pairTerm W (sliceSymbol 0 v) := by
  obtain ⟨h1, h2, h3, h4⟩ := components_eq_zero_of_parity hW
  obtain ⟨p, q⟩ := v
  simp only [pairTerm_apply, massTerm_apply, map_add, sliceSymbol_apply, sliceClifford_apply]
  exact pair_ext (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h3, h4] <;> ring)
    (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h1, h2, h3, h4] <;> ring)

/-- Pairs of different parity are orthogonal. -/
theorem inner_eq_zero_of_parity (hv : parity v = -v) (hw : parity w = w) : ⟪v, w⟫ = 0 := by
  have h := inner_parity (v := v) (w := w)
  rw [hv, hw, inner_neg_left] at h
  linarith

/-- The part of a pair that the involution fixes. -/
def evenPart : SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (1 / 2 : ℝ) • (v + parity v)
      map_add' := fun v w => by rw [map_add]; module
      map_smul' := fun c v => by rw [map_smul, RingHom.id_apply]; module }

/-- The value of the even part. -/
theorem evenPart_apply (v : SpinorPair) : evenPart v = (1 / 2 : ℝ) • (v + parity v) :=
  rfl

/-- The even part is even. -/
theorem parity_evenPart (v : SpinorPair) : parity (evenPart v) = evenPart v := by
  rw [evenPart_apply, map_smul, map_add, parity_parity, add_comm]

/-- An even pair is its even part. -/
theorem evenPart_of_parity (h : parity v = v) : evenPart v = v := by
  rw [evenPart_apply, h]
  module

/-- An odd pair has no even part. -/
theorem evenPart_of_parity_neg (h : parity v = -v) : evenPart v = 0 := by
  rw [evenPart_apply, h, add_neg_cancel, smul_zero]

/-- The rest is odd. -/
theorem parity_sub_evenPart (v : SpinorPair) : parity (v - evenPart v) = -(v - evenPart v) := by
  rw [map_sub, parity_evenPart, evenPart_apply]
  module

/-- The involution keeps the length. -/
theorem norm_parity (v : SpinorPair) : ‖parity v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_parity, parity_parity]

/-- The even part is not longer than the pair. -/
theorem norm_evenPart_le (v : SpinorPair) : ‖evenPart v‖ ≤ ‖v‖ := by
  rw [evenPart_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le v (parity v), norm_parity v]

/-- The odd part is not longer than the pair. -/
theorem norm_sub_evenPart_le (v : SpinorPair) : ‖v - evenPart v‖ ≤ ‖v‖ := by
  have h : v - evenPart v = (1 / 2 : ℝ) • (v - parity v) := by
    rw [evenPart_apply]
    module
  rw [h, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_sub_le v (parity v), norm_parity v]

/-- The projection to the even part is symmetric. -/
theorem inner_evenPart : ⟪evenPart v, w⟫ = ⟪v, evenPart w⟫ := by
  simp only [evenPart_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_parity]

/-- A square of a pair is even up to the size of its even part. -/
theorem norm_pairTerm_self_sub_le (v : SpinorPair) :
    ‖pairTerm v v - evenPart (pairTerm v v)‖ ≤ 4 * (‖v‖ * ‖evenPart v‖) := by
  have h : pairTerm v v - evenPart (pairTerm v v) =
      pairTerm (evenPart v) (v - evenPart v) + pairTerm (v - evenPart v) (evenPart v) := by
    rw [evenPart_apply (pairTerm v v), parity_pairTerm]
    have h1 : parity v = evenPart v - (v - evenPart v) := by
      rw [evenPart_apply]
      module
    have h2 : v = evenPart v + (v - evenPart v) := (add_sub_cancel _ _).symm
    generalize evenPart v = x at h1 h2 ⊢
    generalize v - x = y at h1 h2 ⊢
    rw [h1, h2]
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    module
  rw [h]
  have h1 := norm_pairTerm_le (evenPart v) (v - evenPart v)
  have h2 := norm_pairTerm_le (v - evenPart v) (evenPart v)
  have h3 := mul_le_mul_of_nonneg_left (norm_sub_evenPart_le v) (norm_nonneg (evenPart v))
  linarith [norm_add_le (pairTerm (evenPart v) (v - evenPart v))
    (pairTerm (v - evenPart v) (evenPart v))]

end SeibergWitten.VortexLine

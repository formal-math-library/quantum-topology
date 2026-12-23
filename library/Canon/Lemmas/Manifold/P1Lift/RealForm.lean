/-
Symmetric unitary matrices are oriented real forms of the complex space.
-/
import Canon.Lemmas.Manifold.P1Lift.FrameMaps

/-!
# Symmetric unitary matrices as oriented planes with a map

A symmetric unitary matrix `S` of determinant one is the same as an oriented three-dimensional real
form of `ℂ³`, the space of the vectors `w` that are `S` times their conjugates.  This form, with its
inclusion into `ℂ³`, is an oriented plane with a map, and it depends continuously on `S`.

## Main definitions

* `Manifold.P1Fibre.symmetricUnitary`: the symmetric unitary matrices of determinant one.
* `Manifold.P1Fibre.IsRealFrame`: the positive bases of the real form, as matrices.
* `Manifold.P1Fibre.columnPlane`: the oriented plane of the columns of a matrix.

## Main results

* `Manifold.P1Fibre.exists_realForm`: the map from the symmetric unitary matrices to the space of
  oriented planes with maps.
-/

open Module TopCat

noncomputable section

namespace Manifold.P1Fibre

/-- The symmetric unitary matrices of determinant one. -/
def symmetricUnitary : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {S | S ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ S.transpose = S ∧ S.det = 1}

instance nonempty_symmetricUnitary : Nonempty symmetricUnitary :=
  ⟨⟨1, one_mem _, Matrix.transpose_one, Matrix.det_one⟩⟩

/-- The columns of `W` are a positive basis of the real form of the vectors `w` that are `S` times
their conjugates. -/
structure IsRealFrame (S W : Matrix (Fin 3) (Fin 3) ℂ) : Prop where
  mul_map : S * W.map (starRingEnd ℂ) = W
  mem : W ∈ positiveMatrices

variable {S W W' : Matrix (Fin 3) (Fin 3) ℂ}

/-- The conjugate of a symmetric unitary matrix is its inverse. -/
theorem mul_map_conj (hS : S ∈ symmetricUnitary) : S * S.map (starRingEnd ℂ) = 1 := by
  have h : star S = S.map (starRingEnd ℂ) := by
    conv_rhs => rw [← hS.2.1]
    rfl
  rw [← h]
  exact Matrix.mem_unitaryGroup_iff.1 hS.1

/-- A matrix whose columns are in the real form has a real determinant. -/
theorem exists_det_eq (hS : S ∈ symmetricUnitary) (h : S * W.map (starRingEnd ℂ) = W) :
    ∃ r : ℝ, W.det = r := by
  refine Complex.conj_eq_iff_real.1 ?_
  conv_rhs => rw [← h]
  rw [Matrix.det_mul, hS.2.2, one_mul]
  exact RingHom.map_det _ _

/-- The sum of a matrix and its reflection has its columns in the real form. -/
theorem mul_map_add (hS : S ∈ symmetricUnitary) (V : Matrix (Fin 3) (Fin 3) ℂ) :
    S * (V + S * V.map (starRingEnd ℂ)).map (starRingEnd ℂ) = V + S * V.map (starRingEnd ℂ) := by
  have h : (V + S * V.map (starRingEnd ℂ)).map (starRingEnd ℂ) =
      V.map (starRingEnd ℂ) + S.map (starRingEnd ℂ) * V := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul]
    congr 2
    ext i j
    simp
  rw [h, mul_add, ← mul_assoc, mul_map_conj hS, one_mul, add_comm]

/-- The opposite of a matrix whose columns are in the real form. -/
theorem mul_map_neg (h : S * W.map (starRingEnd ℂ) = W) : S * (-W).map (starRingEnd ℂ) = -W := by
  rw [Matrix.map_neg _ (map_neg _), mul_neg, h]

/-- **The real form has a positive basis.** -/
theorem exists_isRealFrame (hS : S ∈ symmetricUnitary) : ∃ W, IsRealFrame S W := by
  let V : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z => (1 + z * Complex.I) • 1 + (1 - z * Complex.I) • S
  let P : Polynomial ℂ := ((1 + .X * .C Complex.I : Polynomial ℂ) • 1 +
    (1 - .X * .C Complex.I : Polynomial ℂ) • S.map Polynomial.C).det
  have hP : ∀ z, P.eval z = (V z).det := fun z => by
    refine (RingHom.map_det (Polynomial.evalRingHom z) _).trans (congrArg Matrix.det ?_)
    ext i j
    by_cases h : i = j <;> simp [V, h, mul_comm z]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, P.eval (t : ℂ) ≠ 0 := by
    by_contra! h
    have h0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono (Set.range_subset_iff.2 h))
    have h1 := hP (-Complex.I)
    simp only [h0, Polynomial.eval_zero, V, neg_mul, Complex.I_mul_I, neg_neg, sub_self, zero_smul,
      add_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    norm_num at h1
  have hW : S * (V t).map (starRingEnd ℂ) = V t := by
    have h := mul_map_add hS ((1 + (t : ℂ) * Complex.I) • 1)
    have h1 : (1 + (t : ℂ) * Complex.I) • 1 +
        S * ((1 + (t : ℂ) * Complex.I) • 1 : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) =
        V t := by
      have h2 : ((1 + (t : ℂ) * Complex.I) • 1 : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) =
          (1 - (t : ℂ) * Complex.I) • 1 := by
        ext i j
        by_cases h : i = j <;> simp [h, sub_eq_add_neg]
      rw [h2, mul_smul_comm, mul_one]
    rwa [h1] at h
  obtain ⟨r, hr⟩ := exists_det_eq hS hW
  rw [hP, hr] at ht
  rcases (Complex.ofReal_ne_zero.1 ht).lt_or_gt with h | h
  · exact ⟨_, mul_map_neg hW, -r, neg_pos.2 h, by
      rw [Matrix.det_neg, hr, Fintype.card_fin]
      push_cast
      ring⟩
  · exact ⟨_, hW, r, h, hr⟩

/-- Two positive bases differ by a real matrix of positive determinant. -/
theorem IsRealFrame.exists_eq_mul (h : IsRealFrame S W) (h' : IsRealFrame S W') :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ, 0 < g.det ∧ W' = W * g.map (↑) := by
  have hu : IsUnit W.det := isUnit_iff_ne_zero.2 (det_ne_zero h.mem)
  obtain ⟨G, rfl⟩ : ∃ G, W' = W * G :=
    ⟨W⁻¹ * W', (Matrix.mul_nonsing_inv_cancel_left _ _ hu).symm⟩
  have h1 := h'.mul_map
  rw [Matrix.map_mul, ← mul_assoc, h.mul_map] at h1
  have h2 : G.map (starRingEnd ℂ) = G := by
    rw [← Matrix.nonsing_inv_mul_cancel_left W (G.map (starRingEnd ℂ)) hu, h1,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have h3 : (G.map Complex.re).map (↑) = G := by
    ext i j
    exact Complex.conj_eq_iff_re.1 (congrFun (congrFun h2 i) j)
  refine ⟨G.map Complex.re, ?_, by rw [h3]⟩
  obtain ⟨r, hr, hW⟩ := h.mem
  obtain ⟨r', hr', hW'⟩ := h'.mem
  have h4 : (((G.map Complex.re).det : ℝ) : ℂ) = G.det := by
    conv_rhs => rw [← h3]
    exact Complex.ofRealHom.map_det _
  rw [Matrix.det_mul, hW, ← h4, ← Complex.ofReal_mul, Complex.ofReal_inj] at hW'
  exact (pos_iff_pos_of_mul_pos (hW' ▸ hr')).1 hr

/-- The vectors of `ℂ³` as finite sequences of real numbers. -/
def sequenceOf : (Fin 3 → ℂ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  finiteCoordinates 6 ∘ₗ (LinearEquiv.ofFinrankEq (Fin 3 → ℂ) (EuclideanSpace ℝ (Fin 6))
    (by rw [finrank_pi_fintype]; simp)).toLinearMap

theorem sequenceOf_injective : Function.Injective sequenceOf :=
  (finiteCoordinates_injective 6).comp (LinearEquiv.injective _)

/-- The columns of a matrix with a determinant are independent over the real numbers. -/
theorem independent_sequenceOf (hW : W.det ≠ 0) :
    LinearIndependent ℝ fun j => sequenceOf (W.col j) :=
  ((Matrix.linearIndependent_cols_of_det_ne_zero hW).restrict_scalars' ℝ).map_injOn _
    sequenceOf_injective.injOn

/-- The oriented plane of a matrix with its map to `ℂ³`. -/
def columnPlane (W : positiveMatrices) : FramedPlane :=
  framed _ (independent_sequenceOf (det_ne_zero W.2)) W

/-- It depends continuously on the matrix. -/
theorem continuous_columnPlane : Continuous columnPlane :=
  continuous_framed_map sequenceOf (v := fun W : positiveMatrices => W.1.col)
    (continuous_pi fun j => continuous_pi fun i => (continuous_apply_apply i j).comp
      continuous_subtype_val) (fun W => independent_sequenceOf (det_ne_zero W.2)) continuous_id

/-- The images of the columns of the product with a real matrix. -/
theorem sequenceOf_col_mul (W : Matrix (Fin 3) (Fin 3) ℂ) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 3) :
    sequenceOf ((W * g.map (↑) : Matrix (Fin 3) (Fin 3) ℂ).col j) =
      ∑ i, g i j • sequenceOf (W.col i) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Matrix.mul_apply, mul_comm]

/-- All positive bases of the real form give the same oriented plane. -/
theorem IsRealFrame.columnPlane_eq {W W' : positiveMatrices} (h : IsRealFrame S W.1)
    (h' : IsRealFrame S W'.1) : columnPlane W = columnPlane W' := by
  obtain ⟨g, hg, hW⟩ := h.exists_eq_mul h'
  exact framed_eq_framed_iff.2 ⟨g, hg, fun j => by rw [hW, sequenceOf_col_mul], hW⟩

/-- **The oriented real form of a symmetric unitary matrix**, with its inclusion into `ℂ³`. -/
theorem exists_realForm : ∃ i : C(symmetricUnitary, FramedPlane),
    ∀ (S : symmetricUnitary) (W : positiveMatrices), IsRealFrame S W.1 → i S = columnPlane W := by
  choose W hW using fun S : symmetricUnitary => exists_isRealFrame S.2
  have hi : ∀ (S : symmetricUnitary) (W' : positiveMatrices), IsRealFrame S W'.1 →
      columnPlane ⟨W S, (hW S).mem⟩ = columnPlane W' := fun S W' h =>
    (hW S).columnPlane_eq (W := ⟨W S, (hW S).mem⟩) h
  refine ⟨⟨_, continuous_iff_continuousAt.2 fun S => ?_⟩, hi⟩
  let V : symmetricUnitary → Matrix (Fin 3) (Fin 3) ℂ := fun T =>
    W S + T.1 * (W S).map (starRingEnd ℂ)
  have hV : Continuous V := continuous_const.add (continuous_subtype_val.mul continuous_const)
  let O : Set symmetricUnitary := {T | 0 < (V T).det.re}
  have hO : IsOpen O := isOpen_lt continuous_const (Complex.continuous_re.comp hV.matrix_det)
  have hS : S ∈ O := by
    obtain ⟨r, hr, h⟩ := (hW S).mem
    have h1 : V S = (2 : ℂ) • W S := by
      rw [two_smul]
      exact congrArg (W S + ·) (hW S).mul_map
    show 0 < (V S).det.re
    rw [h1, Matrix.det_smul, h, Fintype.card_fin,
      show (2 : ℂ) ^ 3 * r = (8 * r : ℝ) by push_cast; ring, Complex.ofReal_re]
    exact mul_pos (by norm_num) hr
  have hm : ∀ T : O, V T ∈ positiveMatrices := fun T => by
    obtain ⟨r, h⟩ := exists_det_eq T.1.2 (mul_map_add T.1.2 (W S))
    have h1 : 0 < (V T).det.re := T.2
    rw [show (V T).det = r from h, Complex.ofReal_re] at h1
    exact ⟨r, h1, h⟩
  refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hS)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_columnPlane.comp ((hV.comp continuous_subtype_val).subtype_mk hm)).congr
    fun T => (hi T ⟨V T, hm T⟩ ⟨mul_map_add T.1.2 (W S), hm T⟩).symm

end Manifold.P1Fibre

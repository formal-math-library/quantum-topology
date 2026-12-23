/-
The defect of additivity of the frame argument at the real subspace.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Graphs

/-!
# The frame arguments of two graphs and the real subspace

For symmetric `a`, `b` the combination of the frame arguments of the three pairs of subspaces
`graph a`, `graph b`, `ℝⁿ` is `π / 2` times Wall's index.  It has values in multiples of `π / 2`
and depends continuously on `t` for the pair `t b + N`, `t b`, so it may be computed at `t = 0`,
where it is diagonal.
-/

noncomputable section

open Complex
open scoped Matrix ComplexOrder

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- Real changes of the two bases do not change the frame argument. -/
theorem frameArgument_toComplex_mul (R : Matrix (Fin n) (Fin n) ℂ)
    {M M' : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) :
    frameArgument (toComplex M * R * toComplex M') = frameArgument R := by
  have hu : ∀ {N : Matrix (Fin n) (Fin n) ℝ}, N.det ≠ 0 → IsUnit (toComplex N).det := fun {N} h => by
    rw [toComplex, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.2 h).map _
  unfold frameArgument
  rw [Matrix.map_mul, Matrix.map_mul, map_conj_toComplex, map_conj_toComplex, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev]
  have e : (toComplex M')⁻¹ * (R⁻¹ * (toComplex M)⁻¹) *
      (toComplex M * R.map (starRingEnd ℂ) * toComplex M') =
      (toComplex M')⁻¹ * (R⁻¹ * R.map (starRingEnd ℂ)) * toComplex M' := by
    calc _ = (toComplex M')⁻¹ * (R⁻¹ * ((toComplex M)⁻¹ * toComplex M) * R.map (starRingEnd ℂ)) *
          toComplex M' := by noncomm_ring
      _ = _ := by rw [Matrix.nonsing_inv_mul _ (hu hM), mul_one]
  rw [e, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ (hu hM'), one_mul]

/-- The frame argument of a diagonal matrix is the sum over the diagonal. -/
theorem frameArgument_diagonal_eq (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    frameArgument (Matrix.diagonal z) = ∑ i, -(1 / 2 : ℝ) *
      (if (z i)⁻¹ * starRingEnd ℂ (z i) = 1 then 0
        else Complex.arg (-((z i)⁻¹ * starRingEnd ℂ (z i)))) := by
  have hinv : (Matrix.diagonal z)⁻¹ = Matrix.diagonal fun i => (z i)⁻¹ :=
    Matrix.inv_eq_left_inv (by simp [hz])
  unfold frameArgument
  rw [hinv, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal,
    Matrix.charpoly_diagonal]
  have hroots : (∏ i, (Polynomial.X - Polynomial.C ((z i)⁻¹ * starRingEnd ℂ (z i)))).roots =
      Finset.univ.val.map fun i => (z i)⁻¹ * starRingEnd ℂ (z i) := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i => (z i)⁻¹ * starRingEnd ℂ (z i)), Multiset.map_map]
    rfl
  rw [hroots, Multiset.map_map, ← Finset.mul_sum]
  rfl

/-- The failure of additivity of the frame argument over the graphs of `a`, `b` and `ℝⁿ`. -/
def defect (a b : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frameArgument (pairRatio a b) - frameArgument (shift a)⁻¹ + frameArgument (shift b)⁻¹

/-- For `R = (S + i)⁻¹` the eigenvalues of `R⁻¹ R̄` have norm one. -/
theorem norm_root_inv_shift {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    ∀ z ∈ (conjRatio (shift S)⁻¹).charpoly.roots, ‖z‖ = 1 := by
  simpa only [one_mul] using norm_root_ratio (det_shift_ne_zero hS)
    (Q := (1 : Matrix (Fin n) (Fin n) ℂ)) (by simp) (hasRealGram_shift hS) hasRealGram_one

/-- The defect is a multiple of `π / 2`. -/
theorem exists_defect_eq {a b : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm) (hb : b.IsSymm) :
    ∃ k : ℤ, defect a b = k * (Real.pi / 2) := by
  have hA := det_shift_ne_zero ha
  have hB := det_shift_ne_zero hb
  have h : Complex.exp (4 * (defect a b : ℂ) * I) = 1 := by
    rw [defect, Complex.ofReal_add, Complex.ofReal_sub,
      show 4 * ((frameArgument (pairRatio a b) : ℂ) - (frameArgument (shift a)⁻¹ : ℂ) +
        (frameArgument (shift b)⁻¹ : ℂ)) * I = 4 * (frameArgument (pairRatio a b) : ℂ) * I +
        -(4 * (frameArgument (shift a)⁻¹ : ℂ) * I) + 4 * (frameArgument (shift b)⁻¹ : ℂ) * I by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      exp_four_frameArgument (R := pairRatio a b)
        (norm_root_ratio hA hB (hasRealGram_shift ha) (hasRealGram_shift hb)),
      exp_four_frameArgument (R := (shift a)⁻¹) (norm_root_inv_shift ha),
      exp_four_frameArgument (R := (shift b)⁻¹) (norm_root_inv_shift hb)]
    simp only [pairRatio, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_mul,
      map_inv₀]
    have h1 : starRingEnd ℂ (shift a).det ≠ 0 := (_root_.map_ne_zero _).2 hA
    have h2 : starRingEnd ℂ (shift b).det ≠ 0 := (_root_.map_ne_zero _).2 hB
    field_simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  linarith

/-- A real continuous function with values in the multiples of a non-zero number is constant. -/
theorem eq_of_continuous_of_forall_exists_int {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ x, ∃ k : ℤ, f x = k * c) (x y : ℝ) : f x = f y := by
  obtain ⟨k, hk⟩ := h x
  obtain ⟨l, hl⟩ := h y
  have main : ∀ {u v : ℝ} {k l : ℤ}, f u = k * c → f v = l * c → k < l → False := by
    intro u v k l hu hv hkl
    have hmem : ((k : ℝ) + 1 / 2) ∈ Set.range fun t => f t / c :=
      intermediate_value_univ u v (hf.div_const c) (by
        show (k : ℝ) + 1 / 2 ∈ Set.Icc (f u / c) (f v / c)
        rw [hu, hv, mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc]
        have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
        constructor <;> linarith)
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨m, hm⟩ := h t
    simp only [hm, mul_div_cancel_right₀ _ hc] at ht
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 := Int.cast_injective h2
    omega
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · exact (main hk hl hlt).elim
  · rw [hk, hl]
  · exact (main hl hk hgt).elim

/-- The matrices `S + i` depend continuously on `S`. -/
theorem continuous_shift {X : Type*} [TopologicalSpace X] {S : X → Matrix (Fin n) (Fin n) ℝ}
    (hS : Continuous S) : Continuous fun x => shift (S x) := by
  refine Continuous.add (continuous_pi fun i => continuous_pi fun j => ?_) continuous_const
  exact Complex.continuous_ofReal.comp
    ((continuous_apply j).comp ((continuous_apply i).comp hS))

/-- The defect depends only on the difference of the two matrices. -/
theorem defect_add_eq {N b : Matrix (Fin n) (Fin n) ℝ} (hN : N.IsSymm) (hb : b.IsSymm) :
    defect (b + N) b = defect N 0 := by
  have hbt : ∀ t : ℝ, (t • b).IsSymm := fun t => hb.smul t
  have hat : ∀ t : ℝ, (t • b + N).IsSymm := fun t => (hbt t).add hN
  have cb : Continuous fun t : ℝ => t • b := continuous_id.smul continuous_const
  have ca : Continuous fun t : ℝ => t • b + N := cb.add continuous_const
  have c1 : Continuous fun t : ℝ => frameArgument (pairRatio (t • b + N) (t • b)) :=
    continuous_frameArgument_ratio (continuous_shift ca) (continuous_shift cb)
      (fun t => det_shift_ne_zero (hat t)) (fun t => det_shift_ne_zero (hbt t))
      (fun t => hasRealGram_shift (hat t)) (fun t => hasRealGram_shift (hbt t)) (C := N)
      fun t => by rw [crossMatrix_shift (hat t), add_sub_cancel_left]
  have c2 : ∀ {S : ℝ → Matrix (Fin n) (Fin n) ℝ}, Continuous S → (∀ t, (S t).IsSymm) →
      Continuous fun t : ℝ => frameArgument (shift (S t))⁻¹ := fun {S} hS hsym => by
    simpa only [one_mul] using continuous_frameArgument_ratio (continuous_shift hS)
      (continuous_const (y := (1 : Matrix (Fin n) (Fin n) ℂ)))
      (fun t => det_shift_ne_zero (hsym t)) (fun _ => by simp)
      (fun t => hasRealGram_shift (hsym t)) (fun _ => hasRealGram_one)
      fun t => crossMatrix_shift_one (hsym t)
  have h := eq_of_continuous_of_forall_exists_int
    (f := fun t : ℝ => defect (t • b + N) (t • b)) ((c1.sub (c2 ca hat)).add (c2 cb hbt))
    (div_ne_zero Real.pi_ne_zero two_ne_zero) (fun t => exists_defect_eq (hat t) (hbt t)) 1 0
  simpa using h

/-- The shift of an orthogonally conjugate matrix. -/
theorem shift_conjugate {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    shift (Oᵀ * S * O) = toComplex Oᵀ * shift S * toComplex O := by
  have h : toComplex Oᵀ * toComplex O = 1 := by
    rw [toComplex, toComplex, ← map_mul, hO, map_one]
  rw [shift, shift, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h]
  simp only [toComplex, map_mul]

/-- The contribution of one diagonal entry to the defect. -/
theorem defect_entry (x : ℝ) :
    -(1 / 2 : ℝ) * (if (I * ((x : ℂ) + I)⁻¹)⁻¹ * starRingEnd ℂ (I * ((x : ℂ) + I)⁻¹) = 1 then 0
        else Complex.arg (-((I * ((x : ℂ) + I)⁻¹)⁻¹ * starRingEnd ℂ (I * ((x : ℂ) + I)⁻¹)))) -
      -(1 / 2 : ℝ) * (if (((x : ℂ) + I)⁻¹)⁻¹ * starRingEnd ℂ (((x : ℂ) + I)⁻¹) = 1 then 0
        else Complex.arg (-((((x : ℂ) + I)⁻¹)⁻¹ * starRingEnd ℂ (((x : ℂ) + I)⁻¹)))) =
      -(Real.pi / 2) * ((SignType.sign x : ℤ) : ℝ) := by
  have hp : (x : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hm : (x : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  set u : ℂ := ((x : ℂ) + I) / ((x : ℂ) - I) with hu
  have e1 : (I * ((x : ℂ) + I)⁻¹)⁻¹ * starRingEnd ℂ (I * ((x : ℂ) + I)⁻¹) = -u := by
    rw [map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I, ← sub_eq_add_neg, hu]
    field_simp
  have e2 : (((x : ℂ) + I)⁻¹)⁻¹ * starRingEnd ℂ (((x : ℂ) + I)⁻¹) = u := by
    rw [map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I, ← sub_eq_add_neg, inv_inv, hu,
      div_eq_mul_inv]
  rw [e1, e2]
  have him : u.im = 2 * x / (x ^ 2 + 1) := by
    rw [hu, Complex.div_im]
    simp [Complex.normSq_apply]
    ring
  have hne : x ≠ 0 → -u ≠ 1 ∧ u ≠ 1 := by
    intro hx
    have : u.im ≠ 0 := by
      rw [him]
      exact div_ne_zero (mul_ne_zero two_ne_zero hx) (by positivity)
    exact ⟨fun h => this (by simpa using congrArg Complex.im h),
      fun h => this (by simpa using congrArg Complex.im h)⟩
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨h1, h2⟩ := hne h.ne
    have : u.im < 0 := by
      rw [him]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [if_neg h1, if_neg h2, neg_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg this, sign_neg h]
    simp
    ring
  · subst h
    have : u = -1 := by simp [hu, Complex.I_ne_zero]
    rw [this, neg_neg, if_pos rfl, if_neg (by norm_num)]
    simp
  · obtain ⟨h1, h2⟩ := hne h.ne'
    have : 0 < u.im := by
      rw [him]
      positivity
    rw [if_neg h1, if_neg h2, neg_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos this, sign_pos h]
    simp
    ring

/-- The defect of a diagonal matrix and zero. -/
theorem defect_diagonal (d : Fin n → ℝ) :
    defect (Matrix.diagonal d) 0 = -(Real.pi / 2) * ∑ i, ((SignType.sign (d i) : ℤ) : ℝ) := by
  have e0 : shift (0 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun _ => I := by
    rw [shift, toComplex, map_zero, zero_add, Matrix.smul_one_eq_diagonal]
  have ed : shift (Matrix.diagonal d) = Matrix.diagonal fun i => (d i : ℂ) + I := by
    rw [shift, toComplex, Matrix.smul_one_eq_diagonal, RingHom.mapMatrix_apply,
      Matrix.diagonal_map (map_zero _), Matrix.diagonal_add]
    rfl
  have hne : ∀ i, (d i : ℂ) + I ≠ 0 := fun i h => by simpa using congrArg Complex.im h
  have ei : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      (Matrix.diagonal z)⁻¹ = Matrix.diagonal fun i => (z i)⁻¹ :=
    fun z hz => Matrix.inv_eq_left_inv (by simp [hz])
  rw [defect, pairRatio, e0, ed, ei _ hne, ei _ fun _ => Complex.I_ne_zero,
    Matrix.diagonal_mul_diagonal,
    frameArgument_diagonal_eq _ fun i => mul_ne_zero Complex.I_ne_zero (inv_ne_zero (hne i)),
    frameArgument_diagonal_eq _ fun i => inv_ne_zero (hne i),
    frameArgument_diagonal_eq _ fun _ => inv_ne_zero Complex.I_ne_zero, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  have hI : (I⁻¹ : ℂ)⁻¹ * starRingEnd ℂ I⁻¹ = -1 := by simp
  simp only [hI, defect_entry]
  norm_num

/-- **The defect is Wall's index of the graphs and the real subspace**, times `π / 2`. -/
theorem defect_eq_wallTripleIndex {a b : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm)
    (hb : b.IsSymm)
    (hA : ∀ x ∈ frameSpan (shift a), ∀ y ∈ frameSpan (shift a), imForm n x y = 0)
    (hB : ∀ x ∈ frameSpan (shift b), ∀ y ∈ frameSpan (shift b), imForm n x y = 0)
    (hD : ∀ x ∈ frameSpan (1 : Matrix (Fin n) (Fin n) ℂ),
      ∀ y ∈ frameSpan (1 : Matrix (Fin n) (Fin n) ℂ), imForm n x y = 0) :
    defect a b = Real.pi / 2 *
      (LinearMap.BilinForm.wallTripleIndex (imForm n) hA hB hD : ℝ) := by
  obtain ⟨O, d, hO, hO', hd⟩ := exists_orthogonal_diagonal (ha.sub hb)
  rw [wallTripleIndex_graphs ha hO hO' hd]
  have hdet : O.det ≠ 0 := fun h => by simpa [h] using congrArg Matrix.det hO
  have hdetT : Oᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hA1 : toComplex Oᵀ * toComplex O = 1 := by
    rw [toComplex, toComplex, ← map_mul, hO', map_one]
  have hA2 : toComplex O * toComplex Oᵀ = 1 := by
    rw [toComplex, toComplex, ← map_mul, hO, map_one]
  have hinv : ∀ S : Matrix (Fin n) (Fin n) ℝ,
      (shift (Oᵀ * S * O))⁻¹ = toComplex Oᵀ * (shift S)⁻¹ * toComplex O := fun S => by
    rw [shift_conjugate hO', Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hA1,
      Matrix.inv_eq_left_inv hA2, mul_assoc]
  have hconj : defect (Oᵀ * Matrix.diagonal d * O) 0 = defect (Matrix.diagonal d) 0 := by
    have z : (0 : Matrix (Fin n) (Fin n) ℝ) = Oᵀ * 0 * O := by simp
    conv_lhs => rw [z]
    unfold defect pairRatio
    rw [hinv, hinv, frameArgument_toComplex_mul _ hdetT hdet,
      frameArgument_toComplex_mul _ hdetT hdet, shift_conjugate hO',
      show toComplex Oᵀ * shift 0 * toComplex O * (toComplex Oᵀ * (shift (Matrix.diagonal d))⁻¹ *
          toComplex O) = toComplex Oᵀ * (shift 0 * (toComplex O * toComplex Oᵀ) *
          (shift (Matrix.diagonal d))⁻¹) * toComplex O by noncomm_ring,
      hA2, mul_one, frameArgument_toComplex_mul _ hdetT hdet]
  have h := defect_add_eq (N := a - b) (ha.sub hb) hb
  rw [add_sub_cancel] at h
  rw [h, hd, hconj, defect_diagonal, Int.cast_neg, Int.cast_sum]
  ring

end FarTopology.ConformalBlocks.FrameCocycle

import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-!
# Unital contractions preserve adjoints

A linear map between algebras of operators that preserves the unit and does not increase norms
commutes with the adjoint: for a self-adjoint `a` the numbers `⟪f a v, v⟫` are real, because
`‖a + t i‖ ^ 2 ≤ ‖a‖ ^ 2 + t ^ 2` for all real `t`.
-/

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An operator is self-adjoint if its sums with imaginary numbers have small norm. -/
theorem isSelfAdjoint_of_norm_add_sq_le {T : K →L[ℂ] K} {C : ℝ}
    (h : ∀ t : ℝ, ‖T + ((t : ℂ) * Complex.I) • (1 : K →L[ℂ] K)‖ ^ 2 ≤ C + t ^ 2) :
    IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [Complex.conj_eq_iff_im]
  by_contra hb
  set b : ℝ := (inner ℂ (T v) v).im with hbdef
  have hb0 : b ≠ 0 := hb
  set n : ℝ := ‖v‖ ^ 2 with hn
  have key (t : ℝ) : (b - t * n) ^ 2 ≤ (C + t ^ 2) * n ^ 2 := by
    have h1 : inner ℂ ((T + ((t : ℂ) * Complex.I) • (1 : K →L[ℂ] K)) v) v =
        inner ℂ (T v) v - ((t * n : ℝ) : ℂ) * Complex.I := by
      simp [inner_add_left, inner_smul_left, hn]
      ring
    have h2 : |b - t * n| ≤ ‖T + ((t : ℂ) * Complex.I) • (1 : K →L[ℂ] K)‖ * n := by
      refine le_trans ?_ ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans_eq
          (by rw [hn, pow_two, mul_assoc])))
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      rw [h1]
      simp [hbdef]
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (h t) (by positivity)
  have hn0 : n ≠ 0 := fun h0 => by
    have h1 := key 0
    rw [h0] at h1
    have h2 : 0 < b ^ 2 := by positivity
    nlinarith
  have h1 := key (-(C * n ^ 2 + 1) / (2 * b * n))
  have h2 : 2 * b * (-(C * n ^ 2 + 1) / (2 * b * n)) * n = -(C * n ^ 2 + 1) := by field_simp
  nlinarith [sq_nonneg b]

/-- The norm of a self-adjoint operator plus an imaginary number. -/
theorem norm_add_sq_le {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (t : ℝ) :
    ‖a + ((t : ℂ) * Complex.I) • (1 : H →L[ℂ] H)‖ ^ 2 ≤ ‖a‖ ^ 2 + t ^ 2 := by
  have h : star (a + ((t : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) *
      (a + ((t : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) = a * a + ((t ^ 2 : ℝ) : ℂ) • 1 := by
    rw [star_add, star_smul, star_one, ha.star_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul]
    have e : (t : ℂ) * Complex.I * star ((t : ℂ) * Complex.I) = ((t ^ 2 : ℝ) : ℂ) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
    have e' : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
      simp
    rw [← e, e']
    module
  rw [pow_two, ← CStarRing.norm_star_mul_self, h]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans_eq (pow_two _).symm) ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans_eq
    (mul_one _)

/-- **A unital linear map that does not increase norms commutes with the adjoint.** -/
theorem map_star_of_norm_le {M : VonNeumannAlgebra H} (f : M.toStarSubalgebra →ₗ[ℂ] (K →L[ℂ] K))
    (h1 : f 1 = 1) (hf : ∀ x, ‖f x‖ ≤ ‖(x : H →L[ℂ] H)‖) (x : M.toStarSubalgebra) :
    f (star x) = star (f x) := by
  have key (a : M.toStarSubalgebra) (ha : IsSelfAdjoint (a : H →L[ℂ] H)) :
      IsSelfAdjoint (f a) :=
    isSelfAdjoint_of_norm_add_sq_le (C := ‖(a : H →L[ℂ] H)‖ ^ 2) fun t => by
      have e : f (a + ((t : ℂ) * Complex.I) • 1) = f a + ((t : ℂ) * Complex.I) • 1 :=
        (f.map_add _ _).trans (congrArg _ ((f.map_smul _ _).trans (congrArg _ h1)))
      exact e ▸ (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2).trans (norm_add_sq_le ha t)
  have h2 : star (f x + f (star x)) = f x + f (star x) := by
    have h := key (x + star x) (IsSelfAdjoint.add_star_self (x : H →L[ℂ] H))
    rwa [f.map_add] at h
  have h3 : star (f x) - star (f (star x)) = f (star x) - f x := by
    have h := (key (Complex.I • (x - star x)) <| by
      show star (Complex.I • ((x : H →L[ℂ] H) - star (x : H →L[ℂ] H))) = _
      rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
        neg_sub]
      rfl).star_eq
    rw [f.map_smul, f.map_sub, star_smul, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      star_sub, neg_sub] at h
    rw [← neg_sub, smul_right_injective _ Complex.I_ne_zero h, neg_sub]
  rw [star_add] at h2
  refine smul_right_injective (K →L[ℂ] K) (two_ne_zero (α := ℂ)) ?_
  show (2 : ℂ) • f (star x) = (2 : ℂ) • star (f x)
  rw [two_smul, two_smul]
  calc f (star x) + f (star x) = (f x + f (star x)) + (f (star x) - f x) := by abel
    _ = (star (f x) + star (f (star x))) + (star (f x) - star (f (star x))) := by rw [h2, h3]
    _ = star (f x) + star (f x) := by abel

end VonNeumannAlgebra

end

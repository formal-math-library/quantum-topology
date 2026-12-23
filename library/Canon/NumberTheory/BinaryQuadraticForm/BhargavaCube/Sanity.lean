import Canon.NumberTheory.BinaryQuadraticForm.BhargavaCube

open Matrix
open scoped MatrixGroups

namespace IntegerCube

/-- The coefficients of the integral form `[p, q, r]` are `p`, `q`, `r`. -/
theorem binaryForm_coeffs (p q r : ℤ) :
    (BinaryQuadraticForm.mk p q r).coeffA = p ∧ (BinaryQuadraticForm.mk p q r).coeffB = q ∧
      (BinaryQuadraticForm.mk p q r).coeffC = r := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [BinaryQuadraticForm.coeffA, BinaryQuadraticForm.coeffB, BinaryQuadraticForm.coeffC,
      QuadraticMap.polar]
  ring

/-- The discriminant of the integral form `[p, q, r]` is `q² - 4pr`. -/
theorem binaryForm_discr (p q r : ℤ) :
    (BinaryQuadraticForm.mk p q r).discr = q ^ 2 - 4 * p * r := by
  obtain ⟨hp, hq, hr⟩ := binaryForm_coeffs p q r
  rw [BinaryQuadraticForm.discr, hp, hq, hr, discrim]

/-- Agreement with the source: the slicings of `(a, b, c, d, e, f, g, h)` are Bhargava's
`M₁ = (a b; c d)`, `N₁ = (e f; g h)`, `M₂ = (a c; e g)`, `N₂ = (b d; f h)`, `M₃ = (a e; b f)`,
`N₃ = (c g; d h)`. -/
theorem slice_mk (a b c d e f g h : ℤ) :
    (mk a b c d e f g h).slice 0 0 = Matrix.of ![![a, b], ![c, d]] ∧
    (mk a b c d e f g h).slice 0 1 = Matrix.of ![![e, f], ![g, h]] ∧
    (mk a b c d e f g h).slice 1 0 = Matrix.of ![![a, c], ![e, g]] ∧
    (mk a b c d e f g h).slice 1 1 = Matrix.of ![![b, d], ![f, h]] ∧
    (mk a b c d e f g h).slice 2 0 = Matrix.of ![![a, e], ![b, f]] ∧
    (mk a b c d e f g h).slice 2 1 = Matrix.of ![![c, g], ![d, h]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext r s <;> fin_cases r <;> fin_cases s <;> rfl

/-- Characterisation: `Q_n(x, y) = -Det(x M_n - y N_n)` for every cube, slicing and `(x, y)`. -/
theorem form_apply (A : IntegerCube) (n : Fin 3) (x y : ℤ) :
    A.form n ![x, y] = -(x • A.slice n 0 - y • A.slice n 1).det := by
  simp only [form, BinaryQuadraticForm.mk_apply, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The three forms of `(a, b, c, d, e, f, g, h)` in coordinates,
`Q₁ = (bc - ad) x² + (ah + de - bg - cf) xy + (fg - eh) y²` and its analogues. -/
theorem forms_mk (a b c d e f g h : ℤ) :
    (mk a b c d e f g h).form 0 =
      BinaryQuadraticForm.mk (b * c - a * d) (a * h + d * e - b * g - c * f) (f * g - e * h) ∧
    (mk a b c d e f g h).form 1 =
      BinaryQuadraticForm.mk (c * e - a * g) (a * h + b * g - c * f - d * e) (d * f - b * h) ∧
    (mk a b c d e f g h).form 2 =
      BinaryQuadraticForm.mk (b * e - a * f) (a * h + c * f - d * e - b * g) (d * g - c * h) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine QuadraticMap.ext fun v => ?_ <;>
    simp only [form, slice, mk, BinaryQuadraticForm.mk_apply, Matrix.det_fin_two, Matrix.sub_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Characterisation: `disc(A)` is the source's quartic
`a²h² + b²g² + c²f² + d²e² - 2(abgh + cdef + acfh + bdeg + aedh + bfcg) + 4(adfg + bceh)`. -/
theorem discr_mk (a b c d e f g h : ℤ) :
    (mk a b c d e f g h).discr = a ^ 2 * h ^ 2 + b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2
      - 2 * (a * b * g * h + c * d * e * f + a * c * f * h + b * d * e * g + a * e * d * h
        + b * f * c * g) + 4 * (a * d * f * g + b * c * e * h) := by
  rw [discr, (forms_mk a b c d e f g h).1, binaryForm_discr]
  ring

/-- Characterisation: `Disc(Q₁) = Disc(Q₂) = Disc(Q₃) = disc(A)` for every cube. -/
theorem discr_form (A : IntegerCube) (n : Fin 3) : (A.form n).discr = A.discr := by
  have hA : A = mk (A 0 0 0) (A 0 1 0) (A 0 0 1) (A 0 1 1) (A 1 0 0) (A 1 1 0) (A 1 0 1)
      (A 1 1 1) := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have key : ∀ a b c d e f g h : ℤ,
      ((mk a b c d e f g h).form 1).discr = (mk a b c d e f g h).discr ∧
        ((mk a b c d e f g h).form 2).discr = (mk a b c d e f g h).discr := by
    intro a b c d e f g h
    obtain ⟨h0, h1, h2⟩ := forms_mk a b c d e f g h
    simp only [discr, h0, h1, h2, binaryForm_discr]
    constructor <;> ring
  rw [hA]
  fin_cases n
  · rfl
  · exact (key _ _ _ _ _ _ _ _).1
  · exact (key _ _ _ _ _ _ _ _).2

/-- Test (§2.2): the identity cube `A_{id,-4} = (0, 1, 1, 0, 1, 0, 0, -1)` has all three forms
equal to `x² + y²` and discriminant `-4`. -/
theorem forms_disc_idCube_neg_four :
    (∀ n, (mk 0 1 1 0 1 0 0 (-1)).form n = BinaryQuadraticForm.mk 1 0 1) ∧
      (mk 0 1 1 0 1 0 0 (-1)).discr = -4 := by
  obtain ⟨h0, h1, h2⟩ := forms_mk 0 1 1 0 1 0 0 (-1)
  refine ⟨fun n => ?_, by rw [discr_mk]; norm_num⟩
  fin_cases n
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)

/-- Instances and non-instances: `A_{id,-4}` and `A_{id,5} = (0, 1, 1, 1, 1, 1, 1, 2)`
(discriminant `5 > 0`) are nondegenerate; the nonzero decomposable cube `v₁ ⊗ v₁ ⊗ v₁` and the
zero cube are not. -/
theorem isNondegenerate_examples :
    (mk 0 1 1 0 1 0 0 (-1)).IsNondegenerate ∧ (mk 0 1 1 1 1 1 1 2).discr = 5 ∧
      (mk 0 1 1 1 1 1 1 2).IsNondegenerate ∧ ¬ (mk 1 0 0 0 0 0 0 0).IsNondegenerate ∧
      ¬ (0 : IntegerCube).IsNondegenerate := by
  have h0 : (0 : IntegerCube) = mk 0 0 0 0 0 0 0 0 := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [IsNondegenerate, h0, discr_mk] <;> norm_num

/-- Agreement with the source: `(r s; t u)` in the `n`-th factor of `Γ` replaces the `n`-th
slicing `(M_n, N_n)` by `(r M_n + s N_n, t M_n + u N_n)`. -/
theorem slice_smul (γ : SL(2, ℤ)) (A : IntegerCube) (t : Fin 2) :
    (((γ, 1, 1) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) • A).slice 0 t =
      γ t 0 • A.slice 0 0 + γ t 1 • A.slice 0 1 ∧
    (((1, γ, 1) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) • A).slice 1 t =
      γ t 0 • A.slice 1 0 + γ t 1 • A.slice 1 1 ∧
    (((1, 1, γ) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) • A).slice 2 t =
      γ t 0 • A.slice 2 0 + γ t 1 • A.slice 2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext r s <;> fin_cases r <;> fin_cases s <;> fin_cases t <;>
    simp only [slice, smul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, SpecialLinearGroup.coe_one, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add, one_mul, zero_mul]

/-- `Q₁` of `(1, 2, 3, 5, 7, 11, 13, 17)` is unchanged by `(1, T, S) ∈ Γ` (the last two
factors only do row and column operations on `M₁, N₁`), while `(T, 1, 1)` changes it; the
discriminant is unchanged by `(T, S, T)`. -/
theorem form_smul_examples :
    (((1, ModularGroup.T, ModularGroup.S) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) •
        mk 1 2 3 5 7 11 13 17).form 0 =
        (mk 1 2 3 5 7 11 13 17).form 0 ∧
      (((ModularGroup.T, 1, 1) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) • mk 1 2 3 5 7 11 13 17).form 0 ≠
        (mk 1 2 3 5 7 11 13 17).form 0 ∧
      (((ModularGroup.T, ModularGroup.S, ModularGroup.T) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) •
        mk 1 2 3 5 7 11 13 17).discr =
        (mk 1 2 3 5 7 11 13 17).discr := by
  have h1 : ((1, ModularGroup.T, ModularGroup.S) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) •
      mk 1 2 3 5 7 11 13 17 =
      mk (-8) (-5) 3 2 (-30) (-17) 18 11 := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [smul_apply, Fin.sum_univ_two] <;>
      simp [mk]
  have h2 : ((ModularGroup.T, 1, 1) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) • mk 1 2 3 5 7 11 13 17 =
      mk 8 13 16 22 7 11 13 17 := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [smul_apply, Fin.sum_univ_two] <;>
      simp [mk]
  have h3 : ((ModularGroup.T, ModularGroup.S, ModularGroup.T) : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) •
      mk 1 2 3 5 7 11 13 17 =
      mk (-35) 24 (-22) 16 (-28) 20 (-17) 13 := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [smul_apply, Fin.sum_univ_two] <;>
      simp [mk]
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [h1, (forms_mk _ _ _ _ _ _ _ _).1, (forms_mk _ _ _ _ _ _ _ _).1]
    norm_num
  · rw [h2, (forms_mk _ _ _ _ _ _ _ _).1, (forms_mk _ _ _ _ _ _ _ _).1] at h
    have h' := congrArg BinaryQuadraticForm.coeffA h
    rw [(binaryForm_coeffs _ _ _).1, (binaryForm_coeffs _ _ _).1] at h'
    norm_num at h'
  · rw [h3, discr_mk, discr_mk]
    norm_num

end IntegerCube

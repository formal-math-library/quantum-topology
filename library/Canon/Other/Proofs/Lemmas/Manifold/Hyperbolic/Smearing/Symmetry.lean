import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.GramVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Bisection

/-!
# Symmetries of straight simplices

The signed volume of a straight simplex changes by the sign of a permutation of the vertices and by
`-1` under a reflection; four forms of the interior on a hyperplane are fixed by a reflection,
which is the standard one followed by a congruence.

## Main results

* `Canon.UpperHalfSpace3.straightVolume_comp_perm`
* `Canon.UpperHalfSpace3.straightVolume_flipLast`
* `Canon.UpperHalfSpace3.exists_congr_flipLast_eq`
-/

noncomputable section

open Matrix Set MeasureTheory
open scoped MatrixGroups ComplexConjugate

namespace Canon

/-- Permuting the vectors multiplies the count by the sign. -/
theorem coneSign_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) :
    coneSign (v ∘ σ) x = (Equiv.Perm.sign σ : ℤ) * coneSign v x := by
  have hdet : (Matrix.of (v ∘ σ)).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of v).det :=
    Matrix.det_permute σ (Matrix.of v)
  have hminor : ∀ k, coneMinor (v ∘ σ) x k =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * coneMinor v x (σ k) := fun k => by
    rw [coneMinor, coneMinor, ← Matrix.det_permute σ]
    congr 1
    ext a b
    rcases eq_or_ne a k with rfl | h
    · simp
    · simp [h]
  have hprod : ∀ k, (Matrix.of (v ∘ σ)).det * coneMinor (v ∘ σ) x k =
      (Matrix.of v).det * coneMinor v x (σ k) := fun k => by
    rw [hdet, hminor]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  unfold coneSign
  simp only [hprod]
  rw [mul_ite, mul_zero]
  refine if_congr ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩ ?_ rfl
  rw [hdet]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Left.sign_neg]

namespace UpperHalfSpace3

/-- Permuting the vertices multiplies the signed volume by the sign. -/
theorem straightVolume_comp_perm (σ : Equiv.Perm (Fin 4)) (w : Fin 4 → Fin 4 → ℝ) :
    straightVolume (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * straightVolume w := by
  simp only [straightVolume, coneSign_comp_perm, Int.cast_mul, integral_const_mul]

/-- The reflection in the last coordinate, complex conjugation of forms. -/
def flipLast : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (Matrix.toLin' (Matrix.diagonal ![(1 : ℝ), 1, 1, -1])).toContinuousLinearMap

/-- The reflection in coordinates. -/
theorem flipLast_apply (x : Fin 4 → ℝ) : flipLast x = ![x 0, x 1, x 2, -x 3] := by
  funext k
  fin_cases k <;> simp [flipLast, Matrix.mulVec_diagonal]

/-- The reflection keeps the interior of the cone. -/
theorem flipLast_mem {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) : flipLast x ∈ timelike := by
  simpa [timelike, flipLast_apply] using hx

/-- The form of a reflected vector is the conjugate form. -/
theorem coordForm_flipLast (x : Fin 4 → ℝ) :
    coordForm (flipLast x) = (coordForm x).map (starRingEnd ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [coordForm, flipLast_apply, Complex.ext_iff]

/-- The coordinates of a conjugate form are reflected. -/
theorem formCoords_map_conj (M : Matrix (Fin 2) (Fin 2) ℂ) :
    formCoords (M.map (starRingEnd ℂ)) = flipLast (formCoords M) := by
  funext k
  fin_cases k <;> simp [formCoords, flipLast_apply]

/-- The reflection intertwines the congruences by conjugate matrices. -/
theorem flipLast_congrMatrix (g : SL(2, ℂ)) (x : Fin 4 → ℝ) :
    flipLast (congrMatrix g *ᵥ x) =
      congrMatrix (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) *ᵥ flipLast x := by
  rw [congrMatrix_mulVec, congrMatrix_mulVec, ← formCoords_map_conj, coordForm_flipLast]
  congr 1
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_mul]
  congr 1

/-- The reflection keeps the Lorentz form. -/
theorem formInner_flipLast (x y : Fin 4 → ℝ) : formInner (flipLast x) (flipLast y) = formInner x
    y := by
  simp [formInner, flipLast_apply]

/-- The reflection keeps the Gram matrices. -/
theorem formGram_flipLast (w : Fin 4 → Fin 4 → ℝ) : formGram (fun k => flipLast (w k)) = formGram w
    := by
  ext k l
  simp [formGram, formInner_flipLast]

/-- A reflection changes the sign of the signed volume. -/
theorem straightVolume_flipLast {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, w k ∈ timelike) :
    straightVolume (fun k => flipLast (w k)) = -straightVolume w := by
  have h : (Matrix.of fun k => flipLast (w k)).det = -(Matrix.of w).det := by
    have e : (Matrix.of fun k => flipLast (w k)) =
        Matrix.of w * Matrix.diagonal ![(1 : ℝ), 1, 1, -1] := by
      ext k l
      fin_cases l <;> simp [flipLast_apply, Matrix.mul_diagonal]
    rw [e, Matrix.det_mul, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  rw [straightVolume_eq_det_mul fun k => isConeForm_of_timelike (flipLast_mem (hw k)),
    straightVolume_eq_det_mul fun k => isConeForm_of_timelike (hw k), h, formGram_flipLast]
  ring

/-- The reflection of a path. -/
theorem flipLast_stepTuple (o : Fin 4 → ℝ) (d : Fin 3 → Fin 4 → ℝ) :
    (fun k => flipLast (stepTuple o d k)) = stepTuple (flipLast o) fun j => flipLast (d j) := by
  funext k
  fin_cases k <;> simp [stepTuple]

/-- A form orthogonal to one of the interior and not zero is outside the cone. -/
theorem formInner_self_neg {n x : (Fin 4 → ℝ)} (hn : n ≠ 0) (hx : x ∈ timelike) (h : formInner x n
    = 0) :
    formInner n n < 0 := by
  obtain ⟨h1, h2⟩ := hx
  simp only [formInner] at h ⊢
  by_contra hc
  push Not at hc
  have hq : n 2 ^ 2 + n 3 ^ 2 ≤ n 0 * n 1 := by nlinarith
  have hsum : n 0 * x 1 + n 1 * x 0 = 2 * (n 2 * x 2 + n 3 * x 3) := by linarith
  have hmul : n 0 * n 1 * (x 0 * x 1 - (x 2 ^ 2 + x 3 ^ 2)) ≤ 0 := by
    have e := congrArg (· ^ 2) hsum
    nlinarith [e, sq_nonneg (n 0 * x 1 - n 1 * x 0), sq_nonneg (n 2 * x 3 - n 3 * x 2),
      mul_le_mul_of_nonneg_right hq (add_nonneg (sq_nonneg (x 2)) (sq_nonneg (x 3)))]
  have h01 : n 0 * n 1 ≤ 0 := nonpos_of_mul_nonpos_left hmul (by linarith)
  have hn2 : n 2 = 0 := by nlinarith [sq_nonneg (n 3)]
  have hn3 : n 3 = 0 := by nlinarith [sq_nonneg (n 2)]
  have hx0 : 0 < x 0 :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) h2) h1.le
  have h00 : n 0 * n 1 = 0 := by nlinarith
  refine hn (funext fun k => ?_)
  rcases mul_eq_zero.1 h00 with e | e
  · rw [e, hn2, hn3] at hsum
    have : n 1 = 0 := by simpa [hx0.ne'] using hsum
    fin_cases k <;> assumption
  · rw [e, hn2, hn3] at hsum
    have : n 0 = 0 := by simpa [h1.ne'] using hsum
    fin_cases k <;> assumption

/-- The determinant of a form is its Lorentz square. -/
theorem det_coordForm_eq_formInner (x : Fin 4 → ℝ) : (coordForm x).det = (formInner x x : ℂ) := by
  apply Complex.ext <;> simp [Matrix.det_fin_two, coordForm, formInner] <;> ring

/-- The congruence that, after conjugation, is a multiple of the reflection in a hyperplane. -/
theorem mul_coordForm_flipLast_mul (n x : Fin 4 → ℝ) :
    coordForm n * !![0, 1; -1, 0] * coordForm (flipLast x) *
        (coordForm n * !![0, 1; -1, 0])ᴴ =
      (-formInner n n : ℂ) • coordForm x + (2 * formInner x n : ℂ) • coordForm n := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [coordForm, flipLast_apply, formInner, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Four forms of the interior on a hyperplane are fixed by a reflection. -/
theorem exists_congr_flipLast_eq {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, w k ∈ timelike)
    (hdet : (Matrix.of w).det = 0) :
    ∃ a : SL(2, ℂ), ∀ k, congrMatrix a *ᵥ flipLast (w k) = w k := by
  obtain ⟨v, hv, hwv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set n : (Fin 4 → ℝ) := ![2 * v 1, 2 * v 0, -v 2, -v 3] with hn
  have horth : ∀ k, formInner (w k) n = 0 := fun k => by
    have h := congrFun hwv k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
    simp [formInner, hn]
    linarith
  have hn0 : n ≠ 0 := fun h => hv <| by
    funext k
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [hn] at h0 h1 h2 h3
    fin_cases k <;> assumption
  have hneg := formInner_self_neg hn0 (hw 0) (horth 0)
  set s : ℝ := (√(-formInner n n))⁻¹
  have hs : s * s * -formInner n n = 1 := by
    have h : √(-formInner n n) * √(-formInner n n) = -formInner n n :=
      Real.mul_self_sqrt (by linarith)
    have h0 : √(-formInner n n) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    simp only [s]
    field_simp
    linarith
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.I * s) • (coordForm n * !![0, 1; -1, 0]) with hA
  have hs' : (s : ℂ) * s * -(formInner n n : ℂ) = 1 := by exact_mod_cast hs
  have hdetA : A.det = 1 := by
    rw [hA, Matrix.det_smul, Matrix.det_mul, det_coordForm_eq_formInner, Fintype.card_fin,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hs' + (s : ℂ) ^ 2 * (formInner n n : ℂ) * Complex.I_mul_I
  refine ⟨⟨A, hdetA⟩, fun k => ?_⟩
  rw [congrMatrix_mulVec]
  have hc : (Complex.I * s) * (starRingEnd ℂ) (Complex.I * s) = (s : ℂ) * s := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination -(s : ℂ) ^ 2 * Complex.I_mul_I
  have e : A * coordForm (flipLast (w k)) * Aᴴ = coordForm (w k) := by
    rw [hA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_coordForm_flipLast_mul, horth k, ← starRingEnd_apply, hc]
    rw [Complex.ofReal_zero, mul_zero, zero_smul, add_zero, smul_smul, hs', one_smul]
  show formCoords (A * coordForm (flipLast (w k)) * Aᴴ) = w k
  rw [e, formCoords_coordForm]

end UpperHalfSpace3

end Canon

end

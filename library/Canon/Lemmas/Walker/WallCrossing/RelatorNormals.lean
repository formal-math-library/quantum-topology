/-
The differential of the relator of a surface on three vectors at one handle.
-/
import Canon.Lemmas.Casson.Sign.RelatorFormDet

/-!
# The differential of the relator on three vectors at one handle

Two generators `A`, `B` of one handle of a surface are multiplied on the right by small elements of
`SU(2)`: `A` along one off-diagonal direction `V`, `B` along the two off-diagonal directions.  The
determinant of the velocities of the product of commutators is computed.

## Main results

* `ComparisonTheorems.Walker.relatorMatrix_mul_of_handle`: the differential of the relator at one handle.
* `ComparisonTheorems.Walker.det_relatorMatrix_mul`: the determinant.
-/

open Matrix SU2Rep Casson.HeegaardSign

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)

/-- The value on the relator of a tangent that is supported at one handle. -/
theorem coord_tangent_relator {i : Fin g} {ξ : Slot g → ℝ} (hξ : ∀ s, s.1.1 ≠ i → ξ s = 0) :
    (fun t => su2CoordLin t (tangent x ξ (relator g))) =
      adMatrix (FreeGroup.lift x (commutatorProd letterA letterB i)) *ᵥ fun t =>
        su2CoordLin t (tangent x ξ (letterA i * letterB i * (letterA i)⁻¹ * (letterB i)⁻¹)) := by
  have h0 : (fun t => su2CoordLin t (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 :=
    funext fun t => map_zero _
  have key : ∀ k, (i : ℕ) < k → k ≤ g →
      (fun t => su2CoordLin t (tangent x ξ (commutatorProd letterA letterB k))) =
      adMatrix (FreeGroup.lift x (commutatorProd letterA letterB i)) *ᵥ fun t =>
        su2CoordLin t (tangent x ξ (letterA i * letterB i * (letterA i)⁻¹ * (letterB i)⁻¹)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [commutatorProd_letters_succ, coord_tangent_mul, tangent_prefix_eq_zero x hξ i le_rfl, h0,
        zero_add]
    | succ k hk ih =>
      intro hkg
      have hne : (⟨k, hkg⟩ : Fin g) ≠ i := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      have ha : tangent x ξ (letterA ⟨k, hkg⟩) = 0 := tangent_of_eq_zero x fun l => hξ _ hne
      have hb : tangent x ξ (letterB ⟨k, hkg⟩) = 0 := tangent_of_eq_zero x fun l => hξ _ hne
      rw [← ih (by omega), show k + 1 = ((⟨k, hkg⟩ : Fin g) : ℕ) + 1 from rfl,
        commutatorProd_letters_succ, coord_tangent_mul, tangent_mul_eq_zero x (tangent_mul_eq_zero x
          (tangent_mul_eq_zero x ha hb) (tangent_inv_eq_zero x ha)) (tangent_inv_eq_zero x hb), h0,
        mulVec_zero, add_zero]
  exact key g i.2 le_rfl

/-- **The differential of the relator at one handle.** -/
theorem relatorMatrix_mul_of_handle {ι : Type*} {i : Fin g} {N : Matrix (Slot g) ι ℝ}
    (hN : ∀ s l, s.1.1 ≠ i → N s l = 0) :
    relatorMatrix x * N = adMatrix (FreeGroup.lift x (commutatorProd letterA letterB i)) *
      ((1 - adMatrix (x (i, 0)) * adMatrix (x (i, 1)) * (adMatrix (x (i, 0)))ᵀ) *
          N.submatrix (fun l => ((i, 0), l)) id +
        (adMatrix (x (i, 0)) - adMatrix (x (i, 0)) * adMatrix (x (i, 1)) *
          (adMatrix (x (i, 0)))ᵀ * (adMatrix (x (i, 1)))ᵀ) *
          N.submatrix (fun l => ((i, 1), l)) id) := by
  ext t l
  have h := congrFun (coord_tangent_relator x (ξ := fun s => N s l) fun s hs => hN s l hs) t
  refine Eq.trans ?_ (h.trans ?_)
  · change (relatorMatrix x *ᵥ fun s => N s l) t = _
    rw [relatorMatrix, LinearMap.toMatrix'_mulVec]
    rfl
  · refine congrFun (congrArg (adMatrix _ *ᵥ ·) ?_) t
    rw [coord_tangent_mul, coord_tangent_mul, coord_tangent_mul, coord_tangent_inv,
      coord_tangent_inv, letterA, letterB, coord_tangent_of, coord_tangent_of]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, adMatrix_mul, ← adMatrix_transpose]
    set A := adMatrix (x (i, 0))
    set B := adMatrix (x (i, 1))
    change _ = ((1 - A * B * Aᵀ) *ᵥ fun t => N ((i, 0), t) l) +
      ((A - A * B * Aᵀ * Bᵀ) *ᵥ fun t => N ((i, 1), t) l)
    simp only [sub_mulVec, one_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel

/-- The trace of the product of an off-diagonal element of `su(2)` and an element of `SU(2)`. -/
theorem re_trace_su2Mat_mul (k : specialUnitaryGroup (Fin 2) ℂ) (v₁ v₂ : ℝ) :
    ((su2Mat 0 v₁ v₂ * k.1).trace).re = -2 * (v₁ * (k.1 0 1).re + v₂ * (k.1 0 1).im) := by
  obtain ⟨h11, h10, -⟩ := su2_normal_form k
  rw [trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h10,
    h11]
  simp [su2Mat]
  ring

/-- The upper right entry of a conjugate. -/
theorem conj_zero_one (k m : specialUnitaryGroup (Fin 2) ℂ) :
    ((m * k * m⁻¹).1 0 1).re =
        (adMatrix m *ᵥ ![(k.1 0 0).im, (k.1 0 1).re, (k.1 0 1).im]) 1 ∧
      ((m * k * m⁻¹).1 0 1).im =
        (adMatrix m *ᵥ ![(k.1 0 0).im, (k.1 0 1).re, (k.1 0 1).im]) 2 := by
  obtain ⟨h11, h10, -⟩ := su2_normal_form k
  obtain ⟨m11, m10, -⟩ := su2_normal_form m
  constructor <;> rw [adMatrix_eq] <;>
  simp [Matrix.mul_apply, SU2Rep.coe_inv, star_apply, h10, h11, m10, m11, mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring

/-- The determinant at one handle. -/
theorem det_handle (k m : specialUnitaryGroup (Fin 2) ℂ) (v₁ v₂ : ℝ) :
    (((adMatrix m)ᵀ - 1) * !![0, 0, 0; v₁, 0, 0; v₂, 0, 0] +
        (1 - (adMatrix k)ᵀ) * !![0, 0, 0; 0, 1, 0; 0, 0, 1]).det =
      -(2 * (k.1 0 0).im *
        ((k.1 * su2Mat 0 v₁ v₂ * ((k * m * k⁻¹ * m⁻¹)⁻¹.1 - 1)).trace).re) := by
  have h : (k.1 * su2Mat 0 v₁ v₂ * ((k * m * k⁻¹ * m⁻¹)⁻¹.1 - 1)).trace =
      (su2Mat 0 v₁ v₂ * (m * k * m⁻¹).1).trace - (su2Mat 0 v₁ v₂ * k.1).trace := by
    have e : (k * m * k⁻¹ * m⁻¹)⁻¹ * k = m * k * m⁻¹ := by group
    rw [mul_sub, mul_one, trace_sub, trace_mul_comm k.1, Matrix.mul_assoc k.1, trace_mul_comm k.1,
      Matrix.mul_assoc, ← e]
    rfl
  obtain ⟨h1, h2⟩ := conj_zero_one k m
  rw [h, Complex.sub_re, re_trace_su2Mat_mul, re_trace_su2Mat_mul, h1, h2, adMatrix_eq k]
  have hk := sq_add_sq_of_su2 k
  generalize adMatrix m = M
  generalize (k.1 0 0).re = p at *
  generalize (k.1 0 0).im = q at *
  generalize (k.1 0 1).re = r at *
  generalize (k.1 0 1).im = s at *
  simp [det_fin_three, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
  linear_combination -((M 1 0 * v₁ + M 2 0 * v₂) *
      ((1 - (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) + 2 * r ^ 2 + 2 * s ^ 2) +
    (M 1 1 * v₁ + M 2 1 * v₂ - v₁) * (2 * p * s - 2 * q * r) -
    (M 1 2 * v₁ + M 2 2 * v₂ - v₂) * (2 * p * r + 2 * q * s)) * hk

/-- The coordinates of a conjugate in `su(2)`, as those of a column of a product. -/
theorem su2CoordLin_conj (k : specialUnitaryGroup (Fin 2) ℂ) (v₀ v₁ v₂ : ℝ) (t : Fin 3) :
    su2CoordLin t (k.1 * su2Mat v₀ v₁ v₂ * k⁻¹.1) = (adMatrix k *ᵥ ![v₀, v₁, v₂]) t :=
  (adMatrix_mulVec k ![v₀, v₁, v₂] t).symm

/-- **The differential of the relator on three vectors at one handle.**  With `A = x (i, q)` and
`B = x (i, 1 - q)`, the first vector is the velocity of `A` multiplied on the right along the
off-diagonal direction `V`, the others are those of `B` multiplied on the right along the two
off-diagonal directions. -/
theorem det_relatorMatrix_mul (i : Fin g) (q : Fin 2) (v₁ v₂ : ℝ) {N : Matrix (Slot g) (Fin 3) ℝ}
    (h0 : ∀ s, N s 0 = if s.1 = (i, q) then
      su2CoordLin s.2 ((x (i, q)).1 * su2Mat 0 v₁ v₂ * (x (i, q))⁻¹.1) else 0)
    (h1 : ∀ s, N s 1 = if s.1 = (i, 1 - q) then
      su2CoordLin s.2 ((x (i, 1 - q)).1 * su2Mat 0 1 0 * (x (i, 1 - q))⁻¹.1) else 0)
    (h2 : ∀ s, N s 2 = if s.1 = (i, 1 - q) then
      su2CoordLin s.2 ((x (i, 1 - q)).1 * su2Mat 0 0 1 * (x (i, 1 - q))⁻¹.1) else 0) :
    (relatorMatrix x * N).det = -(-1) ^ (q : ℕ) * (2 * ((x (i, q)).1 0 0).im *
      (((x (i, q)).1 * su2Mat 0 v₁ v₂ * ((x (i, q) * x (i, 1 - q) * (x (i, q))⁻¹ *
        (x (i, 1 - q))⁻¹)⁻¹.1 - 1)).trace).re) := by
  have hN : ∀ s l, s.1.1 ≠ i → N s l = 0 := fun s l hs => by
    have hne : ∀ q' : Fin 2, s.1 ≠ (i, q') := fun q' h => hs (congrArg Prod.fst h)
    fin_cases l
    · exact (h0 s).trans (if_neg (hne _))
    · exact (h1 s).trans (if_neg (hne _))
    · exact (h2 s).trans (if_neg (hne _))
  have hA : N.submatrix (fun l => ((i, q), l)) id =
      adMatrix (x (i, q)) * !![0, 0, 0; v₁, 0, 0; v₂, 0, 0] := by
    have hq : q ≠ 1 - q := by fin_cases q <;> decide
    ext t l
    fin_cases l
    · simp [h0, su2CoordLin_conj, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [h1, hq, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [h2, hq, Matrix.mul_apply, Fin.sum_univ_three]
  have hB : N.submatrix (fun l => ((i, 1 - q), l)) id =
      adMatrix (x (i, 1 - q)) * !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
    have hq : 1 - q ≠ q := by fin_cases q <;> decide
    ext t l
    fin_cases l
    · simp [h0, hq, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [h1, su2CoordLin_conj, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [h2, su2CoordLin_conj, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three]
  have hdet := det_handle (x (i, q)) (x (i, 1 - q)) v₁ v₂
  have ht : ∀ (k : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 3) (Fin 3) ℝ),
      (adMatrix k)ᵀ * (adMatrix k * X) = X := fun k X => by
    rw [← Matrix.mul_assoc, transpose_adMatrix_mul_self, Matrix.one_mul]
  have ht' : ∀ (k : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 3) (Fin 3) ℝ),
      adMatrix k * ((adMatrix k)ᵀ * X) = X := fun k X => by
    rw [← Matrix.mul_assoc, adMatrix_mul_transpose_self, Matrix.one_mul]
  rw [relatorMatrix_mul_of_handle x hN, det_mul, det_adMatrix, one_mul]
  set V : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; v₁, 0, 0; v₂, 0, 0]
  set E : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 1]
  obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  · rw [sub_zero] at hB hdet ⊢
    rw [hA, hB, Fin.val_zero, pow_zero, neg_one_mul, ← hdet]
    refine Eq.trans (congrArg det (?_ : _ = adMatrix (x (i, 0)) * adMatrix (x (i, 1)) *
      (((adMatrix (x (i, 1)))ᵀ - 1) * V + (1 - (adMatrix (x (i, 0)))ᵀ) * E))) ?_
    · simp only [sub_mul, mul_sub, mul_add, Matrix.mul_assoc, ht, ht', one_mul]
    · rw [det_mul, det_mul, det_adMatrix, det_adMatrix, one_mul, one_mul]
  · rw [sub_self] at hB hdet ⊢
    rw [hA, hB, Fin.val_one, pow_one, neg_neg, one_mul, ← neg_eq_iff_eq_neg.2 hdet]
    refine Eq.trans (congrArg det (?_ : _ = adMatrix (x (i, 0)) * adMatrix (x (i, 1)) *
      -(((adMatrix (x (i, 0)))ᵀ - 1) * V + (1 - (adMatrix (x (i, 1)))ᵀ) * E))) ?_
    · simp only [sub_mul, mul_sub, mul_add, Matrix.mul_assoc, ht, ht', one_mul, mul_neg]
      abel
    · rw [det_mul, det_mul, det_adMatrix, det_adMatrix, one_mul, one_mul, det_neg, Fintype.card_fin]
      ring

end ComparisonTheorems.Walker

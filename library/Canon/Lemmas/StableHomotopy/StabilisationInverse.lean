import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Block

/-!
# An inverse one level up of adding a fixed vector to the frames

Let `Γ` act on `P` and on `ℝⁿ` through `ρ`, and on `ℝ^{n+1}` through `ρ₁ = diag(1, ρ)`. The
stabilisation map takes the Thom space of the complements of `n`-frames of `ℝ^{q+n}` to that of
the complements of `(n+1)`-frames of `ℝ^{q+(n+1)}`. In the other direction a point `(p, B, v)` of
the latter and a time `t` give a point one level up of the former: the first vector `b₀` of the
frame is fixed by `Γ`, so it can be moved from the frame to the vector, as the coordinate of the
suspension. One composite is the suspension, the other is homotopic to it through reflections
that depend continuously on `b₀`.

## Main definitions

* `StiefelThom.absorbFirst`: the map `I × Thom_{n+1}(q) → Thom_n(q + 1)`.
* `StiefelThom.absorbHomotopy`: the homotopy from the suspension to the composite
  `Thom_{n+1}(q) → Thom_n(q + 1) → Thom_{n+1}(q + 1)`.
-/

open Matrix
open scoped unitInterval

namespace StiefelThom

section Reflection

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix of the reflection in the hyperplane orthogonal to a vector `w`. -/
noncomputable def reflectMatrix (w : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

/-- The reflection is symmetric. -/
theorem transpose_reflectMatrix (w : ι → ℝ) : (reflectMatrix w)ᵀ = reflectMatrix w := by
  rw [reflectMatrix, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

/-- The reflection of a vector `v` is `v - 2 (w · v) / (w · w) w`. -/
theorem reflectMatrix_mulVec (w v : ι → ℝ) :
    reflectMatrix w *ᵥ v = v - (2 * (w ⬝ᵥ v) / (w ⬝ᵥ w)) • w := by
  rw [reflectMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]
  congr 2
  ring

/-- The reflection in a vector that is not zero is an involution. -/
theorem reflectMatrix_mul_self {w : ι → ℝ} (hw : w ⬝ᵥ w ≠ 0) :
    reflectMatrix w * reflectMatrix w = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, one_mulVec, reflectMatrix_mulVec, reflectMatrix_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  rw [sub_sub, ← add_smul, ← add_div,
    show 2 * (w ⬝ᵥ Pi.single i 1) + 2 * (w ⬝ᵥ Pi.single i 1 - 2 * (w ⬝ᵥ Pi.single i 1)) = 0 by ring,
    zero_div, zero_smul, sub_zero]

/-- The reflection in a vector that is not zero preserves scalar products. -/
theorem transpose_reflectMatrix_mul {w : ι → ℝ} (hw : w ⬝ᵥ w ≠ 0) :
    (reflectMatrix w)ᵀ * reflectMatrix w = 1 := by
  rw [transpose_reflectMatrix, reflectMatrix_mul_self hw]

/-- The reflections depend continuously on a vector that does not vanish. -/
theorem continuous_reflectMatrix {Y : Type*} [TopologicalSpace Y] {w : Y → ι → ℝ}
    (hw : Continuous w) (h : ∀ y, w y ⬝ᵥ w y ≠ 0) :
    Continuous fun y => reflectMatrix (w y) := by
  refine continuous_matrix fun i j => ?_
  simp only [reflectMatrix, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact continuous_const.sub ((continuous_const.div (hw.dotProduct hw) h).mul
    (((continuous_apply i).comp hw).mul ((continuous_apply j).comp hw)))

end Reflection

section Absorb

variable {Γ : Type} [Group Γ] {q n : ℕ} {P : Type}

/-- The coordinates of `ℝ^{(q+1)+n}` as those of `ℝ^{q+(n+1)}`: the last of the first `q + 1`
becomes the first of the last `n + 1`. -/
def moveLastFun (i : Fin (q + 1) ⊕ Fin n) : Fin q ⊕ Fin (n + 1) :=
  snoc (Sum.map id Fin.succ) (Sum.inr 0) i

/-- The renaming of coordinates is a bijection. -/
theorem moveLastFun_bijective : Function.Bijective (moveLastFun : Fin (q + 1) ⊕ Fin n → _) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨cons (Sum.map Fin.castSucc id) (Sum.inl (Fin.last q)), fun i => ?_, fun i => ?_⟩
  · rcases i with i | j
    · induction i using Fin.lastCases with
      | last => simp [moveLastFun]
      | cast i => simp [moveLastFun]
    · simp [moveLastFun]
  · rcases i with i | j
    · simp [moveLastFun]
    · induction j using Fin.cases with
      | zero => simp [moveLastFun]
      | succ j => simp [moveLastFun]

/-- The renaming of coordinates as an equivalence. -/
noncomputable def moveLast (q n : ℕ) : Fin (q + 1) ⊕ Fin n ≃ Fin q ⊕ Fin (n + 1) :=
  Equiv.ofBijective moveLastFun moveLastFun_bijective

/-- A family with a new first of the last coordinates, renamed, has it as the last of the first. -/
theorem cons_comp_moveLast {α : Type*} (f : Fin q ⊕ Fin n → α) (z : α) :
    cons f z ∘ moveLast q n = snoc f z := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp [moveLast, moveLastFun]
    | cast i => simp [moveLast, moveLastFun]
  · simp [moveLast, moveLastFun]

namespace Disc

/-- The frame and the vector with the first frame vector read as the coordinate of a
suspension. -/
noncomputable def absorb (t : I) (x : Disc P true q (n + 1) (n + 1)) :
    Disc P true (q + 1) n n :=
  ⟨(x.1.1, Matrix.of fun i j => x.1.2.1 (moveLast q n i) j.succ,
    fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 (moveLast q n i) +
      (2 * (t : ℝ) - 1) * x.1.2.1 (moveLast q n i) 0), by
    have hsum : ∀ f : Fin q ⊕ Fin (n + 1) → ℝ, ∑ i, f (moveLast q n i) = ∑ i, f i :=
      fun f => (moveLast q n).sum_comp f
    have hB : ∀ j k, ∑ i, x.1.2.1 i j * x.1.2.1 i k = if j = k then 1 else 0 := fun j k => by
      have h := congrFun (congrFun x.2.1 j) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hv : ∀ j, ∑ i, x.1.2.1 i j * x.1.2.2 i = 0 := fun j => congrFun (x.2.2.1 rfl) j
    refine ⟨?_, fun _ => ?_, ?_⟩
    · ext j k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [hsum fun i => x.1.2.1 i j.succ * x.1.2.1 i k.succ, hB]
      simp
    · funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      rw [hsum fun i => x.1.2.1 i j.succ *
        (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i + (2 * (t : ℝ) - 1) * x.1.2.1 i 0)]
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (x.1.2.1 _ j.succ),
        ← Finset.mul_sum, hv, hB, Fin.succ_ne_zero]
      simp
    · have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
      simp only [dotProduct]
      rw [hsum fun i => (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i +
          (2 * (t : ℝ) - 1) * x.1.2.1 i 0) *
        (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i + (2 * (t : ℝ) - 1) * x.1.2.1 i 0)]
      have e : ∀ i, (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i +
          (2 * (t : ℝ) - 1) * x.1.2.1 i 0) *
          (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i + (2 * (t : ℝ) - 1) * x.1.2.1 i 0) =
          (1 - (2 * (t : ℝ) - 1) ^ 2) * (x.1.2.2 i * x.1.2.2 i) +
            2 * √(1 - (2 * (t : ℝ) - 1) ^ 2) * (2 * (t : ℝ) - 1) * (x.1.2.1 i 0 * x.1.2.2 i) +
              (2 * (t : ℝ) - 1) ^ 2 * (x.1.2.1 i 0 * x.1.2.1 i 0) := fun i => by
        linear_combination (x.1.2.2 i * x.1.2.2 i) * Real.mul_self_sqrt ht
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hB, if_true]
      have h := x.2.2.2
      simp only [dotProduct] at h
      nlinarith⟩

/-- The square length of the vector after absorbing the first frame vector. -/
theorem absorb_dotProduct (t : I) (x : Disc P true q (n + 1) (n + 1)) :
    (absorb t x).1.2.2 ⬝ᵥ (absorb t x).1.2.2 =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * (x.1.2.2 ⬝ᵥ x.1.2.2) + (2 * (t : ℝ) - 1) ^ 2 := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  have hb : ∑ i, x.1.2.1 i 0 * x.1.2.1 i 0 = 1 := by
    have h := congrFun (congrFun x.2.1 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hv : ∑ i, x.1.2.1 i 0 * x.1.2.2 i = 0 := congrFun (x.2.2.1 rfl) 0
  change ∑ i, (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 (moveLast q n i) +
      (2 * (t : ℝ) - 1) * x.1.2.1 (moveLast q n i) 0) *
    (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 (moveLast q n i) +
      (2 * (t : ℝ) - 1) * x.1.2.1 (moveLast q n i) 0) = _
  rw [(moveLast q n).sum_comp fun i => (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i +
      (2 * (t : ℝ) - 1) * x.1.2.1 i 0) *
    (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i + (2 * (t : ℝ) - 1) * x.1.2.1 i 0)]
  have e : ∀ i, (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i + (2 * (t : ℝ) - 1) * x.1.2.1 i 0) *
      (√(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i + (2 * (t : ℝ) - 1) * x.1.2.1 i 0) =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * (x.1.2.2 i * x.1.2.2 i) +
        2 * √(1 - (2 * (t : ℝ) - 1) ^ 2) * (2 * (t : ℝ) - 1) * (x.1.2.1 i 0 * x.1.2.2 i) +
          (2 * (t : ℝ) - 1) ^ 2 * (x.1.2.1 i 0 * x.1.2.1 i 0) := fun i => by
    linear_combination (x.1.2.2 i * x.1.2.2 i) * Real.mul_self_sqrt ht
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hb, dotProduct]
  ring

variable [MulAction Γ P] {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ}

/-- A group element that fixes the first basis vector keeps the first vector of a frame and turns
the others by its restriction. -/
theorem mul_succDiag_col (B : Matrix (Fin q ⊕ Fin (n + 1)) (Fin (n + 1)) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin q ⊕ Fin (n + 1)) :
    (B * succDiag R) i 0 = B i 0 ∧
      ∀ j : Fin n, (B * succDiag R) i j.succ = ∑ k : Fin n, B i k.succ * R k j := by
  refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_succ], fun j => ?_⟩
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- Absorbing the first vector commutes with the group. -/
theorem absorb_smul
    (hρ : ∀ γ, (ρ₁ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) (t : I) (γ : Γ)
    (x : Disc P true q (n + 1) (n + 1)) :
    absorb t (smul ρ₁ γ x) = smul ρ γ (absorb t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · ext i j
    change (x.1.2.1 * (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (moveLast q n i) j.succ = _
    rw [hρ, (mul_succDiag_col _ _ _).2]
    rfl
  · funext i
    change _ + _ * (x.1.2.1 * (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (moveLast q n i) 0
        = _
    rw [hρ, (mul_succDiag_col _ _ _).1]
    rfl

/-- Absorbing the vector added by the stabilisation gives the suspension. -/
theorem absorb_stab (t : I) (x : Disc P true q n n) :
    absorb t (Disc.stab (P' := P) id x) = raise t x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · ext i j
    change consFrame x.1.2.1 (moveLast q n i) j.succ = snocRow x.1.2.1 i j
    rcases i with i | k
    · induction i using Fin.lastCases with
      | last => simp [moveLast, moveLastFun]
      | cast i => simp [moveLast, moveLastFun]
    · simp [moveLast, moveLastFun]
  · funext i
    change √(1 - (2 * (t : ℝ) - 1) ^ 2) * cons x.1.2.2 0 (moveLast q n i) +
      (2 * (t : ℝ) - 1) * consFrame x.1.2.1 (moveLast q n i) 0 =
        snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) i
    rcases i with i | k
    · induction i using Fin.lastCases with
      | last => simp [moveLast, moveLastFun]
      | cast i => simp [moveLast, moveLastFun]
    · simp [moveLast, moveLastFun]

/-- Absorbing is continuous in the time and the point. -/
theorem continuous_absorb [TopologicalSpace P] :
    Continuous fun p : I × Disc P true q (n + 1) (n + 1) => absorb p.1 p.2 := by
  have hval : Continuous fun p : I × Disc P true q (n + 1) (n + 1) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk (hval.fst.prodMk ((continuous_matrix fun i j => ?_).prodMk
    (continuous_pi fun i => ?_))) _
  · exact hval.snd.fst.matrix_elem _ _
  · exact ((Real.continuous_sqrt.comp (by fun_prop)).mul
      ((continuous_apply _).comp hval.snd.snd)).add
        ((by fun_prop : Continuous fun p : I × Disc P true q (n + 1) (n + 1) =>
          2 * (p.1 : ℝ) - 1).mul (hval.snd.fst.matrix_elem _ _))

/-- The vector in which the homotopy reflects, at the stage `s`: it moves from the difference of
the two new coordinate vectors to the difference of the first frame vector and the last one. -/
noncomputable def turnAxis (s : ℝ) (b : Fin q ⊕ Fin (n + 1) → ℝ) :
    Fin (q + 1) ⊕ Fin (n + 1) → ℝ :=
  snoc (fun i => (1 - s) * cons (fun _ : Fin q ⊕ Fin n => (0 : ℝ)) 1 i + s * b i) (-1)

/-- The axis does not vanish. -/
theorem turnAxis_dotProduct_ne_zero (s : ℝ) (b : Fin q ⊕ Fin (n + 1) → ℝ) :
    turnAxis s b ⬝ᵥ turnAxis s b ≠ 0 := by
  intro h
  rw [turnAxis, snoc_dotProduct] at h
  have h' : ∀ f : Fin q ⊕ Fin (n + 1) → ℝ, 0 ≤ f ⬝ᵥ f := fun f =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (f i)
  linarith [h' fun i => (1 - s) * cons (fun _ : Fin q ⊕ Fin n => (0 : ℝ)) 1 i + s * b i]

/-- The product of the two reflections that the homotopy applies at the stage `s`. -/
noncomputable def turnMatrix (s : ℝ) (b : Fin q ⊕ Fin (n + 1) → ℝ) :
    Matrix (Fin (q + 1) ⊕ Fin (n + 1)) (Fin (q + 1) ⊕ Fin (n + 1)) ℝ :=
  reflectMatrix (turnAxis 0 b) * reflectMatrix (turnAxis s b)

/-- The product of the two reflections preserves scalar products. -/
theorem transpose_turnMatrix_mul (s : ℝ) (b : Fin q ⊕ Fin (n + 1) → ℝ) :
    (turnMatrix s b)ᵀ * turnMatrix s b = 1 := by
  rw [turnMatrix, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (reflectMatrix _),
    transpose_reflectMatrix_mul (turnAxis_dotProduct_ne_zero _ _), Matrix.one_mul,
    transpose_reflectMatrix_mul (turnAxis_dotProduct_ne_zero _ _)]

/-- A point moved by the reflections of the stage `s` after suspension. -/
noncomputable def absorbTurn (s : ℝ) (t : I) (x : Disc P true q (n + 1) (n + 1)) :
    Disc P true (q + 1) (n + 1) (n + 1) :=
  ⟨(x.1.1, turnMatrix s (fun i => x.1.2.1 i 0) * (raise t x).1.2.1,
    turnMatrix s (fun i => x.1.2.1 i 0) *ᵥ (raise t x).1.2.2), by
    refine ⟨?_, fun _ => ?_, ?_⟩
    · dsimp only
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (turnMatrix _ _),
        transpose_turnMatrix_mul, Matrix.one_mul, (raise t x).2.1]
    · dsimp only
      rw [mulVec_mulVec, transpose_mul, Matrix.mul_assoc, transpose_turnMatrix_mul, Matrix.mul_one,
        (raise t x).2.2.1 rfl]
    · dsimp only
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_turnMatrix_mul,
        one_mulVec]
      exact (raise t x).2.2.2⟩

/-- The moved point has a vector of the same length as the suspended one. -/
theorem absorbTurn_dotProduct (s : ℝ) (t : I) (x : Disc P true q (n + 1) (n + 1)) :
    (absorbTurn s t x).1.2.2 ⬝ᵥ (absorbTurn s t x).1.2.2 =
      (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2 := by
  change (turnMatrix s _ *ᵥ _) ⬝ᵥ (turnMatrix s _ *ᵥ _) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_turnMatrix_mul, one_mulVec]

/-- The moved points commute with the group. -/
theorem absorbTurn_smul
    (hρ : ∀ γ, (ρ₁ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) (s : ℝ) (t : I)
    (γ : Γ) (x : Disc P true q (n + 1) (n + 1)) :
    absorbTurn s t (smul ρ₁ γ x) = smul ρ₁ γ (absorbTurn s t x) := by
  have hb : (fun i => (smul ρ₁ γ x).1.2.1 i 0) = fun i => x.1.2.1 i 0 := funext fun i => by
    change (x.1.2.1 * (ρ₁ γ⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i 0 = _
    rw [hρ, (mul_succDiag_col _ _ _).1]
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · change turnMatrix s _ * (raise t (smul ρ₁ γ x)).1.2.1 =
      turnMatrix s _ * (raise t x).1.2.1 * _
    rw [hb, raise_smul, Matrix.mul_assoc]
    rfl
  · change turnMatrix s _ *ᵥ (raise t (smul ρ₁ γ x)).1.2.2 = turnMatrix s _ *ᵥ (raise t x).1.2.2
    rw [hb, raise_smul]
    rfl

/-- At the stage zero the two reflections cancel. -/
theorem absorbTurn_zero (t : I) (x : Disc P true q (n + 1) (n + 1)) :
    absorbTurn 0 t x = raise t x := by
  have h : turnMatrix 0 (fun i => x.1.2.1 i 0) = 1 :=
    reflectMatrix_mul_self (turnAxis_dotProduct_ne_zero _ _)
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show turnMatrix 0 (fun i => x.1.2.1 i 0) * (raise t x).1.2.1 = _
    rw [h, Matrix.one_mul]
  · show turnMatrix 0 (fun i => x.1.2.1 i 0) *ᵥ (raise t x).1.2.2 = _
    rw [h, one_mulVec]

/-- The first axis exchanges the values at the two new coordinates. -/
theorem reflect_turnAxis_zero (b : Fin q ⊕ Fin (n + 1) → ℝ) (f : Fin q ⊕ Fin n → ℝ) (a c : ℝ) :
    reflectMatrix (turnAxis 0 b) *ᵥ snoc (cons f a) c = snoc (cons f c) a := by
  have e : turnAxis 0 b = snoc (cons (fun _ : Fin q ⊕ Fin n => (0 : ℝ)) 1) (-1) := by
    rw [turnAxis]
    congr 1
    funext i
    ring
  have h0 : ∀ g : Fin q ⊕ Fin n → ℝ, (fun _ => (0 : ℝ)) ⬝ᵥ g = 0 := fun g => by simp [dotProduct]
  rw [reflectMatrix_mulVec, e, snoc_dotProduct, snoc_dotProduct, cons_dotProduct, cons_dotProduct,
    h0, h0]
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp; ring
    | cast i => simp
  · induction j using Fin.cases with
    | zero => simp; ring
    | succ j => simp

/-- At the last stage the moved point is the stabilisation of the absorbed one. -/
theorem absorbTurn_one (t : I) (x : Disc P true q (n + 1) (n + 1)) :
    absorbTurn 1 t x = Disc.stab (P' := P) id (absorb t x) := by
  have hB : ∀ j k, ∑ i, x.1.2.1 i j * x.1.2.1 i k = if j = k then 1 else 0 := fun j k => by
    have h := congrFun (congrFun x.2.1 j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hv : ∀ j, ∑ i, x.1.2.1 i j * x.1.2.2 i = 0 := fun j => congrFun (x.2.2.1 rfl) j
  set b : Fin q ⊕ Fin (n + 1) → ℝ := fun i => x.1.2.1 i 0 with hb
  have e : turnAxis 1 b = snoc b (-1) := by
    rw [turnAxis]
    congr 1
    funext i
    ring
  have hbb : b ⬝ᵥ b = 1 := (hB 0 0).trans (if_pos rfl)
  -- a reflection in `(b, -1)` exchanges `b` and the last coordinate vector
  have hT : ∀ (f : Fin q ⊕ Fin (n + 1) → ℝ) (c : ℝ),
      reflectMatrix (turnAxis 1 b) *ᵥ snoc f c =
        snoc (fun i => f i + (c - b ⬝ᵥ f) * b i) (b ⬝ᵥ f) := by
    intro f c
    rw [reflectMatrix_mulVec, e, snoc_dotProduct, snoc_dotProduct, hbb]
    funext i
    rcases i with i | j
    · induction i using Fin.lastCases with
      | last => simp; ring
      | cast i => simp; ring
    · simp; ring
  -- a vector of the larger coordinates, split at the first of the last ones
  have hsplit : ∀ g : Fin q ⊕ Fin (n + 1) → ℝ,
      cons (fun i => g (Sum.map id Fin.succ i)) (g (Sum.inr 0)) = g := fun g => funext fun i => by
    rcases i with i | j
    · rfl
    · induction j using Fin.cases <;> simp
  have hR : ∀ (f : Fin q ⊕ Fin (n + 1) → ℝ) (c : ℝ),
      turnMatrix 1 b *ᵥ snoc f c =
        cons ((fun i => f i + (c - b ⬝ᵥ f) * b i) ∘ moveLast q n) (b ⬝ᵥ f) := by
    intro f c
    rw [turnMatrix, ← mulVec_mulVec, hT,
      ← hsplit fun i => f i + (c - b ⬝ᵥ f) * b i, reflect_turnAxis_zero, cons_comp_moveLast,
      cons_snoc]
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · ext i k
    have hcol : (fun i => (turnMatrix 1 b * snocRow x.1.2.1) i k) =
        turnMatrix 1 b *ᵥ snoc (fun i => x.1.2.1 i k) 0 := by
      funext i
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
      rcases l with l | l
      · induction l using Fin.lastCases <;> simp
      · simp
    refine (congrFun hcol i).trans ?_
    rw [hR, show b ⬝ᵥ (fun i => x.1.2.1 i k) = if 0 = k then 1 else 0 from hB 0 k]
    change _ = consFrame (Matrix.of fun i j => x.1.2.1 (moveLast q n i) j.succ) i k
    induction k using Fin.cases with
    | zero =>
      rcases i with i | j
      · simp [hb]
      · induction j using Fin.cases <;> simp [hb]
    | succ k =>
      rw [if_neg (Fin.succ_ne_zero k).symm]
      rcases i with i | j
      · simp
      · induction j using Fin.cases <;> simp
  · change turnMatrix 1 b *ᵥ
      snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) =
        cons (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 (moveLast q n i) +
          (2 * (t : ℝ) - 1) * x.1.2.1 (moveLast q n i) 0) 0
    have h0 : b ⬝ᵥ (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) = 0 := by
      simp only [dotProduct, hb, mul_left_comm (x.1.2.1 _ 0), ← Finset.mul_sum, hv, mul_zero]
    rw [hR, h0]
    congr 1
    funext i
    simp [hb]

/-- The moved points are continuous in the stage, the time and the point. -/
theorem continuous_absorbTurn [TopologicalSpace P] :
    Continuous fun p : (I × I) × Disc P true q (n + 1) (n + 1) =>
      absorbTurn (p.1.1 : ℝ) p.1.2 p.2 := by
  have hraise : Continuous fun p : (I × I) × Disc P true q (n + 1) (n + 1) =>
      (raise p.1.2 p.2).1 :=
    continuous_subtype_val.comp
      (continuous_raise.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hb : Continuous fun p : (I × I) × Disc P true q (n + 1) (n + 1) =>
      fun i => p.2.1.2.1 i 0 :=
    continuous_pi fun i => (continuous_subtype_val.comp continuous_snd).snd.fst.matrix_elem i 0
  have haxis : ∀ r : (I × I) × Disc P true q (n + 1) (n + 1) → ℝ, Continuous r →
      Continuous fun p => turnAxis (r p) (fun i => p.2.1.2.1 i 0) := fun r hr =>
    continuous_snoc (continuous_pi fun i => ((continuous_const.sub hr).mul continuous_const).add
      (hr.mul ((continuous_apply i).comp hb))) continuous_const
  have hm : Continuous fun p : (I × I) × Disc P true q (n + 1) (n + 1) =>
      turnMatrix (p.1.1 : ℝ) fun i => p.2.1.2.1 i 0 :=
    (continuous_reflectMatrix (haxis _ continuous_const) fun _ =>
      turnAxis_dotProduct_ne_zero _ _).matrix_mul
      (continuous_reflectMatrix (haxis _ (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))) fun _ => turnAxis_dotProduct_ne_zero _ _)
  exact Continuous.subtype_mk (hraise.fst.prodMk
    ((hm.matrix_mul hraise.snd.fst).prodMk (hm.matrix_mulVec hraise.snd.snd))) _

end Disc

variable [MulAction Γ P] {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ}
  (hρ : ∀ γ, (ρ₁ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ))

include hρ in
/-- Absorbed points of equal classes have equal classes. -/
theorem Space.mk_absorb_rel (t : I) (a b : Disc P true q (n + 1) (n + 1) ⊕ Unit)
    (h : Rel ρ₁ a b) :
    Sum.elim (fun x => Space.mk ρ (Disc.absorb t x)) (fun _ => Space.base ρ) a =
      Sum.elim (fun x => Space.mk ρ (Disc.absorb t x)) (fun _ => Space.base ρ) b := by
  have hc : ∀ d : Disc P true q (n + 1) (n + 1) ⊕ Unit, IsCollapsed d →
      Sum.elim (fun x => Space.mk ρ (Disc.absorb t x)) (fun _ => Space.base ρ) d =
        Space.base ρ := by
    rintro (x | u) hd
    · refine Space.mk_eq_base ?_
      have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := hd
      rw [Disc.absorb_dotProduct, hx]
      ring
    · rfl
  rcases h with h | ⟨γ, rfl⟩
  · rw [hc a h.1, hc b h.2]
  · rcases a with x | u
    · exact ((congrArg (Space.mk ρ) (Disc.absorb_smul hρ t γ x)).trans (Space.mk_smul γ _)).symm
    · rfl

/-- The map back, one level up, of the stabilisation: the first vector of the frame becomes the
coordinate of a suspension. -/
noncomputable def absorbFirst [TopologicalSpace P] :
    C(I × Space ρ₁ P true (n + 1) q, Space ρ P true n (q + 1)) :=
  ⟨fun p => Quotient.lift (Sum.elim (fun x => Space.mk ρ (Disc.absorb p.1 x))
      fun _ => Space.base ρ) (Space.mk_absorb_rel hρ p.1) p.2, by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
    refine ((((Space.continuous_mk ρ).comp Disc.continuous_absorb).sumElim
      (continuous_const (y := Space.base ρ))).comp
        (Homeomorph.prodSumDistrib : I × (Disc P true q (n + 1) (n + 1) ⊕ Unit) ≃ₜ _).continuous
      ).congr ?_
    rintro ⟨t, x | u⟩ <;> rfl⟩

/-- The map back takes the base point to the base point. -/
theorem absorbFirst_base [TopologicalSpace P] (t : I) :
    absorbFirst hρ (t, (Space.base ρ₁ : Space ρ₁ P true (n + 1) q)) = Space.base ρ :=
  rfl

/-- The map back takes both ends of the time to the base point. -/
theorem absorbFirst_end [TopologicalSpace P] {t : I} (ht : t = 0 ∨ t = 1)
    (z : Space ρ₁ P true (n + 1) q) : absorbFirst hρ (t, z) = Space.base ρ := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine Space.mk_eq_base ?_
      rw [Disc.absorb_dotProduct]
      rcases ht with rfl | rfl <;> norm_num
    · rfl

/-- After stabilisation the map back is the suspension. -/
theorem absorbFirst_stab [TopologicalSpace P] (t : I) (z : Space ρ P true n q) :
    absorbFirst hρ (t, Space.stab (φ := MonoidHom.id Γ) hρ (f := id) (fun _ _ => rfl) z) =
      Space.structFun ρ (t, z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ) (Disc.absorb_stab t x)
    · rfl

include hρ in
/-- Moved points of equal classes have equal classes. -/
theorem Space.mk_absorbTurn_rel (p : I × I) (a b : Disc P true q (n + 1) (n + 1) ⊕ Unit)
    (h : Rel ρ₁ a b) :
    Sum.elim (fun x => Space.mk ρ₁ (Disc.absorbTurn (p.1 : ℝ) p.2 x))
        (fun _ => Space.base ρ₁) a =
      Sum.elim (fun x => Space.mk ρ₁ (Disc.absorbTurn (p.1 : ℝ) p.2 x))
        (fun _ => Space.base ρ₁) b := by
  have hc : ∀ d : Disc P true q (n + 1) (n + 1) ⊕ Unit, IsCollapsed d →
      Sum.elim (fun x => Space.mk ρ₁ (Disc.absorbTurn (p.1 : ℝ) p.2 x))
        (fun _ => Space.base ρ₁) d = Space.base ρ₁ := by
    rintro (x | u) hd
    · refine Space.mk_eq_base ?_
      have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := hd
      rw [Disc.absorbTurn_dotProduct, Disc.raise_dotProduct, hx]
      ring
    · rfl
  rcases h with h | ⟨γ, rfl⟩
  · rw [hc a h.1, hc b h.2]
  · rcases a with x | u
    · exact ((congrArg (Space.mk ρ₁) (Disc.absorbTurn_smul hρ _ p.2 γ x)).trans
        (Space.mk_smul γ _)).symm
    · rfl

/-- The homotopy from the suspension to the stabilisation of the map back. -/
noncomputable def absorbHomotopy [TopologicalSpace P] :
    C((I × I) × Space ρ₁ P true (n + 1) q, Space ρ₁ P true (n + 1) (q + 1)) :=
  ⟨fun p => Quotient.lift (Sum.elim (fun x => Space.mk ρ₁ (Disc.absorbTurn (p.1.1 : ℝ) p.1.2 x))
      fun _ => Space.base ρ₁) (Space.mk_absorbTurn_rel hρ p.1) p.2, by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
    refine ((((Space.continuous_mk ρ₁).comp Disc.continuous_absorbTurn).sumElim
      (continuous_const (y := Space.base ρ₁))).comp
        (Homeomorph.prodSumDistrib :
          (I × I) × (Disc P true q (n + 1) (n + 1) ⊕ Unit) ≃ₜ _).continuous).congr ?_
    rintro ⟨p, x | u⟩ <;> rfl⟩

/-- The homotopy begins at the suspension. -/
theorem absorbHomotopy_zero [TopologicalSpace P] (t : I) (z : Space ρ₁ P true (n + 1) q) :
    absorbHomotopy hρ ((0, t), z) = Space.structFun ρ₁ (t, z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ₁) (Disc.absorbTurn_zero t x)
    · rfl

/-- The homotopy ends at the stabilisation of the map back. -/
theorem absorbHomotopy_one [TopologicalSpace P] (t : I) (z : Space ρ₁ P true (n + 1) q) :
    absorbHomotopy hρ ((1, t), z) =
      Space.stab (φ := MonoidHom.id Γ) hρ (f := id) (fun _ _ => rfl) (absorbFirst hρ (t, z)) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ₁) (Disc.absorbTurn_one t x)
    · rfl

/-- The homotopy is constant at the base point and at both ends of the time. -/
theorem absorbHomotopy_fix [TopologicalSpace P] (s t : I) (z : Space ρ₁ P true (n + 1) q)
    (h : t = 0 ∨ t = 1 ∨ z = Space.base ρ₁) :
    absorbHomotopy hρ ((s, t), z) = Space.base ρ₁ := by
  rcases or_assoc.2 h with ht | rfl
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine Space.mk_eq_base ?_
        rw [Disc.absorbTurn_dotProduct, Disc.raise_dotProduct]
        rcases ht with rfl | rfl <;> norm_num
      · rfl
  · rfl

end Absorb

end StiefelThom

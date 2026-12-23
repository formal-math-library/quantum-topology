import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Canon.Lemmas.StableHomotopy.StabilisationInverse

/-!
# Moving the coordinates of the Thom spaces of trivial bundles

A matrix `M` with `Mᵀ M = 1` moves the frames and the vectors of the Thom spaces of the trivial
bundles, commuting with the group, and a continuous family of such matrices moves them
continuously. Two cases are used: the renaming that makes the last of the first `q + 1`
coordinates the first of the last `n + 1`, and the reflections that deform the exchange of these
two coordinates into the reversal of one of them.

## Main definitions

* `StiefelThom.Space.pushFamily`: the action of a family of matrices on the Thom spaces.
* `StiefelThom.moveMatrix`, `StiefelThom.exchangeMatrix`: the two cases.
-/

open Matrix
open scoped unitInterval

namespace StiefelThom

variable {Γ : Type} [Group Γ] {P : Type} {q n m q' n' : ℕ}

namespace Disc

/-- A point of the trivial bundle with its frame and vector moved by an isometry. -/
def push (M : Matrix (Fin q' ⊕ Fin n') (Fin q ⊕ Fin n) ℝ) (hM : Mᵀ * M = 1)
    (x : Disc P false q n m) : Disc P false q' n' m :=
  ⟨(x.1.1, M * x.1.2.1, M *ᵥ x.1.2.2), by
    refine ⟨?_, fun h => absurd h Bool.false_ne_true, ?_⟩
    · dsimp only
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, Matrix.one_mul, x.2.1]
    · dsimp only
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]
      exact x.2.2.2⟩

/-- Moving a point keeps the length of its vector. -/
theorem push_dotProduct {M : Matrix (Fin q' ⊕ Fin n') (Fin q ⊕ Fin n) ℝ} (hM : Mᵀ * M = 1)
    (x : Disc P false q n m) : (push M hM x).1.2.2 ⬝ᵥ (push M hM x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 := by
  change (M *ᵥ x.1.2.2) ⬝ᵥ (M *ᵥ x.1.2.2) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]

/-- Moving commutes with the group. -/
theorem push_smul [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin m) ℝ)
    {M : Matrix (Fin q' ⊕ Fin n') (Fin q ⊕ Fin n) ℝ} (hM : Mᵀ * M = 1) (γ : Γ)
    (x : Disc P false q n m) : push M hM (smul ρ γ x) = smul ρ γ (push M hM x) :=
  Subtype.ext (Prod.ext rfl (Prod.ext (Matrix.mul_assoc _ _ _).symm rfl))

end Disc

variable [TopologicalSpace P] [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin m) ℝ)
  {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]

/-- The classes moved by a continuous family of isometries. -/
def Space.pushFamily (M : C(T, Matrix (Fin q' ⊕ Fin n') (Fin q ⊕ Fin n) ℝ))
    (hM : ∀ t, (M t)ᵀ * M t = 1) : C(Space ρ P false n q × T, Space ρ P false n' q') :=
  ⟨Space.liftFamily ρ (fun x t => Space.mk ρ (Disc.push (M t) (hM t) x)) (Space.base ρ)
      (fun x t hx => Space.mk_eq_base ((Disc.push_dotProduct (hM t) x).trans hx))
      (fun γ x t => (congrArg (Space.mk ρ) (Disc.push_smul ρ (hM t) γ x)).trans
        (Space.mk_smul γ _)),
    Space.continuous_liftFamily ρ _ _ ((Space.continuous_mk ρ).comp (by
      have hval : Continuous fun p : Disc P false q n m × T => p.1.1 :=
        continuous_subtype_val.comp continuous_fst
      exact Continuous.subtype_mk (hval.fst.prodMk
        (((M.continuous.comp continuous_snd).matrix_mul hval.snd.fst).prodMk
          ((M.continuous.comp continuous_snd).matrix_mulVec hval.snd.snd))) _))⟩

section Move

omit [TopologicalSpace P] [MulAction Γ P] [TopologicalSpace T] [LocallyCompactSpace T]

/-- The matrix that renames the coordinates of `ℝ^{q+(n+1)}` as those of `ℝ^{(q+1)+n}`. -/
noncomputable def moveMatrix (q n : ℕ) :
    Matrix (Fin (q + 1) ⊕ Fin n) (Fin q ⊕ Fin (n + 1)) ℝ :=
  (1 : Matrix (Fin q ⊕ Fin (n + 1)) (Fin q ⊕ Fin (n + 1)) ℝ).submatrix (moveLast q n) id

/-- The renaming is an isometry. -/
theorem transpose_moveMatrix_mul (q n : ℕ) : (moveMatrix q n)ᵀ * moveMatrix q n = 1 := by
  rw [moveMatrix, transpose_submatrix, transpose_one, Matrix.submatrix_mul_equiv _ _ _ _ _,
    Matrix.one_mul, submatrix_id_id]

/-- The renaming of a vector. -/
theorem moveMatrix_mulVec (v : Fin q ⊕ Fin (n + 1) → ℝ) :
    moveMatrix q n *ᵥ v = v ∘ moveLast q n := by
  funext i
  simp [moveMatrix, mulVec, dotProduct, Matrix.one_apply]

/-- The column of a product is the product with the column. -/
theorem mul_apply_eq_mulVec {a b c : Type*} [Fintype b] (M : Matrix a b ℝ) (B : Matrix b c ℝ)
    (i : a) (k : c) : (M * B) i k = (M *ᵥ fun l => B l k) i :=
  rfl

/-- The vector in which the exchange reflects: from the difference of the two new coordinate
vectors at `c = 1` to the last one at `c = 0`. -/
def exchangeAxis (q n : ℕ) (c : ℝ) : Fin (q + 1) ⊕ Fin (n + 1) → ℝ :=
  snoc (cons (fun _ : Fin q ⊕ Fin n => (0 : ℝ)) c) (-1)

/-- The axis does not vanish. -/
theorem exchangeAxis_dotProduct (q n : ℕ) (c : ℝ) :
    exchangeAxis q n c ⬝ᵥ exchangeAxis q n c = c * c + 1 := by
  rw [exchangeAxis, snoc_dotProduct, cons_dotProduct]
  simp [dotProduct]

/-- The axis is not a null vector. -/
theorem exchangeAxis_ne (q n : ℕ) (c : ℝ) : exchangeAxis q n c ⬝ᵥ exchangeAxis q n c ≠ 0 := by
  rw [exchangeAxis_dotProduct]
  nlinarith [mul_self_nonneg c]

/-- The reflection that at `c = 1` exchanges the new coordinates and at `c = 0` reverses the last
one. -/
noncomputable def exchangeMatrix (q n : ℕ) (c : ℝ) :
    Matrix (Fin (q + 1) ⊕ Fin (n + 1)) (Fin (q + 1) ⊕ Fin (n + 1)) ℝ :=
  reflectMatrix (exchangeAxis q n c)

/-- The reflections are isometries. -/
theorem transpose_exchangeMatrix_mul (q n : ℕ) (c : ℝ) :
    (exchangeMatrix q n c)ᵀ * exchangeMatrix q n c = 1 :=
  transpose_reflectMatrix_mul (exchangeAxis_ne q n c)

/-- The reflections depend continuously on the parameter. -/
theorem continuous_exchangeMatrix (q n : ℕ) : Continuous (exchangeMatrix q n) :=
  continuous_reflectMatrix (continuous_snoc (continuous_cons continuous_const continuous_id)
    continuous_const) (exchangeAxis_ne q n)

/-- At `c = 1` the reflection exchanges the two new coordinates. -/
theorem exchangeMatrix_one (f : Fin q ⊕ Fin n → ℝ) (a z : ℝ) :
    exchangeMatrix q n 1 *ᵥ snoc (cons f a) z = snoc (cons f z) a := by
  have e : exchangeAxis q n 1 = Disc.turnAxis 0 (fun _ => 0) := by
    rw [Disc.turnAxis, exchangeAxis]
    congr 1
    funext i
    ring
  rw [exchangeMatrix, e, Disc.reflect_turnAxis_zero]

/-- At `c = 0` the reflection reverses the last coordinate. -/
theorem exchangeMatrix_zero (g : Fin q ⊕ Fin (n + 1) → ℝ) (z : ℝ) :
    exchangeMatrix q n 0 *ᵥ snoc g z = snoc g (-z) := by
  have e : exchangeAxis q n 0 = snoc (fun _ : Fin q ⊕ Fin (n + 1) => (0 : ℝ)) (-1) := by
    rw [exchangeAxis]
    congr 1
    funext i
    rcases i with i | j
    · rfl
    · induction j using Fin.cases <;> simp
  rw [exchangeMatrix, reflectMatrix_mulVec, e, snoc_dotProduct, snoc_dotProduct]
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp [dotProduct]; ring
    | cast i => simp
  · simp

end Move

end StiefelThom

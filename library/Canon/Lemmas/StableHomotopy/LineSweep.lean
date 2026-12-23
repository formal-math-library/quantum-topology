import Canon.Lemmas.StableHomotopy.StabilisationInverse
import Canon.Lemmas.StableHomotopy.ThomLoop
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Sweeping the line of a new coordinate onto the raised one

Putting a new coordinate in front of the first `q` and putting it after them differ by a cyclic
permutation of `q + 1` coordinates, which a path of orthogonal matrices joins to the identity or
to the reversal of the last coordinate. Such a path, combined with the change of the height
`(2t - 1)√(1 - |v|²)` over `v` into the height `2t - 1` over `√(1 - (2t - 1)²) v`, is a homotopy
from `insertLine` to the raising of the structure maps, or to that with the time reversed. It
commutes with the group and with stabilization.

## Main definitions

* `StiefelThom.leftBlock`: the matrix `diag(M, 1)` on the coordinates of `ℝ^{(q+1)+n}`.
* `StiefelThom.Disc.sweep`, `StiefelThom.Space.sweep`: the homotopy.

## Main statements

* `StiefelThom.exists_sweepPath`: the path of orthogonal matrices.
-/

open Matrix
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] {c : Bool} {q n : ℕ}

/-! ### Matrices on the first coordinates -/

/-- The matrix `diag(M, 1)` on the coordinates of `ℝ^{q+n}`, for a matrix `M` of size `q`. -/
def leftBlock (n : ℕ) (M : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q ⊕ Fin n) (Fin q ⊕ Fin n) ℝ :=
  fromBlocks M 0 0 1

theorem leftBlock_mulVec (M : Matrix (Fin q) (Fin q) ℝ) (f : Fin q ⊕ Fin n → ℝ) :
    leftBlock n M *ᵥ f = Sum.elim (M *ᵥ (f ∘ Sum.inl)) (f ∘ Sum.inr) := by
  rw [leftBlock, fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add, one_mulVec]

theorem transpose_leftBlock_mul {M : Matrix (Fin q) (Fin q) ℝ} (hM : Mᵀ * M = 1) :
    (leftBlock n M)ᵀ * leftBlock n M = 1 := by
  simp [leftBlock, fromBlocks_transpose, fromBlocks_multiply, hM]

/-- A matrix on the first coordinates commutes with putting one in front of the last ones. -/
theorem leftBlock_mulVec_cons (M : Matrix (Fin q) (Fin q) ℝ) (f : Fin q ⊕ Fin n → ℝ) (a : ℝ) :
    leftBlock (n + 1) M *ᵥ cons f a = cons (leftBlock n M *ᵥ f) a := by
  rw [leftBlock_mulVec, leftBlock_mulVec]
  funext i
  rcases i with i | j
  · rfl
  · induction j using Fin.cases <;> simp

/-- A matrix on the first coordinates takes coordinate vectors of the last ones to themselves. -/
theorem leftBlock_mul_consFrame (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    leftBlock (n + 1) M * consFrame A = consFrame (leftBlock n M * A) := by
  refine Matrix.transpose_injective (funext fun j => ?_)
  change leftBlock (n + 1) M *ᵥ (consFrame A)ᵀ j = (consFrame (leftBlock n M * A))ᵀ j
  induction j using Fin.cases with
  | zero =>
    rw [transpose_consFrame_zero, transpose_consFrame_zero, leftBlock_mulVec_cons]
    congr 1
    exact mulVec_zero _
  | succ j =>
    rw [transpose_consFrame_succ, transpose_consFrame_succ, leftBlock_mulVec_cons]
    rfl

theorem continuous_leftBlock {Y : Type*} [TopologicalSpace Y] {M : Y → Matrix (Fin q) (Fin q) ℝ}
    (hM : Continuous M) : Continuous fun y => leftBlock n (M y) := by
  unfold leftBlock
  exact hM.matrix_fromBlocks continuous_const continuous_const continuous_const

/-! ### The path of matrices -/

/-- The axis from the difference of two coordinate vectors to the last coordinate vector. -/
def swapAxis (i j : Fin (q + 1)) (r : ℝ) : Fin (q + 1) → ℝ :=
  (1 - r) • (Pi.single i 1 - Pi.single j 1) + r • Pi.single (Fin.last q) 1

theorem swapAxis_dotProduct_ne_zero {i j : Fin (q + 1)} (hij : i ≠ j) (r : ℝ) :
    swapAxis i j r ⬝ᵥ swapAxis i j r ≠ 0 := by
  intro h
  have h0 := dotProduct_self_eq_zero.1 h
  have hi := congrFun h0 i
  have hj := congrFun h0 j
  have hl := congrFun h0 (Fin.last q)
  simp only [swapAxis, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
    Pi.zero_apply, if_neg hij, if_neg hij.symm, if_true] at hi hj hl
  by_cases hil : i = Fin.last q
  · have hjl : j ≠ Fin.last q := fun e => hij (hil.trans e.symm)
    simp only [hil, if_true, hjl, if_false] at hi hj
    linarith
  · by_cases hjl : j = Fin.last q
    · simp only [hjl, if_true, hil, if_false] at hi hj
      linarith
    · simp only [hil, Ne.symm hil, Ne.symm hjl, if_false] at hi hl
      linarith

/-- The reflection in the difference of two coordinate vectors exchanges them. -/
theorem reflectMatrix_single_sub_mulVec {i j : Fin (q + 1)} (hij : i ≠ j) (v : Fin (q + 1) → ℝ) :
    reflectMatrix (Pi.single i 1 - Pi.single j 1) *ᵥ v = v ∘ Equiv.swap i j := by
  rw [reflectMatrix_mulVec]
  have e : ∀ f : Fin (q + 1) → ℝ, (Pi.single i 1 - Pi.single j 1) ⬝ᵥ f = f i - f j := fun f => by
    simp [sub_dotProduct]
  rw [e, e]
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [hij, hij.symm]; ring
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hki, hij]; ring
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne]

/-- A permutation of the coordinates is the start of a path of orthogonal matrices that ends at
the identity or at the reversal of the last coordinate. -/
theorem exists_permPath (π : Equiv.Perm (Fin (q + 1))) :
    ∃ M : C(I, Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), (∀ r, (M r)ᵀ * M r = 1) ∧
      (∀ v, M 0 *ᵥ v = v ∘ π) ∧
      (M 1 = 1 ∨ M 1 = reflectMatrix (Pi.single (Fin.last q) 1)) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨⟨fun _ => 1, continuous_const⟩, fun _ => by simp, fun v => by simp,
      Or.inl rfl⟩
  | swap_mul π i j hij ih =>
    obtain ⟨M, hM, h0, h1⟩ := ih
    have hD : reflectMatrix (Pi.single (Fin.last q) (1 : ℝ)) *
        reflectMatrix (Pi.single (Fin.last q) 1) = 1 := reflectMatrix_mul_self (by simp)
    refine ⟨⟨fun r => M r * reflectMatrix (swapAxis i j (r : ℝ)),
      M.continuous.matrix_mul (continuous_reflectMatrix ?_ fun r =>
        swapAxis_dotProduct_ne_zero hij _)⟩, fun r => ?_, fun v => ?_, ?_⟩
    · unfold swapAxis
      fun_prop
    · change (M r * _)ᵀ * (M r * _) = 1
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M r)ᵀ, hM, Matrix.one_mul,
        transpose_reflectMatrix_mul (swapAxis_dotProduct_ne_zero hij _)]
    · change (M 0 * reflectMatrix (swapAxis i j ((0 : I) : ℝ))) *ᵥ v = _
      rw [← mulVec_mulVec, h0, show swapAxis i j ((0 : I) : ℝ) = Pi.single i 1 - Pi.single j 1 by
        simp [swapAxis], reflectMatrix_single_sub_mulVec hij]
      rfl
    · change M 1 * reflectMatrix (swapAxis i j ((1 : I) : ℝ)) = 1 ∨
        M 1 * reflectMatrix (swapAxis i j ((1 : I) : ℝ)) = _
      rw [show swapAxis i j ((1 : I) : ℝ) = Pi.single (Fin.last q) 1 by simp [swapAxis]]
      rcases h1 with h1 | h1 <;> rw [h1]
      · exact Or.inr (Matrix.one_mul _)
      · exact Or.inl hD

/-- There is a path of orthogonal matrices from the one that puts the last of `q + 1` coordinates
in front of the others to the identity or to the reversal of the last coordinate. -/
theorem exists_sweepPath (q : ℕ) :
    ∃ M : C(I, Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), (∀ r, (M r)ᵀ * M r = 1) ∧
      (∀ (n : ℕ) (f : Fin q ⊕ Fin n → ℝ) (a : ℝ),
        leftBlock n (M 0) *ᵥ snoc f a = consLeft f a) ∧
      ((∀ (n : ℕ) (f : Fin q ⊕ Fin n → ℝ) (a : ℝ), leftBlock n (M 1) *ᵥ snoc f a = snoc f a) ∨
        ∀ (n : ℕ) (f : Fin q ⊕ Fin n → ℝ) (a : ℝ), leftBlock n (M 1) *ᵥ snoc f a =
            snoc f (-a)) := by
  obtain ⟨M, hM, h0, h1⟩ :=
    exists_permPath ((finSuccEquiv q).trans (finSuccEquiv' (Fin.last q)).symm)
  refine ⟨M, hM, fun n f a => ?_, h1.imp (fun h n f a => ?_) fun h n f a => ?_⟩
  · rw [leftBlock_mulVec, h0]
    funext i
    rcases i with i | j
    · induction i using Fin.cases with
      | zero => simp
      | succ i => simp [Fin.succAbove_last]
    · simp
  · rw [h, leftBlock, fromBlocks_one, one_mulVec]
  · rw [leftBlock_mulVec, h, reflectMatrix_mulVec]
    funext i
    rcases i with i | j
    · induction i using Fin.lastCases with
      | last => simp; ring
      | cast i => simp
    · simp

/-! ### The homotopy -/

/-- For `0 ≤ r ≤ 1` the number `1 - r (2t - 1)²` is not negative. -/
theorem zero_le_one_sub_mul_sq (r t : I) : 0 ≤ 1 - (r : ℝ) * (2 * (t : ℝ) - 1) ^ 2 := by
  have h : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
  nlinarith [r.2.1, r.2.2, sq_nonneg (2 * (t : ℝ) - 1)]

/-- The point at the time `r` of the sweep: the coordinates moved by `diag(M, 1)` of the point
`(p, A, (√(1 - r s²) v, s √(1 - (1 - r) |v|²)))` one level up, for `s = 2t - 1`. -/
def Disc.sweep (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (hM : Mᵀ * M = 1) (r t : I)
    (x : Disc P c q n n) : Disc P c (q + 1) n n :=
  ⟨(x.1.1, leftBlock n M * snocRow x.1.2.1,
    leftBlock n M *ᵥ snoc (√(1 - (r : ℝ) * (2 * (t : ℝ) - 1) ^ 2) • x.1.2.2)
      ((2 * (t : ℝ) - 1) * √(1 - (1 - (r : ℝ)) * (x.1.2.2 ⬝ᵥ x.1.2.2)))), by
    refine ⟨?_, fun hc => ?_, ?_⟩
    · dsimp only
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (leftBlock n M),
        transpose_leftBlock_mul hM, Matrix.one_mul, transpose_snocRow_mul_snocRow, x.2.1]
    · dsimp only
      rw [mulVec_mulVec, transpose_mul, Matrix.mul_assoc, transpose_leftBlock_mul hM,
        Matrix.mul_one, transpose_snocRow_mulVec_snoc, mulVec_smul, x.2.2.1 hc, smul_zero]
    · dsimp only
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_leftBlock_mul hM,
        one_mulVec]
      have hr : 0 ≤ 1 - (1 - (r : ℝ)) * (x.1.2.2 ⬝ᵥ x.1.2.2) := by
        nlinarith [r.2.1, r.2.2, x.2.2.2,
            (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.1.2.2 i) : 0 ≤ x.1.2.2 ⬝ᵥ x.1.2.2)]
      rw [snoc_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt (zero_le_one_sub_mul_sq r t), mul_mul_mul_comm,
        Real.mul_self_sqrt hr]
      nlinarith [t.2.1, t.2.2, x.2.2.2, mul_nonneg (sub_nonneg.2 x.2.2.2)
        (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))]⟩

/-- The square length of the vector of the sweep does not depend on its time:
`(1 - s²) |v|² + s²` for `s = 2t - 1`. -/
theorem Disc.sweep_dotProduct {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hM : Mᵀ * M = 1)
    (r t : I) (x : Disc P c q n n) :
    (Disc.sweep M hM r t x).1.2.2 ⬝ᵥ (Disc.sweep M hM r t x).1.2.2 =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * (x.1.2.2 ⬝ᵥ x.1.2.2) + (2 * (t : ℝ) - 1) ^ 2 := by
  change (leftBlock n M *ᵥ _) ⬝ᵥ (leftBlock n M *ᵥ _) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_leftBlock_mul hM, one_mulVec]
  have hr : 0 ≤ 1 - (1 - (r : ℝ)) * (x.1.2.2 ⬝ᵥ x.1.2.2) := by
    nlinarith [r.2.1, r.2.2, x.2.2.2,
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.1.2.2 i) : 0 ≤ x.1.2.2 ⬝ᵥ x.1.2.2)]
  rw [snoc_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt (zero_le_one_sub_mul_sq r t), mul_mul_mul_comm,
    Real.mul_self_sqrt hr]
  ring

theorem Disc.sweep_isCollapsed {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hM : Mᵀ * M = 1)
    (r t : I) (x : Disc P c q n n) (h : t = 0 ∨ t = 1 ∨ x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    (Disc.sweep M hM r t x).1.2.2 ⬝ᵥ (Disc.sweep M hM r t x).1.2.2 = 1 := by
  rw [Disc.sweep_dotProduct]
  rcases h with rfl | rfl | h
  · norm_num
  · norm_num
  · rw [h]; ring

theorem Disc.sweep_smul [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin n) ℝ)
    {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hM : Mᵀ * M = 1) (r t : I) (γ : Γ)
    (x : Disc P c q n n) :
    Disc.sweep M hM r t (Disc.smul ρ γ x) = Disc.smul ρ γ (Disc.sweep M hM r t x) :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    ((congrArg (leftBlock n M * ·) (snocRow_mul _ _).symm).trans
        (Matrix.mul_assoc _ _ _).symm) rfl))

/-- The sweep commutes with stabilization. -/
theorem Disc.sweep_stab {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hM : Mᵀ * M = 1) (g : P → P')
    (r t : I) (x : Disc P c q n n) :
    Disc.sweep M hM r t (Disc.stab g x) = Disc.stab g (Disc.sweep M hM r t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show leftBlock (n + 1) M * snocRow (consFrame x.1.2.1) =
      consFrame (leftBlock n M * snocRow x.1.2.1)
    rw [← consFrame_snocRow, leftBlock_mul_consFrame]
  · show leftBlock (n + 1) M *ᵥ snoc (√_ • cons x.1.2.2 0)
        (_ * √(1 - _ * (cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0))) =
      cons (leftBlock n M *ᵥ _) 0
    rw [← leftBlock_mulVec_cons, cons_dotProduct, mul_zero, add_zero, cons_snoc]
    refine congrArg (leftBlock (n + 1) M *ᵥ ·) (congrArg (snoc · _) (funext fun i => ?_))
    rcases i with i | j
    · rfl
    · induction j using Fin.cases <;> simp

/-- Where the matrix puts the last coordinate in front, the sweep starts at `insertLine`. -/
theorem Disc.sweep_zero {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hM : Mᵀ * M = 1)
    (h : ∀ (f : Fin q ⊕ Fin n → ℝ) (a : ℝ), leftBlock n M *ᵥ snoc f a = consLeft f a) (t : I)
    (x : Disc P c q n n) : Disc.sweep M hM 0 t x = Disc.insertLine t x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · refine Matrix.transpose_injective (funext fun j => ?_)
    show leftBlock n M *ᵥ (snocRow x.1.2.1)ᵀ j = (consLeftFrame x.1.2.1)ᵀ j
    rw [transpose_snocRow, h, transpose_consLeftFrame]
  · show leftBlock n M *ᵥ _ = consLeft x.1.2.2 (lineHeight t x.1.2.2)
    rw [h]
    simp [lineHeight]

/-- Where the matrix fixes or reverses the last coordinate, the sweep ends at the raising, at the
same or the reversed time. -/
theorem Disc.sweep_one {M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hM : Mᵀ * M = 1) {t u : I}
    {ε : ℝ} (h : ∀ (f : Fin q ⊕ Fin n → ℝ) (a : ℝ), leftBlock n M *ᵥ snoc f a = snoc f (ε * a))
    (hu : 2 * (u : ℝ) - 1 = ε * (2 * (t : ℝ) - 1)) (hε : ε * ε = 1) (x : Disc P c q n n) :
    Disc.sweep M hM 1 t x = Disc.raise u x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · refine Matrix.transpose_injective (funext fun j => ?_)
    show leftBlock n M *ᵥ (snocRow x.1.2.1)ᵀ j = (snocRow x.1.2.1)ᵀ j
    rw [transpose_snocRow, h, mul_zero]
  · show leftBlock n M *ᵥ _ =
      snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (u : ℝ) - 1)
    rw [h, hu, mul_pow, sq ε, hε, one_mul]
    simp [Pi.smul_def]

theorem Disc.continuous_sweep [TopologicalSpace P]
    (M : C(I, Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) (hM : ∀ r, (M r)ᵀ * M r = 1) :
    Continuous fun p : (I × I) × Disc P c q n n =>
      Disc.sweep (M p.1.1) (hM p.1.1) p.1.1 p.1.2 p.2 := by
  have hval : Continuous fun p : (I × I) × Disc P c q n n => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hr : Continuous fun p : (I × I) × Disc P c q n n => (p.1.1 : ℝ) := by fun_prop
  have ht : Continuous fun p : (I × I) × Disc P c q n n => 2 * (p.1.2 : ℝ) - 1 := by fun_prop
  have hB : Continuous fun p : (I × I) × Disc P c q n n => leftBlock n (M p.1.1) :=
    continuous_leftBlock (M.continuous.comp (continuous_fst.comp continuous_fst))
  exact Continuous.subtype_mk (hval.fst.prodMk
    ((hB.matrix_mul (continuous_snocRow.comp hval.snd.fst)).prodMk (hB.matrix_mulVec
      (continuous_snoc
        ((Real.continuous_sqrt.comp (continuous_const.sub (hr.mul (ht.pow 2)))).smul hval.snd.snd)
        (ht.mul (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_const.sub hr).mul (hval.snd.snd.dotProduct hval.snd.snd))))))))) _

variable [MulAction Γ P] [MulAction Γ' P']
  (M : C(I, Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) (hM : ∀ r, (M r)ᵀ * M r = 1)

/-- The sweep on the Thom spaces, at the time `p.1` and the height `p.2`. -/
def Space.sweep (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (p : (I × I) × Space ρ P c n q) :
    Space ρ P c n (q + 1) :=
  Quotient.map' (Sum.map (Disc.sweep (M p.1.1) (hM p.1.1) p.1.1 p.1.2) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [Disc.sweep_isCollapsed (hM _) _ _ x (Or.inr (Or.inr h.1)), trivial]
      · rcases b with x | u
        exacts [Disc.sweep_isCollapsed (hM _) _ _ x (Or.inr (Or.inr h.2)), trivial]
    · refine Or.inr ⟨γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Disc.sweep_smul ρ (hM _) _ _ γ x).symm
      · rfl) p.2

theorem Space.sweep_eq_base (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (r t : I) (z : Space ρ P c n q)
    (h : z = Space.base ρ ∨ t ∈ ({0, 1} : Set I)) :
    Space.sweep M hM ρ ((r, t), z) = Space.base ρ := by
  rcases h with rfl | h
  · rfl
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine Space.mk_eq_base (Disc.sweep_isCollapsed _ r t x ?_)
      rcases h with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · rfl

/-- The sweep commutes with stabilization. -/
theorem Space.sweep_stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ))
    {g : P → P'} (hg : ∀ γ p, g (γ • p) = φ γ • g p) (p : I × I) (z : Space ρ P c n q) :
    Space.sweep M hM ρ' (p, Space.stab hρ hg z) =
      Space.stab hρ hg (Space.sweep M hM ρ (p, z)) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Disc.sweep_stab (hM p.1) g p.1 p.2 x)
    · rfl

variable [TopologicalSpace P]

theorem Space.continuous_sweep (ρ : Γ →* orthogonalGroup (Fin n) ℝ) :
    Continuous (Space.sweep M hM ρ : (I × I) × Space ρ P c n q → Space ρ P c n (q + 1)) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  refine (continuous_quotient_mk'.comp (((Disc.continuous_sweep M hM).sumMap continuous_snd).comp
    (Homeomorph.prodSumDistrib :
      (I × I) × (Disc P c q n n ⊕ Unit) ≃ₜ _).continuous)).congr ?_
  rintro ⟨p, x | u⟩ <;> rfl

end StiefelThom

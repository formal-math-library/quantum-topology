/-
The resolution at all blocks and the value at the crossings, without gradings.
-/
import Canon.Lemmas.Dowlin.Family.Crossing
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The resolution and the value at the crossings

At every block two of the three slots of a resolution form a contractible piece and the third
carries the value at the choice of the crossing, so for every family the resolution at all blocks
is homotopy equivalent to the value at the crossings, by matrices over the ring of the family
(`FarTopology.KH.matrixEquiv_total_value`).  Such equivalences pass to every ring under it
(`FarTopology.KH.MatrixEquiv.map`).

## Main declarations

* `FarTopology.KH.MatrixEquiv`, `FarTopology.KH.MatrixEquiv.homotopyEquivalence`.
* `FarTopology.KH.matrixEquiv_total_value`.
-/

open Function Matrix

noncomputable section

namespace FarTopology.KH

open Dowlin MvPolynomial

variable {R R' : Type*} [CommRing R] [CommRing R'] {α β γ : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Two square matrices, acting on row vectors, are homotopy equivalent by matrices. -/
def MatrixEquiv (M : Matrix α α R) (N : Matrix β β R) : Prop :=
  ∃ (P : Matrix α β R) (Q : Matrix β α R) (h : Matrix α α R) (h' : Matrix β β R),
    M * P = P * N ∧ Q * M = N * Q ∧ P * Q = 1 + (h * M + M * h) ∧ Q * P = 1 + (h' * N + N * h')

namespace MatrixEquiv

variable {L : Matrix α α R} {M : Matrix β β R} {N : Matrix γ γ R}

/-- The composite of two equivalences. -/
theorem trans (h₁ : MatrixEquiv L M) (h₂ : MatrixEquiv M N) : MatrixEquiv L N := by
  obtain ⟨P, Q, h, h', e₁, e₂, e₃, e₄⟩ := h₁
  obtain ⟨P', Q', k, k', f₁, f₂, f₃, f₄⟩ := h₂
  refine ⟨P * P', Q' * Q, h + P * k * Q, k' + Q' * h' * P', ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, e₁, Matrix.mul_assoc, f₁, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, e₂, ← Matrix.mul_assoc, f₂, Matrix.mul_assoc]
  · calc P * P' * (Q' * Q) = P * (P' * Q') * Q := by simp only [Matrix.mul_assoc]
      _ = P * Q + (P * k * (M * Q) + P * M * (k * Q)) := by
        rw [f₃]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
        rw [← e₁, ← e₂, e₃]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
  · calc Q' * Q * (P * P') = Q' * (Q * P) * P' := by simp only [Matrix.mul_assoc]
      _ = Q' * P' + (Q' * h' * (M * P') + Q' * M * (h' * P')) := by
        rw [e₄]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [f₂, f₁, f₄]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel

/-- A renaming of the indices. -/
theorem submatrix (e : α ≃ β) (M : Matrix β β R) : MatrixEquiv (M.submatrix e e) M := by
  refine ⟨(1 : Matrix β β R).submatrix e id, (1 : Matrix β β R).submatrix id e, 0, 0, ?_, ?_, ?_,
    ?_⟩
  · refine Matrix.ext fun x y => ?_
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm y) (fun b _ hb => if_neg fun hy => hb (by simp [← hy]))
      (by simp)]
    simp
  · refine Matrix.ext fun x y => ?_
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm x) (fun b _ hb => if_neg fun hx => hb (by simp [hx]))
      (by simp)]
    simp
  · rw [← submatrix_mul _ _ e id e bijective_id, Matrix.one_mul, submatrix_one_equiv]
    simp
  · rw [← submatrix_mul _ _ id e id e.bijective, Matrix.one_mul]
    simp

/-- A change of rings. -/
theorem map {M' : Matrix α α R} (h : MatrixEquiv M' M) (φ : R →+* R') :
    MatrixEquiv (M'.map φ) (M.map φ) := by
  obtain ⟨P, Q, k, k', e₁, e₂, e₃, e₄⟩ := h
  refine ⟨P.map φ, Q.map φ, k.map φ, k'.map φ, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, e₁, Matrix.map_mul]
  · rw [← Matrix.map_mul, e₂, Matrix.map_mul]
  · rw [← Matrix.map_mul, e₃, Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ),
      Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, e₄, Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ),
      Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- The homotopy equivalence on row vectors. -/
theorem homotopyEquivalence {M' : Matrix α α R} (h : MatrixEquiv M' M) :
    Nonempty (LinearMap.HomotopyEquivalence (Matrix.vecMulLinear M') (Matrix.vecMulLinear M)) := by
  obtain ⟨P, Q, k, k', e₁, e₂, e₃, e₄⟩ := h
  exact ⟨{
    toMap := P.vecMulLinear
    invMap := Q.vecMulLinear
    homotopy := k.vecMulLinear
    homotopy' := k'.vecMulLinear
    toMap_comm := fun v => by simp [vecMul_vecMul, e₁]
    invMap_comm := fun v => by simp [vecMul_vecMul, e₂]
    invMap_toMap := fun v => by simp [vecMul_vecMul, e₃, vecMul_add]
    toMap_invMap := fun v => by simp [vecMul_vecMul, e₄, vecMul_add] }⟩

/-- A contractible piece that receives is split off. -/
theorem split_left (f t E : Matrix α α R) (hE : f * E = E * t) :
    MatrixEquiv (fromBlocks f (fromCols 0 E) 0 (fromBlocks t 1 0 (-t))) f :=
  ⟨fromRows 1 0, fromCols 1 (fromCols (-E) 0), fromBlocks 0 0 0 (fromBlocks 0 0 (-1) 0), 0, by
    refine Matrix.ext fun x y => ?_
    rcases x with x | x | x <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply], by
    simp only [fromCols_mul_fromBlocks, mul_fromCols, Matrix.neg_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, neg_zero, add_zero, hE]
    ext x (y | y | y) <;> simp, by
    rw [fromRows_mul_fromCols, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_multiply, ← fromBlocks_one]
    simp [fromBlocks_add, fromCols_mul_fromBlocks, ← fromBlocks_one], by
    simp [fromCols_mul_fromRows]⟩

/-- A contractible piece that sends is split off. -/
theorem split_right (f t E : Matrix α α R) (hE : f * E = E * t) :
    MatrixEquiv (fromBlocks (fromBlocks (-f) 1 0 f) (fromRows E 0) 0 t) t :=
  ⟨fromRows (fromRows 0 (-E)) 1, fromCols 0 1, fromBlocks (fromBlocks 0 0 (-1) 0) 0 0 0, 0, by
    simp only [fromBlocks_mul_fromRows, fromRows_mul, Matrix.neg_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, zero_add, hE]
    ext ((x | x) | x) y <;> simp, by
    refine Matrix.ext fun x y => ?_
    rcases y with (y | y) | y <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply], by
    rw [fromRows_mul_fromCols, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_multiply, ← fromBlocks_one]
    simp [fromBlocks_add, fromBlocks_mul_fromRows, ← fromBlocks_one], by
    simp [fromCols_mul_fromRows]⟩

end MatrixEquiv

section Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Dowlin.Family R m ι) (κ : R) (c : Fin m → Bool)

/-- **One resolution step is an equivalence of values.** -/
theorem matrixEquiv_value_res (j : Fin m) :
    MatrixEquiv ((F.res κ j (c j)).value κ c) (F.value κ c) := by
  set ev := MvPolynomial.eval ((F.res κ j (c j)).valuePoint κ c)
  set W := (F.res κ j (c j)).value κ c with hW
  have hblocks : ∀ (p q : Fin 3 × ι), W p q =
      ((F.slotMatrix κ j c (c j) p.1 q.1).map ev) p.2 q.2 := fun p q => rfl
  set f := (F.evalMat κ j c false).map ev
  set t := (F.evalMat κ j c true).map ev
  set E := (F.edgeMap κ j c).map ev
  have hE : f * E = E * t := by
    rw [← Matrix.map_mul, F.evalMat_mul_edgeMap, Matrix.map_mul]
  have he : (F.evalMat κ j c (c j)).map ev = F.value κ c := by
    rw [F.map_eval_evalMat κ c j (c j) (c j), Function.update_eq_self]
  cases hs : c j
  · rw [hs] at he hblocks
    rw [← he]
    refine MatrixEquiv.trans ?_ (MatrixEquiv.split_left f t E hE)
    convert MatrixEquiv.submatrix (Family.slotSplitFalse ι) _ using 1
    refine Matrix.ext fun x y => ?_
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    rw [hblocks]
    fin_cases a <;> fin_cases b <;>
      simp [Family.slotSplitFalse, Family.slotMatrix, f, t, E, Matrix.one_apply, apply_ite ev]
  · rw [hs] at he hblocks
    rw [← he]
    refine MatrixEquiv.trans ?_ (MatrixEquiv.split_right f t E hE)
    convert MatrixEquiv.submatrix (Family.slotSplitTrue ι) _ using 1
    refine Matrix.ext fun x y => ?_
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    rw [hblocks]
    fin_cases a <;> fin_cases b <;>
      simp [Family.slotSplitTrue, Family.slotMatrix, f, t, E, Matrix.one_apply, apply_ite ev]

/-- The resolution of the first blocks has the value at the crossings up to equivalence. -/
theorem matrixEquiv_value_resUpTo : ∀ (k : ℕ) (h : k ≤ m),
    MatrixEquiv ((F.resUpTo κ c k h).value κ c) (F.value κ c)
  | 0, _ => MatrixEquiv.submatrix (Equiv.uniqueProd ι (Fin 0 → Fin 3)) (F.value κ c)
  | k + 1, h => ((MatrixEquiv.submatrix (Family.slotsEquiv k ι).symm _).trans
      (matrixEquiv_value_res _ κ c ⟨k, h⟩)).trans
        (matrixEquiv_value_resUpTo k (Nat.le_of_succ_le h))

/-- **The resolution at all blocks is equivalent to the value at the crossings.** -/
theorem matrixEquiv_total_value : MatrixEquiv (F.total κ c) (F.value κ c) := by
  have h0 : (F.resUpTo κ c m le_rfl).valuePoint κ c = 0 := funext fun i => by
    simp [Family.valuePoint, Family.slope_resUpTo]
  have h := matrixEquiv_value_resUpTo F κ c m le_rfl
  rwa [Family.value, h0, MvPolynomial.eval_zero] at h

end Family

end FarTopology.KH

end

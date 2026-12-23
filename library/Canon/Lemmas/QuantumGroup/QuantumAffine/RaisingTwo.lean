/-
A two-dimensional module of quantum affine sl(2) at a fourth root of unity with no lowering.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo

/-!
# A raising module of quantum affine `sl(2)`

For a Cartan datum on one index and `v = q ^ d` with `v² = -1`, the matrices `x^+_r = E`,
`x^-_r = 0`, `k = diag (1, -1)`, `h_r = 0`, `c^{1/2} = 1` satisfy Drinfeld's relations.

* `raisingTwoRep`: this representation.
-/

namespace QuantumGroup

namespace QuantumAffine

open Matrix

variable {C : CartanDatum (Fin 1)} {q : ℂˣ}

/-- The values of the representation on the generators. -/
def raisingTwoGen : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ
  | .inl (s, _, _) => if s = 1 then !![0, 1; 0, 0] else 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => Matrix.diagonal ![1, -1]
  | .inr (.inr (.inr _)) => 1

/-- The powers of the central generator act as `1`. -/
theorem raisingTwo_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ raisingTwoGen (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [raisingTwoGen]

/-- The Cartan–Drinfeld elements act by `diag (1, -1)` in degree `0` and by zero otherwise. -/
theorem raisingTwo_freePhi (s : ℤˣ) (i : Fin 1) (n : ℤ) :
    FreeAlgebra.lift ℂ raisingTwoGen (freePhi C q s i n) =
      if n = 0 then Matrix.diagonal ![1, -1] else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, raisingTwoGen]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) →
          expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega)
        (fun m => by split <;> simp [freeH, raisingTwoGen]), mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

variable (hv : (qPow C q 0 : ℂ) ^ 2 = -1)

include hv in
/-- The values respect Drinfeld's relations. -/
theorem raisingTwoGen_rel (u w : FreeAlgebra ℂ (Gen (Fin 1))) (h : Rel C q u w) :
    FreeAlgebra.lift ℂ raisingTwoGen u = FreeAlgebra.lift ℂ raisingTwoGen w := by
  have hc : C.cartan 0 0 = 2 := C.cartan_diag 0
  have hsq : qPow C q 0 ^ (2 : ℤ) = -1 := Units.ext (by simpa using hv)
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, raisingTwoGen]
  · simp [freeC, raisingTwoGen]
  · ext p p'
    fin_cases p <;> fin_cases p' <;> simp [freeK, raisingTwoGen]
  · simp [Fin.eq_zero i, Fin.eq_zero j]
  · simp [freeH, raisingTwoGen]
  · simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeK, freeX, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, raisingTwoGen]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [Units.val_one, one_mul, hsq]
      ext p p'
      fin_cases p <;> fin_cases p' <;> simp [Matrix.vecMul_diagonal]
    · simp
  · split <;> simp [freeH, raisingTwoGen, raisingTwo_freeCPow]
  · have h0 : qInt (qPow C q 0) ((r : ℤ) * 2) = 0 := by
      have hne : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0 := by
        intro e
        rw [Units.val_inv_eq_inv_val, sub_eq_zero] at e
        have := congrArg (fun z => z * (qPow C q 0 : ℂ)) e
        simp only [inv_mul_cancel₀ (qPow C q 0).ne_zero, ← pow_two, hv] at this
        norm_num at this
      refine (mul_eq_zero.1 ?_).resolve_left hne
      rw [sub_inv_mul_qInt, neg_mul_eq_neg_mul, mul_comm (r : ℤ), mul_comm (-(r : ℤ)), zpow_mul,
        zpow_mul, hsq, _root_.zpow_neg, sub_eq_zero]
      congr 1
      rw [← _root_.inv_zpow]
      simp
    simp [Fin.eq_zero i, Fin.eq_zero j, hc, freeH, freeX, raisingTwoGen, h0]
  · simp only [freeX, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, raisingTwoGen]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  · simp only [freeX, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, raisingTwoGen,
      raisingTwo_freeCPow, raisingTwo_freePhi, one_mul, sub_self, smul_zero]
    simp
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

variable (C q) in
/-- The raising module, as an algebra map into two by two matrices. -/
noncomputable def raisingTwoRep : QuantumAffine C q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  lift raisingTwoGen (raisingTwoGen_rel hv)

end QuantumAffine

end QuantumGroup

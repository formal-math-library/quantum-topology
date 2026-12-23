/-
A one-dimensional representation in which the k_i act by -1.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial

/-!
# The representation with `k_i = -1`

* `signWeightHom C q`: the algebra map to `ℂ` with `x, h ↦ 0`, `k ↦ -1` and `c^{1/2} ↦ 1`;
* `signWeightEnd C q`: the same as endomorphisms of `ℂ`.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The values of the representation. -/
def signWeightGen : Gen I → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr _)) => 1

/-- The central powers `c^{n/2}` act by `1`. -/
theorem signWeight_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (signWeightGen (I := I)) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [signWeightGen]

/-- The Cartan–Drinfeld elements act by `-δ_{n,0}`. -/
theorem signWeight_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (signWeightGen (I := I)) (freePhi C q s i n) = if n = 0 then -1 else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, signWeightGen]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → ℂ) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) → expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega)
        (fun m => by split <;> simp [freeH, signWeightGen]), mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The representation `x, h ↦ 0`, `k ↦ -1`, `c^{1/2} ↦ 1`. -/
noncomputable def signWeightHom : QuantumAffine C q →ₐ[ℂ] ℂ :=
  lift (signWeightGen (I := I)) (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, signWeightGen]
    · simp [mul_comm]
    · simp [freeK, signWeightGen]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [freeX, signWeightGen]
    · split <;> simp [freeH, signWeightGen, signWeight_freeCPow]
    · simp [freeH, freeX, signWeightGen]
    · simp [freeX, signWeightGen]
    · simp [freeX, signWeightGen, signWeight_freePhi, signWeight_freeCPow]
    · simp [freeX, signWeightGen]
    · simp [freeSerre, freeX, signWeightGen])

/-- The representation as endomorphisms of `ℂ`. -/
noncomputable def signWeightEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lmul ℂ ℂ).comp (signWeightHom C q)

end QuantumAffine

end QuantumGroup

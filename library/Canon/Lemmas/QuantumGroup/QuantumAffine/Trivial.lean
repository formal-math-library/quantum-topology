/-
The trivial representation of the quantum affine algebra, and the modules of the examples.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The trivial representation and the evaluation module

* `trivialHom C q`: the algebra map to `ℂ` with `x, h ↦ 0` and `k, c^{1/2} ↦ 1`;
* `trivialEnd C q`, `evalEnd C q a hv`: the same two representations on `ℂ` and on `Fin 2 → ℂ`,
  as maps into endomorphisms.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The values of the trivial representation. -/
def trivialGen : Gen I → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 1

/-- The central powers act by `1`. -/
theorem trivial_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (trivialGen (I := I)) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [trivialGen]

/-- The Cartan–Drinfeld elements act by `δ_{n,0}`. -/
theorem trivial_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (trivialGen (I := I)) (freePhi C q s i n) = if n = 0 then 1 else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, trivialGen]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → ℂ) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) → expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega)
        (fun m => by split <;> simp [freeH, trivialGen]), mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The trivial representation: `x, h ↦ 0` and `k, c^{1/2} ↦ 1`. -/
noncomputable def trivialHom : QuantumAffine C q →ₐ[ℂ] ℂ :=
  lift (trivialGen (I := I)) (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, trivialGen]
    · simp [mul_comm]
    · simp [freeK, trivialGen]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [freeX, trivialGen]
    · split <;> simp [freeH, trivialGen, trivial_freeCPow]
    · simp [freeH, freeX, trivialGen]
    · simp [freeX, trivialGen]
    · simp [freeX, trivialGen, trivial_freePhi, trivial_freeCPow]
    · simp [freeX, trivialGen]
    · simp [freeSerre, freeX, trivialGen])

/-- The trivial representation on any space. -/
noncomputable def trivialEndOn (M : Type*) [AddCommGroup M] [Module ℂ M] :
    QuantumAffine C q →ₐ[ℂ] Module.End ℂ M :=
  (Algebra.ofId ℂ (Module.End ℂ M)).comp (trivialHom C q)

/-- The trivial representation on `ℂ`. -/
noncomputable def trivialEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lmul ℂ ℂ).comp (trivialHom C q)

end QuantumAffine

namespace QuantumAffine

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)
  (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The evaluation module of quantum affine `sl(2)`, on `Fin 2 → ℂ`. -/
noncomputable def evalEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom.comp (evalRep C q a hv)

/-- An element acts on the evaluation module by its matrix. -/
theorem evalEnd_apply (z : QuantumAffine C q) (w : Fin 2 → ℂ) :
    evalEnd C q a hv z w = (evalRep C q a hv z).mulVec w :=
  rfl

end QuantumAffine

end QuantumGroup

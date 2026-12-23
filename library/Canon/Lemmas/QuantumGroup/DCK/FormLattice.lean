/-
The De Concini–Kac form as a lattice in the generic quantum group.
-/
import Canon.Lemmas.QuantumGroup.DCK.FormFree
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Mathlib.Data.Complex.Basic

/-!
# The De Concini–Kac form as a lattice

* `Uq.exists_smul_mem_deConciniKacForm`: every element of the generic quantum group has a nonzero
  Laurent polynomial multiple in the form `U_A`, so `U_A` spans it over the rational functions.
* `Uq.smul_ne_E_sq_of_mem_deConciniKacForm`: for quantum `sl₂` over `ℂ` the divided power
  `E² / (v + v⁻¹)` is not in `U_A`.
-/

noncomputable section

open Matrix

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- Every element of the generic quantum group has a nonzero Laurent polynomial multiple in the
De Concini–Kac form. -/
theorem exists_smul_mem_deConciniKacForm (k : Type*) [Field k] (R : LatticeDatum C Λ)
    (x : Uq (RatFunc k) (genericParameter k) R) :
    ∃ c ∈ laurentSubalgebra k k, c ≠ 0 ∧ c • x ∈ deConciniKacForm k k R := by
  obtain ⟨y, rfl⟩ := mk_surjective (k := RatFunc k) (q := genericParameter k) (R := R) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    obtain ⟨c, hc, hc0, h⟩ :=
      exists_common_mul_mem_laurentSubalgebra (Set.finite_singleton r)
    refine ⟨c, hc, hc0, ?_⟩
    rw [AlgHom.commutes, Algebra.smul_def, ← map_mul]
    exact (deConciniKacForm k k R).algebraMap_mem ⟨c * r, h r rfl⟩
  | grade1 a =>
    refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    rw [one_smul]
    rcases a with i | i | μ
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
  | mul a b ha hb =>
    obtain ⟨c, hc, hc0, h⟩ := ha
    obtain ⟨d, hd, hd0, h'⟩ := hb
    refine ⟨c * d, mul_mem hc hd, mul_ne_zero hc0 hd0, ?_⟩
    rw [map_mul, ← smul_mul_smul_comm]
    exact mul_mem h h'
  | add a b ha hb =>
    obtain ⟨c, hc, hc0, h⟩ := ha
    obtain ⟨d, hd, hd0, h'⟩ := hb
    refine ⟨c * d, mul_mem hc hd, mul_ne_zero hc0 hd0, ?_⟩
    rw [map_add, smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact Subalgebra.smul_mem _ h (⟨d, hd⟩ : laurentSubalgebra k k)
    · rw [mul_smul]
      exact Subalgebra.smul_mem _ h' (⟨c, hc⟩ : laurentSubalgebra k k)

/-- For quantum `sl₂` over `ℂ` no element `x` of the De Concini–Kac form satisfies
`(v + v⁻¹) • x = E²`. -/
theorem smul_ne_E_sq_of_mem_deConciniKacForm
    {x : Uq (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1))}
    (hx : x ∈ deConciniKacForm ℂ ℂ (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    ((genericParameter ℂ : RatFunc ℂ) + ((genericParameter ℂ)⁻¹ : (RatFunc ℂ)ˣ)) • x ≠
      E (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ 2 := by
  intro he
  obtain ⟨ρ, hE, hF, hK⟩ := deConciniKacSpecialization.exists_sl2_shift_generic ℂ
  set c : RatFunc ℂ := (genericParameter ℂ : RatFunc ℂ) + ((genericParameter ℂ)⁻¹ : (RatFunc ℂ)ˣ)
  have hq := genericParameter_and_inv_mem_laurentSubalgebra ℂ ℂ
  have hc : c ∈ laurentSubalgebra ℂ ℂ := add_mem hq.1 hq.2
  have hval : ∀ ζ : ℂˣ, deConciniKacSpecialization.evalAt ℂ ζ ⟨c, hc⟩ =
      (ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ) := by
    intro ζ
    rw [show (⟨c, hc⟩ : laurentSubalgebra ℂ ℂ) = ⟨_, hq.1⟩ + ⟨_, hq.2⟩ from rfl, map_add]
    exact congr_arg₂ (· + ·) (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ)
      (adjoinUnitEval_unit_inv _ RatFunc.transcendental_X ζ)
  have hev : deConciniKacSpecialization.evalAt ℂ (Units.mk0 Complex.I Complex.I_ne_zero) ⟨c, hc⟩
      = 0 := by
    rw [hval]
    simp
  have hc0 : c ≠ 0 := by
    intro h
    have h' := hval 1
    rw [show (⟨c, hc⟩ : laurentSubalgebra ℂ ℂ) = 0 from Subtype.ext h, map_zero] at h'
    norm_num at h'
  -- the entries of `ρ y`, conjugated by the diagonal matrix of powers of `c`, are Laurent
  have key : ∀ y ∈ deConciniKacForm ℂ ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)),
      ∀ i j : Fin 3, ρ y i j * c ^ (i : ℕ) * (c ^ (j : ℕ))⁻¹ ∈ laurentSubalgebra ℂ ℂ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      intro i j
      rcases hy with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨μ, rfl⟩
      · rw [hE]
        fin_cases i <;> fin_cases j <;>
          simp [hc0, sq, mul_assoc, zero_mem, one_mem]
      · rw [hF]
        fin_cases i <;> fin_cases j <;> simp [sq, hc0, hc, zero_mem]
      · rw [hK, Matrix.diagonal_apply]
        split_ifs with hij
        · subst hij
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc0), mul_one]
          fin_cases i
          · exact val_zpow_mem _ _ hq.1 hq.2 _
          · exact one_mem _
          · exact val_zpow_mem _ _ hq.1 hq.2 _
        · simp [zero_mem]
    | algebraMap r =>
      intro i j
      rw [IsScalarTower.algebraMap_apply (laurentSubalgebra ℂ ℂ) (RatFunc ℂ)
        (Uq (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice (CartanDatum.typeA 1))),
        AlgHom.commutes, Matrix.algebraMap_matrix_apply]
      split_ifs with hij
      · subst hij
        rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc0), mul_one]
        exact r.2
      · simp [zero_mem]
    | add y z _ _ ihy ihz =>
      intro i j
      rw [map_add, Matrix.add_apply, add_mul, add_mul]
      exact add_mem (ihy i j) (ihz i j)
    | mul y z _ _ ihy ihz =>
      intro i j
      rw [map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine sum_mem fun l _ => ?_
      have : ρ y i l * ρ z l j * c ^ (i : ℕ) * (c ^ (j : ℕ))⁻¹ =
          (ρ y i l * c ^ (i : ℕ) * (c ^ (l : ℕ))⁻¹) *
            (ρ z l j * c ^ (l : ℕ) * (c ^ (j : ℕ))⁻¹) := by
        field_simp
      rw [this]
      exact mul_mem (ihy i l) (ihz l j)
  have h02 : ρ x 0 2 = c := by
    have h := congrArg (fun y => ρ y 0 2) he
    simp [hE, sq, Matrix.mul_apply, Fin.sum_univ_three] at h
    exact h.resolve_right hc0
  have hinv : c⁻¹ ∈ laurentSubalgebra ℂ ℂ := by
    have h := key x hx 0 2
    rw [h02] at h
    simpa [sq, mul_inv, hc0] using h
  have h1 : deConciniKacSpecialization.evalAt ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
      (⟨c, hc⟩ * ⟨c⁻¹, hinv⟩) = 1 := by
    rw [show (⟨c, hc⟩ * ⟨c⁻¹, hinv⟩ : laurentSubalgebra ℂ ℂ) = 1 from
      Subtype.ext (mul_inv_cancel₀ hc0), map_one]
  rw [map_mul, hev, zero_mul] at h1
  exact zero_ne_one h1

end Uq

end QuantumGroup

end

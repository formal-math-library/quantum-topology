/-
Matrix representations of the modular group that are scalar on a principal congruence subgroup
have finite image.
-/
import Canon.Lemmas.ModularGroup.Presentation
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Finiteness of the image of a matrix representation of `SL(2, ℤ)`

A homomorphism from `SL(2, ℤ)` to a commutative group takes values of order dividing `12`
(`ModularGroup.map_pow_twelve_eq_one`): the relations `(S T)³ = S²` and `S⁴ = 1` give
`T¹² = 1` for commuting images.  Applied to the determinant, this shows that a homomorphism
from `SL(2, ℤ)` to the invertible matrices over a field that sends a principal congruence
subgroup of nonzero level to scalar matrices has finite image
(`ModularGroup.finite_range_of_forall_mem_Gamma_eq_smul_one`): the scalars are roots of unity
of bounded order, and the congruence subgroup has finite index.
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace ModularGroup

/-- Two commuting elements `s`, `t` of a group with `(s t)³ = s²` and `s⁴ = 1` satisfy
`t¹² = 1`. -/
theorem pow_twelve_eq_one_of_relations {H : Type*} [Group H] {s t : H}
    (h₁ : (s * t) ^ 3 = s ^ 2) (h₂ : s ^ 4 = 1) (hc : Commute s t) : t ^ 12 = 1 := by
  have h3 : s * t ^ 3 = 1 := by
    rw [hc.mul_pow] at h₁
    have : s ^ 2 * (s * t ^ 3) = s ^ 2 * 1 := by
      rw [mul_one, ← mul_assoc, ← pow_succ, h₁]
    exact mul_left_cancel this
  have h4 : t ^ 3 = s⁻¹ := eq_inv_of_mul_eq_one_right h3
  calc t ^ 12 = (t ^ 3) ^ 4 := by rw [← pow_mul]
    _ = 1 := by rw [h4, inv_pow, h₂, inv_one]

/-- A homomorphism from `SL(2, ℤ)` to a commutative group takes values of order dividing
`12`. -/
theorem map_pow_twelve_eq_one {A : Type*} [CommGroup A] (χ : SL(2, ℤ) →* A) (g : SL(2, ℤ)) :
    χ g ^ 12 = 1 := by
  have h := map_relations χ
  have hT : χ T ^ 12 = 1 := pow_twelve_eq_one_of_relations h.1 h.2 (Commute.all _ _)
  have hS : χ S ^ 12 = 1 := by
    calc χ S ^ 12 = (χ S ^ 4) ^ 3 := by rw [← pow_mul]
      _ = 1 := by rw [h.2, one_pow]
  have key : (powMonoidHom 12).comp χ = 1 :=
    monoidHom_ext (by simpa using hS) (by simpa using hT)
  simpa using DFunLike.congr_fun key g

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]

/-- A homomorphism from `SL(2, ℤ)` to the invertible matrices over a field that sends a
principal congruence subgroup of nonzero level to scalar matrices has finite image: the
determinant is a homomorphism to a commutative group, so its values have order dividing `12`,
and the scalars are roots of unity of bounded order. -/
theorem finite_range_of_forall_mem_Gamma_eq_smul_one (ρ : SL(2, ℤ) →* GL ι k) {N : ℕ}
    (hN : N ≠ 0) (hscal : ∀ γ ∈ Gamma N, ∃ c : k, (ρ γ : Matrix ι ι k) = c • 1) :
    Finite ρ.range := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (GL ι k) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    exact Finite.of_subsingleton
  obtain ⟨i₀⟩ := hι
  have hι : Nonempty ι := ⟨i₀⟩
  have : NeZero N := ⟨hN⟩
  set r := Fintype.card ι with hr
  have hr0 : 0 < 12 * r := Nat.mul_pos (by norm_num) Fintype.card_pos
  -- the scalars are roots of unity of order dividing `12 * r`
  have hroot : ∀ γ ∈ Gamma N, ∀ c : k, (ρ γ : Matrix ι ι k) = c • 1 → c ^ (12 * r) = 1 := by
    intro γ _ c hc
    have h1 := map_pow_twelve_eq_one (Matrix.GeneralLinearGroup.det.comp ρ) γ
    have h2 : ((Matrix.GeneralLinearGroup.det (ρ γ) : kˣ) : k) ^ 12 = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg Units.val h1
    rw [Matrix.GeneralLinearGroup.val_det_apply, hc, Matrix.det_smul, Matrix.det_one, mul_one,
      ← pow_mul, mul_comm] at h2
    exact h2
  -- the restriction to `Γ(N)` has finite image
  let ρN : Gamma N →* GL ι k := ρ.comp (Gamma N).subtype
  have hfin : Finite ρN.range := by
    have hW : {g : GL ι k | ∃ c : k, c ^ (12 * r) = 1 ∧ (g : Matrix ι ι k) = c • 1}.Finite := by
      refine Set.Finite.of_injOn (f := fun g : GL ι k => (g : Matrix ι ι k) i₀ i₀)
        (t := ((Polynomial.nthRootsFinset (12 * r) (1 : k) : Finset k) : Set k)) ?_ ?_
        (Finset.finite_toSet _)
      · rintro g ⟨c, hc, hg⟩
        simp only [Finset.mem_coe, Polynomial.mem_nthRootsFinset hr0, hg, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, hc]
      · rintro g ⟨c, -, hg⟩ g' ⟨c', -, hg'⟩ h
        simp only [hg, hg', Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
        exact Units.ext (by rw [hg, hg', h])
    refine Set.Finite.subset hW ?_ |>.to_subtype
    rintro _ ⟨γ, rfl⟩
    obtain ⟨c, hc⟩ := hscal γ γ.2
    exact ⟨c, hroot γ γ.2 c hc, hc⟩
  -- so the kernel of `ρ` has finite index
  have h1 : (ρN.ker.map (Gamma N).subtype).FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have h2 : ρN.ker.map (Gamma N).subtype ≤ ρ.ker := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hγ
  have h3 : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le h2
  have h4 : Finite (SL(2, ℤ) ⧸ ρ.ker) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv

end ModularGroup

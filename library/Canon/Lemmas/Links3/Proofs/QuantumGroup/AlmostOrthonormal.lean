/-
Almost orthonormal sets for Lusztig's form.
-/
import Canon.Lemmas.Crystal.Global.FormIntegral
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Orthonormal

/-!
# Almost orthonormal sets for Lusztig's form

The official condition `QuantumGroup.LusztigAlgebraB.IsAlmostOrthonormal C B` on a set `B` of
elements of `f` asks that `(b, b') ∈ δ_{b,b'} + q ℤ[[q]]`.  The condition
`Canon.CrystalLattice.IsNearlyOrthonormal` of the proofs is for a family of vectors with any
bilinear form over `ℚ(q)` and asks for the same modulo `q` alone, with rational coefficients.

## Main results

* `Published3.Links.isAlmostOrthonormal_iff_isNearlyOrthonormal`: for Lusztig's form the official
  condition is that of the proofs together with the integrality of the Laurent expansions.
* `Published3.Links.isAlmostOrthonormal_iff_of_subset_integralForm`: on the integral form of `f`,
  where canonical bases lie, the two conditions agree.
-/

namespace Published3.Links

open Canon.CrystalLattice (IsSmall IsNearlyOrthonormal)
open Crystal (regularAtZero evalZero)
open QuantumGroup QuantumGroup.LusztigAlgebraB

/-- A rational function is congruent to the number `c` modulo `q` when it is regular at `q = 0` with
the value `c`. -/
theorem isSmall_sub_algebraMap_iff (a : RatFunc ℚ) (c : ℚ) :
    IsSmall (a - algebraMap ℚ (RatFunc ℚ) c) ↔ a ∈ regularAtZero ∧ evalZero a = c := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  constructor
  · intro h
    have ha : a = algebraMap ℚ (RatFunc ℚ) c +
        RatFunc.X * ((a - algebraMap ℚ (RatFunc ℚ) c) / RatFunc.X) := by
      rw [mul_div_cancel₀ _ hX, add_sub_cancel]
    have hreg : a ∈ regularAtZero := by
      rw [ha]
      exact add_mem (regularAtZero.algebraMap_mem c) (mul_mem Crystal.X_mem_regularAtZero h)
    exact ⟨hreg, (Crystal.evalZero_eq_iff hreg c).2 ⟨_, h, ha⟩⟩
  · rintro ⟨ha, hc⟩
    obtain ⟨y, hy, hay⟩ := (Crystal.evalZero_eq_iff ha c).1 hc
    show (a - algebraMap ℚ (RatFunc ℚ) c) / RatFunc.X ∈ regularAtZero
    rwa [hay, add_sub_cancel_left, mul_div_cancel_left₀ _ hX]

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- The elements of a set satisfy the condition of the proofs when their mutual values of Lusztig's
form are regular at `q = 0`, with value `1` on the diagonal and `0` off the diagonal. -/
theorem isNearlyOrthonormal_form_iff (B : Set (LusztigAlgebraB C)) :
    IsNearlyOrthonormal (form C) ((↑) : B → LusztigAlgebraB C) ↔
      ∀ b ∈ B, ∀ b' ∈ B, form C b b' ∈ regularAtZero ∧
        evalZero (form C b b') = if b = b' then 1 else 0 := by
  constructor
  · intro h b hb b' hb'
    split_ifs with hbb
    · subst hbb
      refine (isSmall_sub_algebraMap_iff _ 1).1 ?_
      rw [map_one]
      exact h.diag ⟨b, hb⟩
    · refine (isSmall_sub_algebraMap_iff _ 0).1 ?_
      rw [map_zero, sub_zero]
      exact h.offDiag ⟨b, hb⟩ ⟨b', hb'⟩ fun he => hbb (congrArg Subtype.val he)
  · intro h
    constructor
    · intro b
      have hb := h b b.2 b b.2
      rw [if_pos rfl] at hb
      simpa using (isSmall_sub_algebraMap_iff _ 1).2 hb
    · intro b b' hbb
      have hb := h b b.2 b' b'.2
      rw [if_neg fun he => hbb (Subtype.ext he)] at hb
      simpa using (isSmall_sub_algebraMap_iff _ 0).2 hb

/-- A set of elements of `f` is almost orthonormal in the official sense exactly when it is nearly
orthonormal in the sense of the proofs for Lusztig's form and the mutual values of the form have
Laurent expansions with integer coefficients. -/
theorem isAlmostOrthonormal_iff_isNearlyOrthonormal (B : Set (LusztigAlgebraB C)) :
    IsAlmostOrthonormal C B ↔ IsNearlyOrthonormal (form C) ((↑) : B → LusztigAlgebraB C) ∧
      ∀ b ∈ B, ∀ b' ∈ B, form C b b' ∈ integerExpansion := by
  classical
  rw [isNearlyOrthonormal_form_iff]
  constructor
  · intro h
    refine ⟨fun b hb b' hb' => h.mem_regularAtZero_and_evalZero hb hb', fun b hb b' hb' t => ?_⟩
    obtain ⟨p, hp⟩ := h b hb b' hb'
    obtain ⟨z, hz⟩ := exists_int_coeff_ofPowerSeries_map
      ((if b = b' then 1 else 0) + PowerSeries.X * p) t
    refine ⟨z, ?_⟩
    rw [hp, ← hz]
    congr 1
    split_ifs <;> simp
  · rintro ⟨h, hz⟩ b hb b' hb'
    obtain ⟨p, hp⟩ := exists_eq_evalZero_add (h b hb b' hb').1 (hz b hb b' hb')
    refine ⟨p, ?_⟩
    rw [hp, (h b hb b' hb').2]
    split_ifs <;> simp

/-- **The conditions agree on the integral form.**  A set of elements of Lusztig's integral form of
`f` is almost orthonormal in the official sense exactly when it is nearly orthonormal in the sense
of the proofs for Lusztig's form. -/
theorem isAlmostOrthonormal_iff_of_subset_integralForm {B : Set (LusztigAlgebraB C)}
    (hB : B ⊆ integralForm C) :
    IsAlmostOrthonormal C B ↔ IsNearlyOrthonormal (form C) ((↑) : B → LusztigAlgebraB C) := by
  rw [isAlmostOrthonormal_iff_isNearlyOrthonormal]
  exact and_iff_left fun b hb b' hb' => form_mem_integerExpansion C (hB hb) (hB hb')

end Published3.Links

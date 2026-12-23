/-
The irreducible representations of a perfect group in `SU(2)` form a compact space.
-/
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.GroupTheory.Finiteness

/-!
# Representations of a perfect group in `SU(2)`

A representation of a perfect group with commuting values is trivial, so the irreducible ones are
those which are not trivial.  The trivial one is isolated: the distance of a commutator from the
identity is at most twice the product of those of the two elements, so representations which are
small on finitely many generators are much smaller on them.

## Main results

* `Published5.exists_one_le_sum_normSubOne`: the trivial representation is isolated.
* `Published5.isCompact_irreducibleLocus_of_perfect`: compactness.
-/

open Matrix SU2Rep
open scoped Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Published5

variable {Γ : Type*} [Group Γ]

/-- The distance of an element of `SU(2)` from the identity, in the operator norm. -/
def normSubOne (A : specialUnitaryGroup (Fin 2) ℂ) : ℝ := ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - 1‖

variable {A B : specialUnitaryGroup (Fin 2) ℂ}

/-- The elements of `SU(2)` have norm one. -/
theorem norm_coe_su2 (A : specialUnitaryGroup (Fin 2) ℂ) :
    ‖(A : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (mem_specialUnitaryGroup_iff.1 A.2).1

/-- The distance from the identity is subadditive. -/
theorem normSubOne_mul_le : normSubOne (A * B) ≤ normSubOne A + normSubOne B := by
  have h : ((A * B : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
      (A.1 - 1) + A.1 * (B.1 - 1) := by
    simp [mul_sub]
  rw [normSubOne, h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans ?_))
  rw [norm_coe_su2, one_mul]
  rfl

/-- An inverse is no further from the identity. -/
theorem normSubOne_inv_le : normSubOne A⁻¹ ≤ normSubOne A := by
  have h : ((A⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
      (A⁻¹).1 * (1 - A.1) := by
    rw [mul_sub, mul_one, ← Submonoid.coe_mul, inv_mul_cancel]
    rfl
  rw [normSubOne, h]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_coe_su2, one_mul, norm_sub_rev]
  rfl

/-- The distance of a commutator from the identity is of second order. -/
theorem normSubOne_commutator_le : normSubOne ⁅A, B⁆ ≤ 2 * (normSubOne A * normSubOne B) := by
  have h1 : B.1 * A.1 * (A⁻¹ * B⁻¹ : specialUnitaryGroup (Fin 2) ℂ).1 = 1 := by
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, show B * A * (A⁻¹ * B⁻¹) = 1 by group]
    rfl
  have h : (⁅A, B⁆ : specialUnitaryGroup (Fin 2) ℂ).1 - 1 =
      ((A.1 - 1) * (B.1 - 1) - (B.1 - 1) * (A.1 - 1)) *
        (A⁻¹ * B⁻¹ : specialUnitaryGroup (Fin 2) ℂ).1 := by
    rw [show (A.1 - 1) * (B.1 - 1) - (B.1 - 1) * (A.1 - 1) = A.1 * B.1 - B.1 * A.1 by noncomm_ring,
      sub_mul, h1, commutatorElement_def, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← mul_assoc]
  rw [normSubOne, h]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_coe_su2, mul_one, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans ?_))
  rw [mul_comm]
  rfl

/-- The distance from the identity is not negative. -/
theorem normSubOne_nonneg : 0 ≤ normSubOne A := norm_nonneg _

/-- The identity has distance zero. -/
theorem normSubOne_one : normSubOne 1 = 0 := by simp [normSubOne]

/-- Only the identity has distance zero. -/
theorem normSubOne_eq_zero_iff : normSubOne A = 0 ↔ A = 1 := by
  rw [normSubOne, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- **Gap**: the representations of a finitely generated perfect group in `SU(2)` which are not
trivial stay away from the trivial one. -/
theorem exists_one_le_sum_normSubOne [Group.FG Γ] (hΓ : commutator Γ = ⊤) :
    ∃ (S : Finset Γ) (K : ℝ), ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      ρ ≠ 1 → 1 ≤ K * ∑ s ∈ S, normSubOne (ρ s) := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := Γ)
  let d : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ := fun ρ => ∑ s ∈ S, normSubOne (ρ s)
  have hd : ∀ ρ, 0 ≤ d ρ := fun ρ => Finset.sum_nonneg fun s _ => normSubOne_nonneg
  have gen : ∀ (k : ℕ) (T : Set Γ), (∀ γ ∈ T, ∃ C : ℝ, ∀ ρ, normSubOne (ρ γ) ≤ C * d ρ ^ k) →
      ∀ γ ∈ Subgroup.closure T, ∃ C : ℝ, ∀ ρ, normSubOne (ρ γ) ≤ C * d ρ ^ k := by
    intro k T hT γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ => exact hT γ hγ
    | one => exact ⟨0, fun ρ => by simp [normSubOne_one]⟩
    | mul γ δ _ _ hγ hδ =>
      obtain ⟨C, hC⟩ := hγ
      obtain ⟨D, hD⟩ := hδ
      exact ⟨C + D, fun ρ => by
        rw [map_mul, add_mul]
        exact normSubOne_mul_le.trans (add_le_add (hC ρ) (hD ρ))⟩
    | inv γ _ hγ =>
      obtain ⟨C, hC⟩ := hγ
      exact ⟨C, fun ρ => by
        rw [map_inv]
        exact normSubOne_inv_le.trans (hC ρ)⟩
  have h1 : ∀ γ, ∃ C : ℝ, ∀ ρ, normSubOne (ρ γ) ≤ C * d ρ ^ 1 := fun γ =>
    gen 1 S (fun s hs => ⟨1, fun ρ => by
      rw [one_mul, pow_one]
      exact Finset.single_le_sum (f := fun s => normSubOne (ρ s)) (fun _ _ => normSubOne_nonneg)
        hs⟩) γ (hS ▸ Subgroup.mem_top γ)
  have h2 : ∀ γ, ∃ C : ℝ, ∀ ρ, normSubOne (ρ γ) ≤ C * d ρ ^ 2 := fun γ =>
    gen 2 (commutatorSet Γ) (by
      rintro _ ⟨a, b, rfl⟩
      obtain ⟨C, hC⟩ := h1 a
      obtain ⟨D, hD⟩ := h1 b
      refine ⟨2 * (C * D), fun ρ => ?_⟩
      rw [map_commutatorElement]
      refine normSubOne_commutator_le.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul (hC ρ) (hD ρ) normSubOne_nonneg
        (normSubOne_nonneg.trans (hC ρ))).trans (le_of_eq (by ring))) zero_le_two) γ
      (commutator_eq_closure Γ ▸ hΓ ▸ Subgroup.mem_top γ)
  choose C hC using h2
  refine ⟨S, ∑ s ∈ S, C s, fun ρ hρ => ?_⟩
  have h : d ρ ≤ (∑ s ∈ S, C s) * d ρ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => hC s ρ
  have h0 : 0 < d ρ := (hd ρ).lt_of_ne' fun h0 => hρ (MonoidHom.ext fun γ => by
    obtain ⟨C, hC⟩ := h1 γ
    have h := hC ρ
    rw [h0, pow_one, mul_zero] at h
    exact normSubOne_eq_zero_iff.1 (h.antisymm normSubOne_nonneg))
  refine le_of_mul_le_mul_right ?_ h0
  rwa [one_mul, mul_assoc, ← sq]

/-- The distance from the identity is continuous. -/
theorem continuous_normSubOne : Continuous normSubOne := by
  have h : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ => ‖A - 1‖ := by fun_prop
  exact h.comp continuous_subtype_val

attribute [local instance] homTopology

/-- **Compactness**: the irreducible representations of a finitely generated perfect group in
`SU(2)`, up to conjugation, form a compact space. -/
theorem isCompact_irreducibleLocus_of_perfect [Group.FG Γ] (hΓ : commutator Γ = ⊤) :
    IsCompact (irreducibleLocus Γ) := by
  obtain ⟨S, K, hK⟩ := exists_one_le_sum_normSubOne hΓ
  have := compactSpace_hom (isInducing_homTopology (Γ := Γ))
  have hc : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
      K * ∑ s ∈ S, normSubOne (ρ s) :=
    continuous_const.mul (continuous_finsetSum _ fun s _ =>
      continuous_normSubOne.comp (continuous_hom_apply s))
  have hset : irreducibleLocus Γ = RepSpace.mk '' {ρ | 1 ≤ K * ∑ s ∈ S, normSubOne (ρ s)} := by
    ext x
    constructor
    · rintro ⟨ρ, rfl, hρ⟩
      obtain ⟨γ, δ, h⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hρ
      exact ⟨ρ, hK ρ fun h1 => h (by simp [h1]), rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ, rfl, (forall_invariant_iff_exists_not_commute ρ).2 ?_⟩
      by_contra hcomm
      push Not at hcomm
      have h : commutator Γ ≤ ρ.ker := Subgroup.commutator_le.2 fun a _ b _ => by
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact hcomm a b
      have h1 : ∀ s, ρ s = 1 := fun s => h (hΓ ▸ Subgroup.mem_top s)
      simp only [Set.mem_ofPred_eq, h1, normSubOne_one, Finset.sum_const_zero, mul_zero] at hρ
      exact absurd hρ (by norm_num)
  rw [hset]
  exact (isClosed_le continuous_const hc).isCompact.image continuous_repSpaceMk

end Published5

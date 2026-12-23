/-
Representations with traces in a valuation subring.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# An invariant lattice for bounded traces

Let `K` be an algebraically closed field, `V` a valuation subring and `ρ` a representation of a
finitely generated group in `SL(2, K)` with all traces in `V`. Then `ρ` is conjugate into the
matrices with entries in `V`: the finitely many columns of increasing products of generators span
a lattice that `ρ` preserves, and two of them whose determinant has largest valuation form a basis.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}

/-- A representation of a finitely generated group in `SL(2, K)`, `K` algebraically closed, with
all traces in a valuation subring is conjugate to one with all entries in that subring. -/
lemma exists_conj_mem_valuationSubring [IsAlgClosed K] {a : Fin n → G}
    (ha : Subgroup.closure (Set.range a) = ⊤) (ρ : G →* SL(2, K)) (V : ValuationSubring K)
    (htr : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace ∈ V) :
    ∃ h : SL(2, K), ∀ g i j, ((MulAut.conj h).toMonoidHom.comp ρ g).1 i j ∈ V := by
  set P : Finset (Fin n) → Matrix (Fin 2) (Fin 2) K :=
    fun s => (ρ ((s.sort (· ≤ ·)).map a).prod).1 with hP
  set cross : (Fin 2 → K) → (Fin 2 → K) → K := fun x y => x 0 * y 1 - x 1 * y 0 with hcross
  set w : Finset (Fin n) × Fin 2 → (Fin 2 → K) := fun q i => P q.1 i q.2 with hw
  obtain ⟨⟨p, q⟩, hmax⟩ := Finite.exists_max
    fun pq : (Finset (Fin n) × Fin 2) × (Finset (Fin n) × Fin 2) =>
      V.valuation (cross (w pq.1) (w pq.2))
  set D := cross (w p) (w q) with hD
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 := hmax ((∅, 0), (∅, 1))
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    simp [hcross, hw, hP] at h1
  have hmem : ∀ x : K, V.valuation x ≤ V.valuation D → x / D ∈ V := fun x hx => by
    rw [← V.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.mpr (V.valuation.ne_zero_iff.mpr hD0))]
    exact hx
  -- the two selected columns generate every column of every matrix in the span
  have hspan : ∀ X ∈ Submodule.span V.toSubring (Set.range P), ∀ c : Fin 2,
      cross (fun i => X i c) (w q) / D ∈ V ∧ cross (w p) (fun i => X i c) / D ∈ V := by
    intro X hX c
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact ⟨hmem _ (hmax ((s, c), q)), hmem _ (hmax (p, (s, c)))⟩
    | zero => simp [hcross]
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · convert add_mem hx.1 hy.1 using 1
        simp only [hcross, Matrix.add_apply]
        ring
      · convert add_mem hx.2 hy.2 using 1
        simp only [hcross, Matrix.add_apply]
        ring
    | smul r x _ hx =>
      refine ⟨?_, ?_⟩
      · convert mul_mem (show (r : K) ∈ V from r.2) hx.1 using 1
        simp only [hcross, Subring.smul_def, Matrix.smul_apply, smul_eq_mul]
        ring
      · convert mul_mem (show (r : K) ∈ V from r.2) hx.2 using 1
        simp only [hcross, Subring.smul_def, Matrix.smul_apply, smul_eq_mul]
        ring
  -- the lattice is preserved
  have hcol : ∀ g (r : Finset (Fin n) × Fin 2),
      cross ((ρ g).1 *ᵥ w r) (w q) / D ∈ V ∧ cross (w p) ((ρ g).1 *ᵥ w r) / D ∈ V := by
    intro g r
    have hr : (ρ g).1 *ᵥ w r =
        fun i => (ρ (g * ((r.1.sort (· ≤ ·)).map a).prod)).1 i r.2 := by
      funext i
      simp [hw, hP, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hr]
    exact hspan _ (coe_mem_span_sortedProd ha ρ (fun _ _ => htr _) _) r.2
  -- rescale the basis to determinant one
  set U : Matrix (Fin 2) (Fin 2) K := !![w p 0, w q 0; w p 1, w q 1] with hU
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self D⁻¹
  have hdet : (s • U).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_two, ← hs, hU, Matrix.det_fin_two_of,
      show w p 0 * w q 1 - w q 0 * w p 1 = D by simp only [hD, hcross]; ring, inv_mul_cancel₀ hD0]
  set Q : SL(2, K) := ⟨s • U, hdet⟩
  refine ⟨Q⁻¹, fun g i j => ?_⟩
  have hval : ((MulAut.conj Q⁻¹).toMonoidHom.comp ρ g).1 =
      !![cross ((ρ g).1 *ᵥ w p) (w q) / D, cross ((ρ g).1 *ᵥ w q) (w q) / D;
         cross (w p) ((ρ g).1 *ᵥ w p) / D, cross (w p) ((ρ g).1 *ᵥ w q) / D] := by
    have hQ : Q.1 = s • U := rfl
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, hQ, Matrix.adjugate_smul]
    simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, ← hs]
    refine Matrix.ext fun k l => ?_
    fin_cases k <;> fin_cases l <;>
      simp [hU, hcross, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.vecMul] <;> field_simp <;> ring
  rw [hval]
  fin_cases i <;> fin_cases j <;> simp [hcol g p, hcol g q]

end Canon.CharacterVariety

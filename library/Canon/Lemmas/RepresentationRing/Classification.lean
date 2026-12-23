/-
The representation `V_n` is the irreducible representation of rank `n + 1`.
-/
import Canon.Lemmas.RepresentationRing.Irreducible
import Canon.Lemmas.RepresentationRing.Operators

/-!
# The irreducible representation of rank `n + 1`

We show that the representation `V_n` of `U_h(sl₂)` is irreducible and that every irreducible
representation of rank `n + 1` is isomorphic to it.

## Main results

* `ComparisonTheorems.RepresentationRing.irrep_mem_irreducibleClass`: `V_n` is irreducible.
* `ComparisonTheorems.RepresentationRing.nonempty_equiv_irrep`: uniqueness.
-/

open PowerSeries QuantumSl2 QuantumSl2.UhRibbon SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The standard basis vectors `v_i` of `V_n`, with `v_i = 0` for `i > n`. -/
def irrepVec (n i : ℕ) : Fin (n + 1) → ℚ⟦X⟧ := fun j => if (j : ℕ) = i then 1 else 0

/-- The vectors `v_i`, `i ≤ n`, are the basis vectors. -/
theorem irrepVec_eq (n : ℕ) (i : Fin (n + 1)) :
    irrepVec n i = Pi.basisFun ℚ⟦X⟧ (Fin (n + 1)) i := by
  refine funext fun j => ?_
  simp only [Pi.basisFun_apply, irrepVec, Pi.single_apply, Fin.ext_iff]

/-- The action of `E` on the first vector. -/
theorem repGen_E_irrepVec_zero (n : ℕ) : (repGen n (0, .E)).mulVec (irrepVec n 0) = 0 := by
  refine funext fun i => ?_
  induction i using Fin.lastCases with
  | last => rw [repGen_E_mulVec_last, Pi.zero_apply]
  | cast i => rw [repGen_E_mulVec_castSucc, irrepVec, if_neg (by simp), mul_zero, Pi.zero_apply]

/-- The action of `E` on the other vectors. -/
theorem repGen_E_irrepVec_succ (n k : ℕ) : (repGen n (0, .E)).mulVec (irrepVec n (k + 1)) =
    quantumScalar ((n : ℚ) - k) • irrepVec n k := by
  refine funext fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  induction i using Fin.lastCases with
  | last =>
    rw [repGen_E_mulVec_last, irrepVec, Fin.val_last]
    split_ifs with h
    · rw [h, sub_self, quantumScalar_zero, zero_mul]
    · rw [mul_zero]
  | cast i =>
    rw [repGen_E_mulVec_castSucc, irrepVec, irrepVec, Fin.val_succ, Fin.val_castSucc]
    by_cases h : (i : ℕ) = k
    · rw [if_pos (by omega), if_pos h, h]
    · rw [if_neg (by omega), if_neg h, mul_zero, mul_zero]

/-- The action of `F`. -/
theorem repGen_F_irrepVec (n k : ℕ) : (repGen n (0, .F)).mulVec (irrepVec n k) =
    quantumScalar ((k : ℚ) + 1) • irrepVec n (k + 1) := by
  refine funext fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  induction i using Fin.cases with
  | zero => rw [repGen_F_mulVec_zero, irrepVec, if_neg (by simp), mul_zero]
  | succ i =>
    rw [repGen_F_mulVec_succ, irrepVec, irrepVec, Fin.val_succ, Fin.val_castSucc]
    by_cases h : (i : ℕ) = k
    · rw [if_pos h, if_pos (by omega), h]
    · rw [if_neg h, if_neg (by omega), mul_zero, mul_zero]

/-- **The representation `V_n` is irreducible** and has rank `n + 1`. -/
theorem irrep_mem_irreducibleClass (n : ℕ) : irrep n ∈ irreducibleClass n := by
  refine ⟨⟨inferInstanceAs (Nontrivial (Fin (n + 1) → ℚ⟦X⟧)), fun W hW => ?_⟩,
    Module.finrank_fin_fun ℚ⟦X⟧⟩
  have key := eq_bot_or_eq_top (e := op (irrep n) .E) (f := op (irrep n) .F) (v := irrepVec n)
    (W := W.restrictScalars ℚ⟦X⟧) (Pi.basisFun ℚ⟦X⟧ (Fin (n + 1))) (irrepVec_eq n)
    ((op_irrep n _ _).trans (repGen_E_irrepVec_zero n))
    (fun k => (op_irrep n _ _).trans (repGen_E_irrepVec_succ n k))
    (fun k => (op_irrep n _ _).trans (repGen_F_irrepVec n k)) hW
    (fun x hx => W.smul_mem _ hx) fun x hx => W.smul_mem _ hx
  rwa [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at key

/-- **Uniqueness**: an irreducible representation of rank `n + 1` is isomorphic to `V_n`. -/
theorem nonempty_equiv_irrep {n : ℕ} {V : FinRep} (hV : V ∈ irreducibleClass n) :
    Nonempty (V ≃ₗ[Uh] irrep n) := by
  obtain ⟨θ, hθ⟩ := exists_equiv_of_mem_irreducibleClass hV
  exact ⟨equivOfOperators (N := irrep n) θ fun g x => (hθ g x).trans (op_irrep n g _).symm⟩

end ComparisonTheorems.RepresentationRing

end

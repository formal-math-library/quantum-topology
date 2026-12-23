/-
The quantum trace of the symmetrisers on the comodules of words of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.SymmetrizerTrace
import Canon.Lemmas.VerlindeSL.Negligible
import Canon.Lemmas.VerlindeSL.SymmetricInvariants
import Canon.Lemmas.VerlindeSL.WordTrace

/-!
# The quantum trace of a symmetriser at a root of unity

Let `q ^ 2` have order `n + k` with `2 ≤ n`, and let `e` be an element of the Hecke algebra on
`k + 1` strands with `T i * e = q ^ 2 • e` for every generator: a multiple of the symmetriser.

* `VerlindeSL.quantumTraceB_heckeEnd_eq_zero_of_forall_T_mul`: the quantum trace of the action
  of `e` on the words of length `k + 1` in `n` letters vanishes: the quantum dimension of the
  symmetric power `Sym^(k+1)` of the vector comodule is zero at level `k`;
* `VerlindeSL.isNegligible_of_comp_comp`: an endomorphism `S` of a comodule with
  `S ≫ S = c • S`, `c ≠ 0`, of quantum trace zero and such that every `S ≫ f ≫ S` is a multiple
  of `S`, is negligible;
* `VerlindeSL.isNegligible_of_forall_heckeEnd_T_comp`: every idempotent endomorphism `P` of the
  words of length `k + 1` with `heckeEnd (T i) ≫ P = q ^ 2 • P` for every generator is negligible
  (the base of the wall: the path idempotent of the row with `k + 1` cells); the compressions are
  scalar by `VerlindeSL.exists_heckeEnd_comp_comp_eq_smul`.
-/

open CategoryTheory QuantumGroup HeckeAlgebraB

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- **The symmetric power at the level has quantum dimension zero.** If `q ^ 2` has order
`n + k` with `2 ≤ n`, the quantum trace on the words of length `k + 1` in `n` letters vanishes
on the action of every element of the Hecke algebra that absorbs the generators on the left
with the eigenvalue `q ^ 2`. -/
theorem quantumTraceB_heckeEnd_eq_zero_of_forall_T_mul (hn : 2 ≤ n) {k : ℕ}
    (ho : orderOf (q ^ 2) = n + k)
    {e : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (k + 1)}
    (he : ∀ i, T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i * e = (q : ℂ) ^ 2 • e) :
    quantumTraceB (OqSL.wordComodule q n (k + 1)) (OqSL.heckeEnd q n (k + 1) e) = 0 := by
  rw [quantumTraceB_heckeEnd]
  refine TensorRep.pivotTrace_eq_zero_of_orderOf n _ _ _ hn ?_ he
  rw [← ho, ← Units.val_pow_eq_pow_val, orderOf_units]

/-- An endomorphism `S` of a comodule that is a nonzero multiple of an idempotent, has quantum
trace zero, and compresses every endomorphism to a multiple of itself, is negligible. -/
theorem isNegligible_of_comp_comp {X : FDComod ℂ (OqSL ℂ q n).1} {S : X ⟶ X} {c : ℂ}
    (hc : c ≠ 0) (hS : S ≫ S = c • S) (h0 : quantumTraceB X S = 0)
    (h2 : ∀ f : X ⟶ X, ∃ a : ℂ, S ≫ f ≫ S = a • S) : IsNegligible S := fun g => by
  obtain ⟨a, ha⟩ := h2 g
  have h : c * quantumTraceB X (S ≫ g) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← Linear.smul_comp, ← hS, Category.assoc,
      quantumTrace_comp_comm, Category.assoc, ha, map_smul, h0, smul_zero]
  exact (mul_eq_zero.1 h).resolve_left hc

/-- A morphism out of the comodule of words that absorbs the action of the generators of the
Hecke algebra with the eigenvalue `q ^ 2` absorbs the action of every element, through the
character of `q ^ 2`. -/
theorem heckeEnd_comp_eq_character_smul {m : ℕ} {X : FDComod ℂ (OqSL ℂ q n).1}
    (hr : (q : ℂ) ^ 2 * (q : ℂ) ^ 2 = ((q : ℂ) ^ 2 - 1) * (q : ℂ) ^ 2 + (q : ℂ) ^ 2)
    {P : OqSL.wordComodule q n m ⟶ X}
    (hP : ∀ i, OqSL.heckeEnd q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) ≫ P = (q : ℂ) ^ 2 • P)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    OqSL.heckeEnd q n m x ≫ P =
      character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) hr m x • P := by
  induction x using Induced.induction_left with
  | h1 => rw [map_one, map_one, one_smul, End.one_def, Category.id_comp]
  | hadd x x' hx hx' => rw [map_add, Preadditive.add_comp, hx, hx', map_add, add_smul]
  | hsmul a x hx => rw [map_smul, Linear.smul_comp, hx, map_smul, smul_eq_mul, mul_smul]
  | hmul i x hx =>
    rw [map_mul, End.mul_def, Category.assoc, hP, Linear.comp_smul, hx, map_mul, character_T,
      smul_smul]

/-- **The base of the wall, from scalar endomorphisms.** Let `q ^ 2` have order `n + k` with
`2 ≤ n`, and suppose that the action on the words of length `k + 1` of every element of the
Hecke algebra that absorbs the generators on the left compresses every endomorphism to a
multiple of itself. Then every idempotent endomorphism `P` of the words of length `k + 1` that
absorbs the action of the generators with the eigenvalue `q ^ 2` is negligible. -/
theorem isNegligible_of_forall_heckeEnd_T_comp_of_scalar (hn : 2 ≤ n) {k : ℕ}
    (ho : orderOf (q ^ 2) = n + k)
    (hsc : ∀ e : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (k + 1),
      (∀ i, T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i * e = (q : ℂ) ^ 2 • e) →
      ∀ f : End (OqSL.wordComodule q n (k + 1)), ∃ a : ℂ,
        OqSL.heckeEnd q n (k + 1) e ≫ f ≫ OqSL.heckeEnd q n (k + 1) e =
          a • OqSL.heckeEnd q n (k + 1) e)
    {P : End (OqSL.wordComodule q n (k + 1))}
    (hP : ∀ i, OqSL.heckeEnd q n (k + 1) (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) ≫ P =
      (q : ℂ) ^ 2 • P)
    (hPP : P ≫ P = P) : IsNegligible P := by
  have hr : (q : ℂ) ^ 2 * (q : ℂ) ^ 2 = ((q : ℂ) ^ 2 - 1) * (q : ℂ) ^ 2 + (q : ℂ) ^ 2 := by ring
  have ho' : orderOf ((q : ℂ) ^ 2) = n + k := by
    rw [← ho, ← Units.val_pow_eq_pow_val, orderOf_units]
  obtain ⟨y, hy, hχ⟩ := Induced.exists_forall_T_mul hr k fun j hj =>
    TensorRep.geom_sum_ne_zero_of_lt_orderOf (by omega)
  have hYP := heckeEnd_comp_eq_character_smul hr hP y
  have hYY : OqSL.heckeEnd q n (k + 1) y ≫ OqSL.heckeEnd q n (k + 1) y =
      character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) hr (k + 1) y •
        OqSL.heckeEnd q n (k + 1) y := by
    rw [← End.mul_def, ← map_mul, mul_eq_character_smul _ hr hy, map_smul]
  have hχ2 := mul_ne_zero hχ hχ
  refine isNegligible_of_comp_comp (c := 1) one_ne_zero (by rw [one_smul, hPP]) ?_ fun g => ?_
  · obtain ⟨a, ha⟩ := hsc y hy P
    have h1 : quantumTraceB (OqSL.wordComodule q n (k + 1))
        ((OqSL.heckeEnd q n (k + 1) y ≫ OqSL.heckeEnd q n (k + 1) y) ≫ P) = 0 := by
      rw [Category.assoc, quantumTrace_comp_comm, Category.assoc, ha, map_smul,
        quantumTraceB_heckeEnd_eq_zero_of_forall_T_mul hn ho hy, smul_zero]
    rw [hYY, Linear.smul_comp, hYP, smul_smul, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hχ2
  · obtain ⟨a, ha⟩ := hsc y hy (P ≫ g)
    refine ⟨(character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) hr (k + 1) y)⁻¹ * a, ?_⟩
    have h4 : (character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) hr (k + 1) y *
          character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) hr (k + 1) y) • (P ≫ g ≫ P) =
        (character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) hr (k + 1) y * a) • P := by
      calc _ = (OqSL.heckeEnd q n (k + 1) y ≫ P) ≫ g ≫ (OqSL.heckeEnd q n (k + 1) y ≫ P) := by
            rw [hYP, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul]
        _ = (OqSL.heckeEnd q n (k + 1) y ≫ (P ≫ g) ≫ OqSL.heckeEnd q n (k + 1) y) ≫ P := by
            simp only [Category.assoc]
        _ = _ := by rw [ha, Linear.smul_comp, hYP, smul_smul, mul_comm]
    refine smul_right_injective _ hχ2 ?_
    simp only
    rw [h4, smul_smul]
    congr 1
    field_simp

/-- **The base of the wall.** Let `q ^ 2` have order `n + k` with `2 ≤ n`. Every idempotent
endomorphism `P` of the comodule of words of length `k + 1` that absorbs the action of the
generators of the Hecke algebra with the eigenvalue `q ^ 2` is negligible: it factors through
the symmetric power `Sym^(k+1)` of the vector comodule, which has only scalar endomorphisms and
quantum dimension zero. -/
theorem isNegligible_of_forall_heckeEnd_T_comp (hn : 2 ≤ n) {k : ℕ}
    (ho : orderOf (q ^ 2) = n + k) {P : End (OqSL.wordComodule q n (k + 1))}
    (hP : ∀ i, OqSL.heckeEnd q n (k + 1) (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) ≫ P =
      (q : ℂ) ^ 2 • P)
    (hPP : P ≫ P = P) : IsNegligible P := by
  have ho' : orderOf ((q : ℂ) ^ 2) = n + k := by
    rw [← ho, ← Units.val_pow_eq_pow_val, orderOf_units]
  have hq : (q : ℂ) ^ 2 ≠ 1 := fun h => by
    rw [orderOf_eq_one_iff.2 h] at ho'
    omega
  exact isNegligible_of_forall_heckeEnd_T_comp_of_scalar hn ho
    (fun e he f => exists_heckeEnd_comp_comp_eq_smul hn hq
      (fun j hj => TensorRep.geom_sum_ne_zero_of_lt_orderOf (by omega)) he f) hP hPP

end VerlindeSL

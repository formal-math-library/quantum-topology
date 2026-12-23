/-
The simple modules of quantum sl₂ as sums of highest weight modules, and the Hopf link coloured
by the module of dimension three.
-/
import Canon.Lemmas.QuantumInvariant.Sl2AdjointBraiding
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.HopfValue

/-!
# The Hopf link coloured by the adjoint module of quantum `sl₂`

* `QuantumInvariant.isHighestWeightSum_weylRep`: `V_n` alone is a sum of highest weight modules.
* `QuantumInvariant.braidValue_weylRep_two_sq`: for `V_2` on both components the state sum of
  `σ₀ σ₀` is the sum of the `s ^ (4 j)` with `-4 ≤ j ≤ 4`, that is `[9]`.
-/

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

variable {K : Type*} [Field K] (s : Kˣ) (hs4 : (s : K) ^ 4 ≠ 1)

/-- The module `V_n` with the one colour `n` is a sum of highest weight modules. -/
theorem isHighestWeightSum_weylRep (hs : ¬ IsOfFinOrder s) (n : ℕ) :
    IsHighestWeightSum (typeA 1) s (weylRep s n hs4) (fun _ _ => (n : ℤ)) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨Pi.single 0 1, fun h => ?_,
    fun b h => absurd rfl h, fun i₀ => ?_, fun i₀ => ?_⟩, fun y hy _ t _ =>
      exists_weylRep_mulVec_eq s hs hs4 n hy t⟩⟩
  · exact one_ne_zero ((Pi.single_eq_same (M := fun _ => K) (0 : Fin (n + 1)) 1).symm.trans
      (congrFun h 0))
  · rw [Matrix.mulVec_single_one]
    funext b
    rw [Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      weylRep_K, Matrix.diagonal_apply]
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl, if_pos rfl]
      have hd : ((typeA 1).d i₀ : ℤ) = 1 := rfl
      rw [index_typeA_one, hd, Subsingleton.elim i₀ 0, Finsupp.single_eq_same, ← zpow_mul]
      congr 2
      simp
    · rw [if_neg hb, if_neg hb]
  · rw [Matrix.mulVec_single_one]
    funext b
    rw [Matrix.col_apply, Pi.zero_apply, weylRep_E, Sl2Weyl.E_apply, if_neg (by simp)]

/-- The Hopf link with both components coloured by `V_2`: the state sum is `[9]`. -/
theorem braidValue_weylRep_two_sq
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) →
      (Fin 1 → ℤ) → K)
    (hω₀ : ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 2) = 1)
    (hω₁ : ω (ReshetikhinTuraev.Component.mk _ 1) (fun _ => 2) = 1) :
    braidValue (typeA 1) s (weylRep s 2 hs4) (fun _ _ => 2)
        (braiding (typeA 1) s (weylRep s 2 hs4) (weylRep s 2 hs4) [0])
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ j ∈ Finset.range 9, ((s ^ (4 * ((j : ℤ) - 4)) : Kˣ) : K) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braidValue_two_strands_of_mk_ne _ _ _ _ _ _ Braid.component_mk_sq_ne, hω₀, hω₁]
  simp only [twoStrandOp, if_true, Matrix.one_mul]
  obtain ⟨h00, h10, h01, h20, h11, h02, h21, h12, h22⟩ :=
    braiding_weylRep_two_mulVec_single s hs4 hq
  generalize braiding (typeA 1) s (weylRep s 2 hs4) (weylRep s 2 hs4) [0] = c at *
  have hc : ∀ x, (c * c) x x = (c.mulVec (c.mulVec (Pi.single x 1))) x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  simp only [weylRep_K, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hc, Nat.reduceAdd, Fin.sum_univ_three]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h00, h10, h01, h20, h11, h02, h21, h12, h22,
    Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp [twoRho_typeA_one, Finset.sum_range_succ, zpow_neg]
  field_simp
  ring

end QuantumInvariant

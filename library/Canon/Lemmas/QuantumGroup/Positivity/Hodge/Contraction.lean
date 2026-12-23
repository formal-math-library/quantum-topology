/-
Contractions of forms with coordinate fields.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.CoordMul

/-!
# Contractions of forms

The contraction with the field of a coordinate is the odd derivation dual to the coordinate
covectors.  It commutes with pullbacks by linear maps in the way of vectors.

## Main definitions and results

* `HodgeRiemann.Form.contract`, `HodgeRiemann.Form.contract_coordForm_mul`
* `HodgeRiemann.Form.linearMap_ext`: linear maps agree if they agree through products with
  coordinate covectors.
* `HodgeRiemann.Form.contract_pullback`: contraction after a pullback.
-/

open Finset

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d e : ℕ}

/-- The contraction with the field of the coordinate `a`. -/
def contract (a : Coord d) : Form d →ₗ[ℝ] Form d :=
  Coord.contract ℝ a

/-- The contraction is an odd derivation. -/
theorem contract_coordForm_mul (a b : Coord d) (f : Form d) :
    contract a (coordForm b * f) = (if b = a then f else 0) - coordForm b * contract a f := by
  refine eq_sub_of_add_eq' ?_
  have h := LinearMap.congr_fun (Coord.wedgeOne_mul_contract (R := ℝ) b a)
    (f : Finset (Coord d) → ℝ)
  rw [coordForm_mul_eq_wedgeOne, coordForm_mul_eq_wedgeOne]
  split_ifs at h ⊢ <;> exact h

theorem monomial_empty : monomial (∅ : Finset (Coord d)) = 1 := by
  rw [← exteriorEquiv_basis, basis_eq_prod, one_def]
  simp

theorem coordForm_mul_monomial {a : Coord d} {s : Finset (Coord d)} (h : ∀ b ∈ s, a < b) :
    coordForm a * monomial s = monomial (insert a s) := by
  have has : a ∉ s := fun ha => lt_irrefl a (h a ha)
  rw [coordForm_mul_eq_wedgeOne]
  change Coord.wedgeOne ℝ a (Pi.single s (1 : ℝ)) = _
  rw [wedgeOne_single, if_neg has, Coord.placeSign, filter_false_of_mem fun b hb => (h b hb).not_gt,
    card_empty, pow_zero, one_smul]
  rfl

/-- Linear maps on forms agree if they agree at `1` and agreement passes through the products with
coordinate covectors. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {G G' : Form d →ₗ[ℝ] M}
    (h1 : G 1 = G' 1)
    (hmul : ∀ a f, G f = G' f → G (coordForm a * f) = G' (coordForm a * f)) : G = G' := by
  have hmon : ∀ s, G (monomial s) = G' (monomial s) := fun s => by
    induction s using Finset.induction_on_min with
    | empty => rwa [monomial_empty]
    | insert m s hm ih =>
      rw [← coordForm_mul_monomial hm]
      exact hmul m _ ih
  refine LinearMap.ext fun f => ?_
  rw [← sum_smul_monomial f, map_sum, map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul, map_smul, hmon]

@[simp]
theorem contract_one (a : Coord d) : contract a (1 : Form d) = 0 := by
  refine Form.ext fun s => ?_
  change (if a ∈ s then 0 else Coord.placeSign a s • (1 : Form d) (insert a s)) = (0 : ℝ)
  split_ifs with h
  · rfl
  · have h1 : (1 : Form d) (insert a s) = 0 :=
      one_mem_gr (insert a s) (card_ne_zero_of_mem (mem_insert_self a s))
    exact (congrArg (_ • ·) h1).trans (smul_zero _)

/-- A pullback turns a contraction into that with the image of the coordinate field. -/
theorem contract_pullback (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (a : Coord d) (f : Form e) :
    contract a (pullback g f) =
      ∑ b, coordFun b (g (coordVec a)) • pullback g (contract b f) := by
  have key : contract a ∘ₗ (pullback g).toLinearMap =
      ∑ b, coordFun b (g (coordVec a)) • (pullback g).toLinearMap ∘ₗ contract b := by
    refine linearMap_ext ?_ fun c u hu => ?_
    · simp
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply] at hu ⊢
    simp only [contract_coordForm_mul, map_sub, map_mul, apply_ite (pullback g), map_zero,
      smul_sub, smul_ite, smul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
      ← mul_smul_comm,
      ← mul_sum, ← hu]
    rw [pullback_coordForm, sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, contract_coordForm_mul, smul_sub, smul_ite, smul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_mul]
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply] using LinearMap.congr_fun key f

end Form

end HodgeRiemann

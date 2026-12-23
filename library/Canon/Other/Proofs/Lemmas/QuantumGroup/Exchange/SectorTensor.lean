import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.Fibres
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Sector
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorPower

/-!
# The sector without tokens in the tensor power of modules

The comparison with the tensor power of modules carries a product of vectors to their pure tensor,
in the opposite order, and so the sector without tokens to the span of the pure tensors with
admissible summands and weights.

## Main results

* `Canon.WeightRepresentation.tensorPowerEquiv_powerVec`
* `Canon.WeightRepresentation.Summands.map_sector_nil`
-/

noncomputable section

open Finsupp
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {Z : WeightRepresentation D.weightLattice q}

/-- A product of a list is the pure tensor of its entries in the opposite order. -/
theorem tensorPowerEquiv_powerVec : ∀ (n : ℕ) (f : Fin n → Z.space),
    Z.tensorPowerEquiv n (powerVec Z n (List.ofFn f)) = PiTensorProduct.tprod k (f ∘ Fin.rev)
  | 0, f => by
    change (PiTensorProduct.isEmptyEquiv (Fin 0)).symm (1 : k) = _
    rw [PiTensorProduct.isEmptyEquiv_symm_apply, one_smul]
    exact congrArg _ (Subsingleton.elim _ _)
  | n + 1, f => by
    rw [List.ofFn_succ, powerVec_cons]
    change tensorSnoc k Z.space n
      (Z.tensorPowerEquiv n (powerVec Z n (List.ofFn fun j => f j.succ)) ⊗ₜ f 0) = _
    rw [tensorPowerEquiv_powerVec n, tensorSnoc_tmul]
    refine congrArg _ (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.rev_castSucc]

namespace Summands

variable {R : Type} (S : Summands Z R) (tok : I → R) (V : Set R) {m : ℕ} (col : Fin m → I → ℤ)
  (μ : I → ℤ)

/-- The sector without tokens is spanned by the pure tensors with admissible summands and
weights. -/
theorem map_sector_nil :
    (S.sector tok m [] V col μ).map (Z.tensorPowerEquiv m).toLinearMap =
      labelledSpan (fun a : R × (I → ℤ) =>
          ((S.rep a.1).weightSpace a.2).map (S.incl a.1).toLinearMap)
        fun a : Fin m → R × (I → ℤ) => (∀ j, (a j).1 ∈ V) ∧
          ((List.ofFn fun j => (a j).1).map S.wt).Perm (List.ofFn col) ∧ ∑ j, (a j).2 = μ := by
  have hp : ∀ f : Fin m → R, ((List.ofFn (f ∘ Fin.rev)).map S.wt).Perm ((List.ofFn f).map S.wt) :=
    fun f => (Equiv.Perm.ofFn_comp_perm Fin.revPerm f).map _
  rw [sector, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨r, ν, u, hV, hcol, hμ, rfl⟩, rfl⟩
    simp only [between, List.map_nil, List.nil_append, List.append_nil, LinearEquiv.coe_coe,
      SetLike.mem_coe, tensorPowerEquiv_powerVec]
    exact tprod_mem_labelledSpan (r := fun j => (r j.rev, ν j.rev))
      ⟨fun j => hV _, (hp r).trans hcol, (Equiv.sum_comp Fin.revPerm ν).trans hμ⟩
      fun j => Submodule.mem_map_of_mem (u j.rev).2
  · rintro _ ⟨a, x, ⟨hV, hcol, hμ⟩, hx, rfl⟩
    choose u hu hux using hx
    refine Submodule.subset_span ⟨_, ⟨fun j => (a j.rev).1, fun j => (a j.rev).2,
      fun j => ⟨u j.rev, hu j.rev⟩, fun j => hV _, (hp fun j => (a j).1).trans hcol,
      (Equiv.sum_comp Fin.revPerm fun j => (a j).2).trans hμ, rfl⟩, ?_⟩
    simp only [between, List.map_nil, List.nil_append, List.append_nil, LinearEquiv.coe_coe,
      tensorPowerEquiv_powerVec]
    refine congrArg _ (funext fun j => ?_)
    simp [hux]

end Summands

end Canon.WeightRepresentation

end

/-
Weight representations of a quantum group at the inverse parameter.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.QuantumGroup.WeightRep

/-!
# Weight representations at the inverse parameter

The relations between the `E_i` and the `F_i` on a weight representation do not change when `q` is
replaced by `q⁻¹`, while the elements `K_μ` are replaced by their inverses.

* `WeightRep.ofInv`: a weight representation at `q⁻¹`, read at `q`.
* `WeightRep.ofInv_K`: the elements `K_μ`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {p q : kˣ}

/-- A weight representation at the parameter `p = q⁻¹`, read as one at the parameter `q`: the same
module with the same operators and weight spaces. -/
def ofInv (hpq : p = q⁻¹) (M : WeightRep D k p) : WeightRep D k q where
  V := M.V
  weight := M.weight
  iSupIndep_weight := M.iSupIndep_weight
  iSup_weight := M.iSup_weight
  E := M.E
  F := M.F
  E_mem := M.E_mem
  F_mem := M.F_mem
  lie_self i x v hv := by
    have e : qInt (p ^ C.d i) (h i x) = qInt (q ^ C.d i) (h i x) := by rw [hpq, inv_pow, qInt_inv]
    rw [M.lie_self i x v hv, e]
  lie_of_ne := M.lie_of_ne
  serre_E i j hij := by
    have e := M.serre_E i j hij
    simpa only [qSerre, hpq, inv_pow, qBinomial_inv] using e
  serre_F i j hij := by
    have e := M.serre_F i j hij
    simpa only [qSerre, hpq, inv_pow, qBinomial_inv] using e

/-- The element `K_μ` at `q` is the element `K_(-μ)` at `q⁻¹`. -/
theorem ofInv_K (hpq : p = q⁻¹) (M : WeightRep D k p) (μ : X →+ ℤ) :
    (M.ofInv hpq).K μ = M.K (-μ) :=
  M.linearMap_ext fun x v hv => by
    have e : q ^ μ x = p ^ (-μ) x := by
      rw [hpq, AddMonoidHom.neg_apply, inv_zpow, zpow_neg, inv_inv]
    exact ((M.ofInv hpq).K_apply μ hv).trans (e ▸ (M.K_apply (-μ) hv).symm)

end Published3.QuantumGroup.WeightRep

end

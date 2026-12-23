import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Lemmas.Links3.QuantumGroup.IntegralSl2Module
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightString

/-!
# Weight spaces with the divided powers of quantum `sl₂`

A system `Canon.StringSystem` consists of independent weight spaces in a vector space and of
operators that obey, on the vectors of these spaces, the rules of the divided powers of quantum
`sl₂`. The weight spaces need not span the space.

* When they do, such a system is an official weight module of the integral form of quantum `sl₂`,
  and every official module over a field arises so from exactly one system.
* In general the operators preserve the sum of the weight spaces, and make it an official module.
-/

open QuantumGroup Published3.QuantumGroup

namespace Published3.Links.StringSystem

variable {k : Type*} [Field k] {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]

/-- Two linear maps that agree on weight spaces which span agree. -/
private theorem ext_weight {W : ℤ → Submodule k V} (hW : ⨆ n, W n = ⊤) {f g : Module.End k V}
    (h : ∀ n, ∀ v ∈ W n, f v = g v) : f = g :=
  LinearMap.ext fun v => by
    have hv : v ∈ ⨆ n, W n := hW ▸ Submodule.mem_top
    exact (iSup_le fun n v hv => h n v hv : ⨆ n, W n ≤ LinearMap.eqLocus f g) hv

/-- The official weight module of a system whose weight spaces span: the weight spaces and the
divided powers are the same. -/
def toOfficial (A : Canon.StringSystem q V) (hA : ⨆ n, A.W n = ⊤) : IntegralSl2Module q V where
  weight := A.W
  iSupIndep_weight := A.indep
  iSup_weight := hA
  E := A.e
  F := A.f
  E_mem := A.e_mem
  F_mem := A.f_mem
  E_zero := ext_weight hA A.e_zero
  F_zero := ext_weight hA A.f_zero
  E_mul_E a b := ext_weight hA fun n v hv => by
    rw [← otherQBinom_eq]
    exact A.e_e a b n v hv
  F_mul_F a b := ext_weight hA fun n v hv => by
    rw [← otherQBinom_eq]
    exact A.f_f a b n v hv
  E_F a b n v hv := by
    simp_rw [A.e_f a b n v hv, otherQChoose_eq, show n + (a : ℤ) - b = a - b + n by ring]

/-- The system of an official weight module over a field. -/
def ofOfficial (M : IntegralSl2Module q V) : Canon.StringSystem q V where
  W := M.weight
  e := M.E
  f := M.F
  indep := M.iSupIndep_weight
  e_zero _ v _ := by rw [M.E_zero, Module.End.one_apply]
  f_zero _ v _ := by rw [M.F_zero, Module.End.one_apply]
  e_mem := M.E_mem
  f_mem := M.F_mem
  e_e a b _ v _ := by
    rw [otherQBinom_eq, ← Module.End.mul_apply, M.E_mul_E, LinearMap.smul_apply]
  f_f a b _ v _ := by
    rw [otherQBinom_eq, ← Module.End.mul_apply, M.F_mul_F, LinearMap.smul_apply]
  e_f a b n v hv := by
    simp_rw [M.E_F a b n v hv, otherQChoose_eq, show n + (a : ℤ) - b = a - b + n by ring]
  f_e a b n v hv := by
    simp_rw [M.F_E a b hv, otherQChoose_eq, show -n + (a : ℤ) - b = a - b - n by ring]

/-- The systems whose weight spaces span are the official weight modules over a field, with the
same weight spaces and the same divided powers. -/
def equivOfficial :
    {A : Canon.StringSystem q V // ⨆ n, A.W n = ⊤} ≃ IntegralSl2Module q V where
  toFun A := toOfficial A.1 A.2
  invFun M := ⟨ofOfficial M, M.iSup_weight⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum of the weight spaces of a system is stable under the operators. -/
theorem isStable_iSup (A : Canon.StringSystem q V) : A.IsStable (⨆ n, A.W n) := fun r =>
  ⟨fun _ hx => (iSup_le fun n v hv => Submodule.mem_iSup_of_mem _ (A.e_mem r n v hv) :
      ⨆ n, A.W n ≤ (⨆ n, A.W n).comap (A.e r)) hx,
    fun _ hx => (iSup_le fun n v hv => Submodule.mem_iSup_of_mem _ (A.f_mem r n v hv) :
      ⨆ n, A.W n ≤ (⨆ n, A.W n).comap (A.f r)) hx⟩

/-- The operators of a system make the sum of its weight spaces an official weight module of the
integral form of quantum `sl₂`, with the same weight spaces. -/
theorem exists_official_iSup (A : Canon.StringSystem q V) :
    ∃ M : IntegralSl2Module q ↥(⨆ n, A.W n),
      (∀ n, (M.weight n).map (Submodule.subtype _) = A.W n) ∧
      (∀ a v, (M.E a v : V) = A.e a v) ∧ ∀ a v, (M.F a v : V) = A.f a v := by
  have h (n : ℤ) : ((A.restrict (isStable_iSup A)).W n).map (Submodule.subtype _) = A.W n :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact le_iSup A.W n)
  refine ⟨toOfficial (A.restrict (isStable_iSup A)) ?_, h, fun _ _ => rfl, fun _ _ => rfl⟩
  refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  exact iSup_congr h

end Published3.Links.StringSystem

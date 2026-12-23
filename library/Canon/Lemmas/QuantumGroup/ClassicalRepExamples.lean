/-
Examples of objects of `Rep(G)`.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.Lemmas.QuantumGroup.ClassicalRepModels

/-!
# Examples of `Rep(G)`

* `ClassicalRep.sl2Std k`: the defining representation of `SL₂`.
* `ClassicalRep.torusChar k x`: the character `x` of a torus.
-/

noncomputable section

universe u

namespace QuantumGroup

open ReductiveDatum

variable (k : Type u) [Field k] [CharZero k]

namespace ReductiveDatum.envelopingAlgebra

/-- The first basis vector of `k²` has weight `1`. -/
theorem single_zero_mem_weightSpace_sl2StdRep :
    Pi.single (0 : Fin 2) (1 : k) ∈ weightSpace sl2 k (sl2StdRep k) (1 : ℤ) :=
  mem_weightSpace.2 (sl2StdRep_h_single_zero k)

/-- The second basis vector of `k²` has weight `-1`. -/
theorem single_one_mem_weightSpace_sl2StdRep :
    Pi.single (1 : Fin 2) (1 : k) ∈ weightSpace sl2 k (sl2StdRep k) (-1 : ℤ) :=
  mem_weightSpace.2 (sl2StdRep_h_single_one k)

/-- The weight spaces of `k²` span it. -/
theorem iSup_weightSpace_sl2StdRep : ⨆ x, weightSpace sl2 k (sl2StdRep k) x = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : k) + v 1 • Pi.single (1 : Fin 2) (1 : k) := by
    ext j
    fin_cases j <;> simp
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem _ (single_zero_mem_weightSpace_sl2StdRep k)))
    (Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem _ (single_one_mem_weightSpace_sl2StdRep k)))

/-- The weight vectors span the Verma module. -/
theorem iSup_weightSpace_vermaRep : ⨆ x, weightSpace sl2 k (vermaRep k) x = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single n a =>
    exact Submodule.mem_iSup_of_mem _ (mem_weightSpace.2 fun μ => vermaRep_h_single k μ n a)

end ReductiveDatum.envelopingAlgebra

open ReductiveDatum.envelopingAlgebra

namespace ClassicalRep

/-- The defining representation of `SL₂` as an object of `Rep(SL₂)`. -/
def sl2Std : ClassicalRep sl2 k where
  V := Fin 2 → k
  ρ := sl2StdRep k
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := iSup_weightSpace_sl2StdRep k

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The character `x` of a torus as an object of `Rep(T)`. -/
def torusChar (x : Λ) : ClassicalRep (torus Λ) k where
  V := k
  ρ := torusRep k ((Int.castAddHom k).comp (AddMonoidHom.eval x))
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := top_le_iff.1 (le_iSup_of_le x fun a _ =>
    mem_weightSpace.2 fun μ => torusRep_h k _ μ a)

end ClassicalRep

end QuantumGroup

end

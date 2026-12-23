/-
Quotients of the objects of the category `Rep_q(G)` of a connected reductive group.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading

/-!
# Quotients in `Rep_q(G)`

The quotient of an object by a subspace that is stable under the quantum group and contains the
components of its vectors is an object.

## Main definition

* `QuantumGroup.LusztigRep.quotient`
-/

universe u

noncomputable section

namespace QuantumGroup.LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q) (M : Submodule k V.V) (hρ : ∀ a, ∀ v ∈ M, V.ρ a v ∈ M)
  (hM : ∀ x, ∀ v ∈ M, V.proj x v ∈ M)

include hM in
/-- The images of the graded pieces in such a quotient are independent. -/
theorem iSupIndep_map_mkQ : iSupIndep fun x => (V.weight x).map M.mkQ := by
  intro x
  refine Submodule.disjoint_def.2 fun u h1 h2 => ?_
  have h3 : (⨆ (y) (_ : y ≠ x), (V.weight y).map M.mkQ) ≤
      LinearMap.ker (M.mapQ M (V.proj x) (hM x)) := by
    refine iSup₂_le fun y hy => ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
      V.proj_of_mem_of_ne hv hy, Submodule.Quotient.mk_zero]
  obtain ⟨v, hv, rfl⟩ := h1
  have h4 := h3 h2
  rwa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply, V.proj_of_mem hv] at h4

/-- The quotient by a subspace that is stable under the quantum group and contains the components of
its vectors. -/
def quotient : LusztigRep G k q where
  V := V.V ⧸ M
  ρ := AlgHom.ofLinearMap
    { toFun := fun a => M.mapQ M (V.ρ a) (hρ a)
      map_add' := fun a b => Submodule.linearMap_qext _ <| LinearMap.ext fun v => by simp
      map_smul' := fun c a => Submodule.linearMap_qext _ <| LinearMap.ext fun v => by simp }
    (Submodule.linearMap_qext _ <| LinearMap.ext fun v => by simp)
    fun a b => Submodule.linearMap_qext _ <| LinearMap.ext fun v => by simp
  weight x := (V.weight x).map M.mkQ
  iSupIndep_weight := V.iSupIndep_map_mkQ M hM
  iSup_weight := by
    rw [← Submodule.map_iSup, V.iSup_weight, Submodule.map_top, Submodule.range_mkQ]
  K_apply μ x := by
    rintro _ ⟨v, hv, rfl⟩
    exact congrArg M.mkQ (V.K_apply μ x v hv)
  kBinomial_apply i c t x := by
    rintro _ ⟨v, hv, rfl⟩
    exact congrArg M.mkQ (V.kBinomial_apply i c t x v hv)
  E_mem i r x := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, V.E_mem i r x v hv, rfl⟩
  F_mem i r x := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, V.F_mem i r x v hv, rfl⟩
  finite_E i u := by
    obtain ⟨v, rfl⟩ := M.mkQ_surjective u
    exact (V.finite_E i v).subset fun r hr h => hr ((congrArg M.mkQ h).trans (map_zero _))
  finite_F i u := by
    obtain ⟨v, rfl⟩ := M.mkQ_surjective u
    exact (V.finite_F i v).subset fun r hr h => hr ((congrArg M.mkQ h).trans (map_zero _))

end QuantumGroup.LusztigRep

end

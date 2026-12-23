import Canon.Lemmas.ClassicalLanglands.BunDeterminant.AdjointPoint
import Canon.Lemmas.Comodule.WeightDecomposition

/-!
# Points of the torus that act trivially on the unipotent radical

A point of a torus acts trivially on a representation if all weights have the value one at it. So a
point of the maximal torus at which the positive roots have the value one acts trivially on the Lie
algebra of the unipotent radical.

## Main results

* `ClassicalLanglands.pointOp_eq_id`: the criterion by weights.
* `HopfAlgebra.BorelTorus.pointOp_radicalComodule`: the Lie algebra of the unipotent radical.
-/

noncomputable section

universe u

open TensorProduct WithConv

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
  {M : FDComod.{u, u} k (AddMonoidAlgebra k X)} {g : WithConv (AddMonoidAlgebra k X →ₐ[k] k)}

/-- A point of a torus acts on a weight vector by the value of the weight. -/
theorem pointOp_of_coact {χ : X} {v : M} (h : M.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ 1) :
    pointOp M g v = g.ofConv (AddMonoidAlgebra.single χ 1) • v := by
  simp [pointOp, h]

/-- A point of a torus at which the weights of a representation have the value one acts
trivially. -/
theorem pointOp_eq_id
    (h : ∀ (χ : X) (v : M), v ≠ 0 → M.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 →
      g.ofConv (AddMonoidAlgebra.single χ 1) = 1) : pointOp M g = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight (BialgHom.id k (AddMonoidAlgebra k X)) M v
  rw [LinearMap.id_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  have e := FDComod.mem_weightSpace.1 (hf χ)
  rw [show (BialgHom.id k (AddMonoidAlgebra k X)).toCoalgHom.toLinearMap = LinearMap.id from rfl,
    LinearMap.lTensor_id, LinearMap.id_apply] at e
  rw [pointOp_of_coact e, h χ _ (Finsupp.mem_support_iff.1 hχ) e, one_smul]

end ClassicalLanglands

open ClassicalLanglands

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X)

/-- The points of the torus act on the Lie algebra of the unipotent radical by conjugation. -/
theorem subtype_pointOp_radicalComodule (s : Multiplicative X →* k) (ξ : P.radicalLie) :
    P.radicalLie.subtype (show P.radicalLie from
      pointOp P.radicalComodule (toConv (AddMonoidAlgebra.lift k k X s)) ξ) =
        PointDerivation.adjoint (P.torusPoint s) ξ.1 := by
  refine Eq.trans ?_ (pointOp_adjointComodule (P.torusPoint s) ξ.1)
  refine Eq.trans ?_ (LinearMap.congr_fun (pointOp_restrict P.torus
    (adjointComodule k H) (AddMonoidAlgebra.lift k k X s)) ξ.1)
  refine Eq.trans ?_ (congrArg (fun z => TensorProduct.rid k (PointDerivation k H)
    ((AddMonoidAlgebra.lift k k X s).toLinearMap.lTensor _ z))
      (FDComod.rTensor_subtype_sub_coact ((adjointComodule k H).restrict P.torus.toCoalgHom)
        P.radicalLie P.radicalLie_coact_mem ξ))
  exact Submodule.subtype_rid_lTensor P.radicalLie
    (AddMonoidAlgebra.lift k k X s).toLinearMap (P.radicalComodule.coact ξ)

/-- **A point of the torus at which the positive roots have the value one** acts trivially on the
Lie algebra of the unipotent radical. -/
theorem pointOp_radicalComodule {g : WithConv (AddMonoidAlgebra k X →ₐ[k] k)}
    (hg : ∀ α ∈ P.positiveRoots, g.ofConv (AddMonoidAlgebra.single α 1) = 1) :
    pointOp P.radicalComodule g = LinearMap.id := by
  refine pointOp_eq_id fun χ v hv e => ?_
  by_cases h : χ = 0
  · rw [h]
    exact map_one g.ofConv
  refine hg χ ⟨h, (Submodule.ne_bot_iff _).2 ⟨P.radicalLie.subtype v, ⟨?_, ?_⟩, fun h => hv ?_⟩⟩
  · refine P.mem_weightSpace.2 fun s => ?_
    have h₁ : pointOp P.radicalComodule (toConv (AddMonoidAlgebra.lift k k X s)) v =
        s (Multiplicative.ofAdd χ) • v := by
      rw [pointOp_of_coact e]
      simp
    exact (P.subtype_pointOp_radicalComodule s v).symm.trans
      (congrArg (fun w => P.radicalLie.subtype w) h₁)
  · exact P.radicalLie_le_borelLie (Subtype.prop _)
  · exact Subtype.ext h

end HopfAlgebra.BorelTorus

end

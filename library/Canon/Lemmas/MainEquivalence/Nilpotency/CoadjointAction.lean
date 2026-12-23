import Canon.Lemmas.MainEquivalence.ConstantRank.TensorOperators
import Canon.Lemmas.MainEquivalence.LeviTwist.OppositeRadical
import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint

/-!
# The action of coadjoint vectors on a faithful representation

The trace form of a faithful representation of a connected reductive group identifies the linear
forms on the Lie algebra with its elements. So they act on the representation, and a form that acts
nilpotently is nilpotent.

## Main results

* `SatakeTheory.MainEquivalence.exists_coadjointAction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod
open _root_.MainEquivalence.LeviTwist (lieAction_dual_apply)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieActionLieRingModule lieActionLieModule

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Coadjoint vectors act on a faithful representation**, and those that act nilpotently are
nilpotent. -/
theorem exists_coadjointAction [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {V : FDComod.{u, u} k H}
    (hV : Algebra.adjoin k (FDComod.coeffSpan V : Set H) = ⊤) :
    ∃ t : coadjointComodule k H ⊗ V ⟶ V, ∀ l : Module.Dual k (PointDerivation k H),
      IsNilpotent (FDComod.Hom.toLinearMap t ∘ₗ TensorProduct.mk k _ V l : Module.End k V) →
        IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] l) := by
  have : Module.Finite k (PointDerivation k H) := (adjointComodule k H).isFinite
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  let B := LieModule.traceForm k (PointDerivation k H) V
  have hB : Function.Injective B := (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
    hH.eq_zero_of_forall_traceForm hφ hV
      (fun _ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) (LinearMap.congr_fun hξ)
  have hB' (x y z : PointDerivation k H) : B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
  let κ : PointDerivation k H ≃ₗ[k] Module.Dual k (PointDerivation k H) := .ofBijective B
    ⟨hB, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hB⟩
  let f : adjointComodule k H ≅ coadjointComodule k H :=
    isoOfLinearEquiv (N := coadjointComodule k H) κ
      (mem_homSubmodule_of_forall_lieAction fun ξ η ↦ LinearMap.ext fun ζ ↦
        (congrArg (fun x ↦ B x ζ) (lieAction_adjointComodule ξ η)).trans ((hB' ξ η ζ).trans
          ((congrArg (fun x ↦ -B η x) (lieAction_adjointComodule ξ ζ).symm).trans
            (lieAction_dual_apply (adjointComodule k H) ξ (B η) ζ).symm)))
  refine ⟨f.inv ▷ V ≫ adjointAction V, fun l hl ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := κ.surjective l
  refine (FurtherNotions.isNilpotentCoadjoint_iff_mem_nilpotentCone hH κ
    (traceForm_lieAdjointRepresentation V) ξ).2
      ((mem_nilpotentCone_iff_isNilpotent_action hV ξ).2 ?_)
  convert hl using 1
  refine LinearMap.ext fun v ↦ ?_
  change V.lieAction ξ v = V.lieAction (κ.symm (κ ξ)) v
  rw [κ.symm_apply_apply]

end SatakeTheory.MainEquivalence

end

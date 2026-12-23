import Canon.Lemmas.MainEquivalence.Nilpotency.TangentMatrix
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwahori

/-!
# Tangent vectors come from the ground field

Tangent vectors of a split group with values in an algebra are combinations of those over the field.

## Main results

* `HopfAlgebra.CellDatum.span_tangentBaseChange`
-/

noncomputable section

universe u

open TrivSqZeroExt

namespace HopfAlgebra

section

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] {R S : Type*} [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S]

/-- A map of algebras on the dual numbers. -/
def dualNumberMap (φ : R →ₐ[k] S) : DualNumber R →ₐ[k] DualNumber S :=
  DualNumber.lift ⟨((inlAlgHom k S).comp φ, DualNumber.eps), DualNumber.eps_mul_eps,
    fun _ ↦ Commute.all _ _⟩

theorem dualNumberMap_apply (φ : R →ₐ[k] S) (x : DualNumber R) :
    dualNumberMap φ x = inl (φ x.fst) + inr (φ x.snd) :=
  TrivSqZeroExt.ext (by simp [dualNumberMap, DualNumber.lift_apply_apply]) (by
    simp [dualNumberMap, DualNumber.lift_apply_apply])

/-- The point of the image of a tangent vector. -/
theorem tangentPoint_tangentBaseChange (φ : R →ₐ[k] S) (v : tangentSpace k H R) :
    tangentPoint (tangentBaseChange φ v) = pointsMap k H (dualNumberMap φ) (tangentPoint v) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_) <;>
    simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, dualNumberMap_apply, tangentBaseChange]

variable {X : Type*} [AddCommGroup X]

/-- Tangent vectors of a torus are natural. -/
theorem tangentBaseChange_torusTangent (φ : R →ₐ[k] S) (T : H →ₐc[k] AddMonoidAlgebra k X)
    (c : X →+ R) : tangentBaseChange φ (torusTangent T c) =
      torusTangent T ((φ : R →+ S).comp c) := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentBaseChange, tangentPoint_torusTangent, tangentPoint_torusTangent,
    pointsMap_torusPoint]
  congr 1
  ext x <;> simp [dualNumberMap_apply]

/-- Root vectors are natural. -/
theorem IsRootHom.tangentBaseChange_rootTangent {T : H →ₐc[k] AddMonoidAlgebra k X} {α : X}
    {u : H →ₐ[k] Polynomial k} (hu : IsRootHom (T : H →ₐ[k] AddMonoidAlgebra k X) α u)
    (φ : R →ₐ[k] S) : tangentBaseChange φ (hu.rootTangent R) = hu.rootTangent S := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentBaseChange, hu.tangentPoint_rootTangent, hu.tangentPoint_rootTangent,
    pointsMap_rootPoint]
  congr 1
  ext <;> simp [dualNumberMap_apply]

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) (R : Type*) [CommRing R] [Algebra k R]

include D in
/-- Tangent vectors with values in an algebra are combinations of those over the field. -/
theorem CellDatum.span_tangentBaseChange [Finite ι] [Module.Finite ℤ X] :
    Submodule.span R (Set.range fun v : tangentSpace k H k ↦
      tangentBaseChange (Algebra.ofId k R) v) = ⊤ := by
  have := Fintype.ofFinite ι
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : Module.IsTorsionFree ℤ X := inferInstance
  let b := Module.Free.chooseBasis ℤ X
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨⟨c, a⟩, rfl⟩ := (bigCellTangent_bijective (R := R) D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).2 v
  rw [bigCellTangent_apply]
  refine add_mem ?_ (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(D.isRootHom i).rootTangent k, (D.isRootHom i).tangentBaseChange_rootTangent _⟩))
  have hc : c = ∑ j, c (b j) • ((Algebra.ofId k R : k →+ R).comp
      ((Int.castAddHom k).comp (b.coord j).toAddMonoidHom)) := by
    refine AddMonoidHom.toIntLinearMap_injective (b.ext fun j ↦ ?_)
    simp [Finsupp.single_apply]
  rw [hc, map_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨torusTangent D.torus _, tangentBaseChange_torusTangent _ _ _⟩)

end HopfAlgebra

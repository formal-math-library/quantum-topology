import Canon.Lemmas.MainEquivalence.Nilpotency.TorusPart
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple

/-!
# Root vectors of a big cell

The tangent vectors of the root subgroups of a split reductive group span its Lie algebra with the
Lie algebra of the torus, and the brackets of opposite ones are the coroots.

## Main result

* `HopfAlgebra.CellDatum.nonempty_rootDecomposition`
-/

universe u

open FurtherNotions.Coroot

namespace HopfAlgebra

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {ι Y : Type*} [Finite ι] [AddCommGroup Y] {D : CellDatum k H ι X Y}

/-- **The root subgroups of a big cell** give root vectors. -/
theorem CellDatum.nonempty_rootDecomposition (hD : Function.Surjective D.torus) :
    Nonempty (RootDecomposition D.torus D.P) := by
  have := Fintype.ofFinite ι
  let e (i : ι) : PointDerivation k H := PointDerivation.mk ((D.isRootHom i).rootTangent k).1
    ((D.isRootHom i).rootTangent k).2
  have he (i) (f : H) : PointDerivation.toForm k H (e i) f = (D.root i f).coeff 1 :=
    (D.isRootHom i).coe_rootTangent f
  refine ⟨⟨e, hD, fun i h ↦ ?_, fun l i ↦ (D.isRootHom i).lie_torusLie (he i) l, fun i ↦
    lie_eq_torusLie (c := D.P.coroot' i) (D.isRootHom i) (D.isRootHom (D.opp i)) (he i)
      (he (D.opp i)) fun _ _ _ _ _ _ hs ht hb ↦ D.x_mul_x_opp i hs ht hb,
    eq_top_iff.2 fun ξ _ ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := (D.isRootHom i).1 Polynomial.X
    have h₁ := he i a
    rw [h, ha] at h₁
    simp at h₁
  · obtain ⟨⟨c, a⟩, h⟩ := (bigCellTangent_bijective (R := k) D.isRootHom D.lneg_nodup D.lpos_nodup
      D.mem_lneg_iff D.cell).2 ⟨PointDerivation.toForm k H ξ, PointDerivation.toForm_mul ξ⟩
    rw [bigCellTangent_apply] at h
    have h' : ξ = torusLie D.torus c + ∑ i, a i • e i := PointDerivation.ext fun f ↦ by
      refine (LinearMap.congr_fun (congrArg Subtype.val h) f).symm.trans ?_
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, coe_torusTangent,
        map_add, map_sum, map_smul]
      rfl
    rw [h']
    exact add_mem (Submodule.mem_sup_left ⟨c, rfl⟩) (sum_mem fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)))

end HopfAlgebra

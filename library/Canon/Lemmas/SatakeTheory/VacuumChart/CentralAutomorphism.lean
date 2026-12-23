import Canon.Lemmas.AffineGroup.Torsor.CentralAction
import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# Automorphisms of families of torsors by central points

A central point of a group acts on all families of torsors of the group.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.centralAut`: the automorphism by a central point.
* `SatakeTheory.CoarseFunctor.IsCentralPoint`: central points with values in the ground field.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} (T : TwoChartTorsor H C R) {z : H →ₐ[k] R}
  (hz : ∀ a, z.toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
    z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)))

include hz in
/-- A central point stays central over a larger ring. -/
theorem central_comp {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R') (a : H) :
    (f.comp z).toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
      (f.comp z).toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)) := by
  rw [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply, hz, LinearMap.rTensor_comp_apply]

/-- The automorphism of a family of torsors by a central point. -/
def centralAut : Hom (AlgHom.id k R) T T where
  map₀ := (T.P₀.centralAut (central_comp hz Algebra.TensorProduct.includeLeft)).toAlgHom
  map₁ := (T.P₁.centralAut (central_comp hz Algebra.TensorProduct.includeLeft)).toAlgHom
  map := (T.P.centralAut (central_comp hz Algebra.TensorProduct.includeLeft)).toAlgHom
  map_algebraMap₀ b := by
    rw [HopfAlgebra.AffineTorsor.Hom.map_algebraMap, Algebra.TensorProduct.map_id]
  map_algebraMap₁ b := by
    rw [HopfAlgebra.AffineTorsor.Hom.map_algebraMap, Algebra.TensorProduct.map_id]
  map_algebraMap b := by
    rw [HopfAlgebra.AffineTorsor.Hom.map_algebraMap, Algebra.TensorProduct.map_id]
  isEquivariant₀ := HopfAlgebra.AffineTorsor.Hom.isEquivariant _
  isEquivariant₁ := HopfAlgebra.AffineTorsor.Hom.isEquivariant _
  isEquivariant := HopfAlgebra.AffineTorsor.Hom.isEquivariant _
  comm₀ := AlgHom.ext fun a ↦ (T.ι₀.apply_centralAut (central_comp hz _) (fun a ↦ by simp)
    (central_comp hz _) a).symm
  comm₁ := AlgHom.ext fun a ↦ (T.ι₁.apply_centralAut (central_comp hz _) (fun a ↦ by simp)
    (central_comp hz _) a).symm

end ClassicalLanglands.BunG.TwoChartTorsor

/-- A point of a group with values in the ground field is central. -/
def SatakeTheory.CoarseFunctor.IsCentralPoint {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    (z : H →ₐ[k] k) : Prop :=
  ∀ a, z.toLinearMap.rTensor H (Coalgebra.comul a) =
    z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a))

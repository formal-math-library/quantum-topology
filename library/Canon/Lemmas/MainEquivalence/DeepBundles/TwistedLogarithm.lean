import Canon.Lemmas.MainEquivalence.DeepBundles.AdjointMatrix
import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalPoints

/-!
# Logarithms of points of a twisted unipotent radical

Let `M` be the subgroup of an affine group that is fixed by a cocharacter. A torsor under `M` twists
the unipotent radical of the attractor. In characteristic zero the points of the twisted radical are
the sections of a bundle, through the logarithm.

## Main results

* `MainEquivalence.IsAdjointMatrix.mem_radicalPoints_iff`
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : CharacterAction k H X} {l : X →+ ℤ} {B : Type u} [CommRing B] [Algebra k B] [CharZero k]
  [DecidableEq X] {I : Type*} [Fintype I]
  {G : Generators (k := k) (restrictAction (isStable_unipotentIdeal T l)).grading I}
  {c : I → I → H ⧸ fixedIdeal T l}

/-- **The logarithms of twisted points are the sections of a bundle.** -/
theorem IsAdjointMatrix.mem_radicalPoints_iff (hc : IsAdjointMatrix G c)
    {V : AffineTorsor k (H ⧸ fixedIdeal T l) B} {u : Points k (H ⧸ unipotentIdeal T l) V} :
    Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) u ∈
      radicalPoints V ↔ ∀ j, V.coaction.coact
        (((isPositiveGrading_unipotent T l).log u : _ →ₗ[k] V) (G.elem j)) =
      ∑ i, ((isPositiveGrading_unipotent T l).log u : _ →ₗ[k] V) (G.elem i) ⊗ₜ[k] c i j := by
  have hA := isPositiveGrading_unipotent T l
  let t := subgroupPoints (fixedIdeal T l) (structurePoint V)
  let u₁ := pointsMap k (H ⧸ unipotentIdeal T l) V.isAlgebraCoaction.algHom u
  let u₀ := pointsMap k (H ⧸ unipotentIdeal T l)
    (Algebra.TensorProduct.includeLeft : V →ₐ[k] V ⊗[k] (H ⧸ fixedIdeal T l)) u
  obtain ⟨u', hu'⟩ := exists_subgroupPoints_eq (unipotentIdeal T l)
    (g := t⁻¹ * subgroupPoints _ u₀ * (t⁻¹)⁻¹) (conj_unipotentIdeal T l (fun a ha ↦ by
      rw [← map_inv]
      exact subgroupPoints_vanish _ _ (attractorIdeal_le_fixedIdeal T l ha))
      fun a ha ↦ subgroupPoints_vanish _ _ ha)
  have h₁ : Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) u ∈
      radicalPoints V ↔ u₁ = u' := by
    rw [mem_twistedPoints_iff,
      and_iff_right ((Points.comap_leviHom_eq_one_iff T l).2 ⟨u, rfl⟩),
      ← (subgroupPoints_injective (attractorIdeal T l)).eq_iff, map_mul, map_mul, map_inv,
      Points.pointsMap_comap, Points.pointsMap_comap, subgroupPoints_comap_inclusionHom,
      subgroupPoints_comap_inclusionHom, subgroupPoints_comap_inclusionHom,
      ← (subgroupPoints_injective (unipotentIdeal T l)).eq_iff, hu', inv_inv]
  rw [h₁, ← (G.bijective_log hA).injective.eq_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have e₁ : (hA.log u₁ : _ →ₗ[k] V ⊗[k] (H ⧸ fixedIdeal T l)) (G.elem j) =
      V.coaction.coact ((hA.log u : _ →ₗ[k] V) (G.elem j)) := by
    rw [hA.log_pointsMap]
    rfl
  have e₂ : (hA.log u' : _ →ₗ[k] V ⊗[k] (H ⧸ fixedIdeal T l)) (G.elem j) =
      ∑ i, (hA.log u : _ →ₗ[k] V) (G.elem i) ⊗ₜ[k] c i j := by
    refine (hc _ (structurePoint V) (hA.log u₀) (hA.log u') ?_ j).trans ?_
    · exact subgroupTangent_log _ hA hu'
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA.log_pointsMap]
      change ((hA.log u : _ →ₗ[k] V) (G.elem i) ⊗ₜ[k] 1) * (1 ⊗ₜ[k] c i j) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change (hA.log u₁ : _ →ₗ[k] V ⊗[k] (H ⧸ fixedIdeal T l)) (G.elem j) =
    (hA.log u' : _ →ₗ[k] V ⊗[k] (H ⧸ fixedIdeal T l)) (G.elem j) ↔ _
  rw [e₁, e₂]

end MainEquivalence

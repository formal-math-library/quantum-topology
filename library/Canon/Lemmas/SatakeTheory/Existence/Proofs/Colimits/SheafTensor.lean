import Canon.Lemmas.SatakeTheory.Existence.MiddleTensor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves
import Canon.Lemmas.SatakeTheory.Existence.TupleTensor

/-!
# Tensor products of sheaves over a tuple

The tensor product of sheaves on spaces over operations is, at each position of a tuple of colours,
the tensor product of quasi-coherent sheaves on the prestack of points there.

## Main results

* `SatakeTheory.exists_sheafTensor`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {W L : SSet.{u + 1}}
  {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {a : W ⟶ animatedAlgebras k}
  (hW : SSet.leftFibrations (lift ω a)) {σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0}
  (τ : PointwiseTensor (moduleFamilyProj k))

/-- **The tensor product of sheaves over a tuple** is that of quasi-coherent sheaves at each of its
positions. -/
theorem exists_sheafTensor (s t : L ⟶ sheavesOver ω a σ₀) : ∃ u : L ⟶ sheavesOver ω a σ₀,
    (∀ h, pullback.lift (s ≫ toFamily _ _ _ σ₀) (t ≫ toFamily _ _ _ σ₀) h ≫ sheafTensor ω a τ =
      u ≫ toFamily _ _ _ σ₀) ∧ ∀ r, ∃ x pr v,
        IsPointwiseTensorOf (Prestack.qcohProj (positionPrestack hW σ₀ r))
          ![s ≫ positionSheaf hW σ₀ r, t ≫ positionSheaf hW σ₀ r] x pr
          (u ≫ positionSheaf hW σ₀ r) v := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨u, hu⟩ := exists_familyPair_map τ hp s t
  have hs : ∀ (s : L ⟶ sheavesOver ω a σ₀) r, s ≫ valueAt _ _ _ σ₀ r =
      (s ≫ positionSheaf hW σ₀ r) ≫ ofPositionSheaf hW r := fun s r => by
    rw [Category.assoc, positionSheaf_ofPositionSheaf]
  exact ⟨u, lift_toFamily_tensor τ hp hu, fun r => exists_isPointwiseTensorOf_position τ hp hu
    (toPositionPrestack hW r) (toPositionPrestack_base hW r) (hs s r) (hs t r) (hs u r)⟩

end SatakeTheory

end

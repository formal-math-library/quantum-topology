import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointCoproducts

/-!
# Direct images from a point of a perfect stack

The value of sheaves at a point of a perfect stack has a right adjoint, which is exact and preserves
coproducts.

## Main results

* `SatakeTheory.MainEquivalence.exists_rightAdjoint_pointValue`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} (hY : IsPerfectArtinStack Y)
  {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hv : (dgPoints.algebra Y).app _ v = algebraVertex R)

include hY

/-- **Direct images from a point exist**, are exact and preserve coproducts. -/
theorem exists_rightAdjoint_pointValue :
    ∃ (G : StableHomotopy (isStableCategory_moduleCategory R) ⥤
        StableHomotopy (isStableCategory_qcoh Y))
      (_ : StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_moduleCategory R)
        (pointValue hv) ⊣ G) (_ : G.CommShift ℤ), G.IsTriangulated ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G := by
  have hQ : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}) := hY.2.1.2.1
  have hM : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hQ
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hM
  obtain ⟨_, ι, S, hS, hdet⟩ := StableHomotopy.hasCompactGenerators.{u}
    (hC := isStableCategory_qcoh Y) hY.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory R) (preservesSmallColimits_pointValue hv)
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (hD := isStableCategory_moduleCategory R) hQ
      (preservesSmallColimits_pointValue hv)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory R)) := by
    obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory R
    exact locallySmall_hoFunctor hp.2.1
  have := Triangulated.isLeftAdjoint_of_compact_generators
    (F := StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_moduleCategory R)
      (pointValue hv)) S hS hdet
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (StableHomotopy.map
    (isStableCategory_qcoh Y) (isStableCategory_moduleCategory R) (pointValue hv))
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨_, adj, inferInstance, adj.isTriangulated_rightAdjoint,
    preservesCoproducts_of_pointValue hY hv adj⟩

end SatakeTheory.MainEquivalence

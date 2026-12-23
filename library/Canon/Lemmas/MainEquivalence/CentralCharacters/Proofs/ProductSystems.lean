import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Torsors.ConnectedProduct

/-!
# Local systems of a product of groups

## Main results

* `SatakeTheory.MainEquivalence.exists_reduction_product`: two local systems are the parts of one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsSpectral Opposite
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Local systems over the ground field are isomorphic to torsors over the curve. -/
theorem IsClosedPoint.exists_hom {H : Type u} [CommRing H] [HopfAlgebra k H]
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (hA : IsClosedPoint A) :
    ∃ (T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) (c : T.ConnectionAlongFst),
      Nonempty (A ⟶ ⟨⟨_, T⟩, c⟩) := by
  let g : A.toBunPoint.algebra ⟶ .of k k :=
    CommAlgCat.ofHom (AlgEquiv.ofBijective (Algebra.ofId k _) hA).symm
  obtain ⟨⟨⟨R, T⟩, c⟩, m, hm⟩ := A.exists_lift g
  obtain rfl : R = .of k k := IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) g m
  exact ⟨T, c, ⟨m⟩⟩

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {A : LocalSystemPoint X ((Spec (.of H₁)).asOver (Spec (.of k)))}
  {B : LocalSystemPoint X ((Spec (.of H₂)).asOver (Spec (.of k)))}

/-- **Two local systems over the ground field are the parts of one** for the product of the
groups. -/
theorem exists_reduction_product (hA : IsClosedPoint A) (hB : IsClosedPoint B) :
    ∃ (a : Reduction (FDComod.includeLeftBialgHom k H₁ H₂) X)
      (b : Reduction (FDComod.includeRightBialgHom k H₁ H₂) X), IsClosedPoint a.small ∧
        Nonempty (A ⟶ a.bundle) ∧ Nonempty (B ⟶ b.bundle) ∧ a.small = b.small := by
  obtain ⟨T₁, c₁, m₁⟩ := hA.exists_hom
  obtain ⟨T₂, c₂, m₂⟩ := hB.exists_hom
  obtain ⟨T, c, w₁, w₂, h₁, h₂⟩ := exists_isCompatible_product c₁ c₂
  exact ⟨⟨⟨⟨_, T₁⟩, c₁⟩, T, c, w₁, h₁⟩, ⟨⟨⟨_, T₂⟩, c₂⟩, T, c, w₂, h₂⟩, Function.bijective_id,
    m₁, m₂, rfl⟩

end SatakeTheory.MainEquivalence

end

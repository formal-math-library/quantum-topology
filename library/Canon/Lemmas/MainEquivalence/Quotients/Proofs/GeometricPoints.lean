import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints

/-!
# Isomorphisms of crystals are seen at geometric points

A crystal on a scheme of finite type over a field of characteristic zero is zero if its inverse
images at the points over algebraically closed fields are zero. So a map of crystals is an
isomorphism if it is one at these points.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_geometricPoints`: detection of zero crystals.
* `SatakeTheory.MainEquivalence.isIso_of_geometricPoints`: detection of isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Over (Spec (CommRingCat.of k))}

/-- A crystal is zero if its inverse images at all geometric points are zero. -/
theorem isZero_of_geometricPoints [LocallyOfFiniteType Y.hom] {M : SchemeCrystals Y}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y),
        IsZero ((schemeInverse y).obj M)) : IsZero M := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  refine isZero_of_forall_fieldBound (k := k) (X := Y) _ fun m =>
    (fieldBound_hoObj_iff F).2 fun R p hp hR n _ => ?_
  let W := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)
  change (dgPoints.algebra W.deRham).app _ p = algebraVertex R at hp
  let _ : Field R.1.zeroHomology := hR.1.toField
  let K := AlgebraicClosure R.1.zeroHomology
  obtain ⟨f, -⟩ := exists_map_resolvedAlgebra R (IsScalarTower.toAlgHom k R.1.zeroHomology K)
  let S := resolvedAlgebra (CommDGAlgCat.ofAlgebra k K)
  have hS : IsFieldAlgebra S := isFieldAlgebra_resolvedAlgebra K
  obtain ⟨e, he, hea⟩ := exists_edge_of_algebraEdge (S := S) f hp
  have hp' : (dgPoints.algebra W.deRham).app _ ((dgPoints W.deRham : SSet.{u + 1}).δ 0 e) =
      algebraVertex S := by
    rw [SSet.δ_naturality_apply, hea]
    exact (algebraEdge f).tgt_eq
  refine (forall_homologyVanishes_iff_of_fieldEdge F (SSet.Edge.mk e he rfl) hp hp' hR hS n).2 ?_
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k K)
  obtain ⟨y, z, -, hz⟩ := exists_schemePoint_over (A := CommAlgCat.of k K) (R := S) ε hp'
  have hv := forall_homologyVanishes_of_isZero_sheafPullback ((schemeDeRham k).map y) F (h K y) z n
  exact hz ▸ hv

/-- **Isomorphisms of crystals are seen at geometric points.** -/
theorem isIso_of_geometricPoints (hY : IsSeparatedFiniteType Y) {M N : SchemeCrystals Y}
    (f : M ⟶ N)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y),
        IsIso ((schemeInverse y).map f)) : IsIso f := by
  have := hY.2.1
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_geometricPoints fun K _ _ _ y => ?_)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map y))))
  exact (Triangle.isZero₃_iff_isIso₁ _ ((schemeInverse y).map_distinguished _ hT)).2 (h K y)

end SatakeTheory.MainEquivalence

end

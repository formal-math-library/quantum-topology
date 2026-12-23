import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors
import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.MainEquivalence.Centre.AdjointTranslation
import Canon.Lemmas.MainEquivalence.Centre.TorsorProduct
import Canon.Lemmas.MainEquivalence.LeviTwist.SectionsPullback
import Canon.Lemmas.MainEquivalence.Lines.Transformations
import Canon.Lemmas.FurtherProofs.BundleProducts.Determinants
import Canon.Lemmas.StatementNotions.InducedBundle.GroupHomomorphism

/-!
# The determinant line and twists by torsors of the centre

Let `Z` be a central subgroup of an affine group `G`.  Then `G × Z` acts on the Lie algebra of `G`
in the same way through the product with values in `G` and through the projection to `G`.  So the
determinant line on the stack of `G`-bundles has isomorphic inverse images along the two changes of
the group, and it is invariant under the twist by a torsor of `Z`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_pullback_bunTwist`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsStatement _root_.MainEquivalence.LeviTwist SatakeTheory.Tori WithConv
open scoped MonObj TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

section Restriction

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {A : Type u} [CommRing A]
  [HopfAlgebra k A] (π : H →ₐc[k] A)

/-- The inverse image of the determinant bundle along a homomorphism is the determinant bundle of
the restriction of the adjoint representation. -/
theorem nonempty_pullbackAlong_detAdjoint :
    Nonempty ((Bun.detAdjoint H X).pullbackAlong (π' := Bun.toBase) (inducedFamily π X) rfl ≅
      Bun.normalisedDet ((adjointComodule k H).restrict π.toCoalgHom)
        (Scheme.Modules.structureModule X.left)) :=
  Bun.nonempty_pullbackAlong_normalisedDet π (adjointComodule k H)
    (Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := X.left) ⊤⟩)

variable {π} {p : H →ₐc[k] A}

/-- The determinant line has isomorphic inverse images along two homomorphisms through which a group
acts in the same way on the Lie algebra. -/
theorem nonempty_iso_pullback_of_restrict_eq
    (h : (adjointComodule k H).restrict π.toCoalgHom = (adjointComodule k H).restrict p.toCoalgHom)
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L) :
    Nonempty (StackLine.Iso (L.pullback (bunStackMap X (algHomEquivSpec (π : H →ₐ[k] A))))
      (L.pullback (bunStackMap X (algHomEquivSpec (p : H →ₐ[k] A))))) := by
  have h₁ := Bun.isLineBundle_detAdjoint H X
  obtain ⟨i⟩ := nonempty_iso_sectionsLine hL h₁
  obtain ⟨a⟩ := nonempty_pullbackAlong_detAdjoint (X := X) π
  obtain ⟨b⟩ := nonempty_pullbackAlong_detAdjoint (X := X) p
  rw [h] at a
  exact ⟨(i.pullback _).trans ((sectionsPullbackIso π h₁).trans ((sectionsIso _ _
    (a.trans b.symm)).trans ((sectionsPullbackIso p h₁).symm.trans (i.symm.pullback _))))⟩

end Restriction

section Product

variable {K : Type u} [CommRing K] [HopfAlgebra k K]

omit [Algebra.FiniteType k H] in
/-- The identification of a product of affine groups is a homomorphism. -/
theorem isMonHom_specTensorIso_hom : IsMonHom (specTensorIso (k := k) H K).hom :=
  haveI : IsMonHom (algHomEquivSpec (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] K)) :=
    BorelTorus.isMonHom_algHomEquivSpec (FDComod.includeLeftBialgHom k H K)
  haveI : IsMonHom (algHomEquivSpec (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K)) :=
    BorelTorus.isMonHom_algHomEquivSpec (FDComod.includeRightBialgHom k H K)
  isMonHom_lift (algHomEquivSpec (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] K))
    (algHomEquivSpec (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K))

variable {i : H →ₐc[k] K} (hj : SchemeTorsor.IsCentralPoint (algHomEquivSpec (i : H →ₐ[k] K)))

omit [Algebra.FiniteType k H] in
variable (i) in
/-- The product of points with those of a subgroup, on functions. -/
theorem specTensorIso_hom_centralMul :
    (specTensorIso H K).hom ≫ centralMul (algHomEquivSpec (i : H →ₐ[k] K)) =
      algHomEquivSpec (toConv Algebra.TensorProduct.includeLeft *
        toConv ((Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K).comp
          (i : H →ₐ[k] K))).ofConv := by
  rw [centralMul, MonObj.comp_mul, specTensorIso_hom_fst, specTensorIso_hom_snd_assoc,
    algHomEquivSpec_mul, ofConv_toConv, ofConv_toConv, algHomEquivSpec_comp]

omit [Algebra.FiniteType k H] in
include hj in
/-- The points of a central subgroup are central. -/
theorem isCentralPoint_toConv {R : Type u} [CommRing R] [Algebra k R] (z : K →ₐ[k] R) :
    SatakeTheory.IsCentralPoint (toConv (z.comp (i : H →ₐ[k] K))) := fun S _ _ φ h => by
  have e := hj (algHomEquivSpec (φ.comp z)) (algHomEquivSpec h.ofConv)
  rw [← algHomEquivSpec_comp] at e
  exact ofConv_injective (algHomEquivSpec.injective
    ((algHomEquivSpec_mul _ _).trans (e.trans (algHomEquivSpec_mul _ _).symm)))

omit [Algebra.FiniteType k H] in
include hj in
/-- The product with a central subgroup comes from a map of bialgebras. -/
theorem exists_bialgHom_centralMul : ∃ π : H →ₐc[k] H ⊗[k] K,
    algHomEquivSpec (π : H →ₐ[k] H ⊗[k] K) =
      (specTensorIso H K).hom ≫ centralMul (algHomEquivSpec (i : H →ₐ[k] K)) := by
  have := isMonHom_centralMul hj
  have := isMonHom_specTensorIso_hom (k := k) (H := H) (K := K)
  have : IsMonHom ((specTensorIso H K).hom ≫ centralMul (algHomEquivSpec (i : H →ₐ[k] K))) :=
    inferInstance
  exact StatementNotions.exists_bialgHom _

include hj in
/-- The product with a central subgroup acts on the Lie algebra through the first factor. -/
theorem restrict_eq_of_centralMul {π : H →ₐc[k] H ⊗[k] K}
    (hπ : algHomEquivSpec (π : H →ₐ[k] H ⊗[k] K) =
      (specTensorIso H K).hom ≫ centralMul (algHomEquivSpec (i : H →ₐ[k] K))) :
    (adjointComodule k H).restrict π.toCoalgHom =
      (adjointComodule k H).restrict (FDComod.includeLeftBialgHom k H K).toCoalgHom := by
  have e := algHomEquivSpec.injective (hπ.trans (specTensorIso_hom_centralMul i))
  have h : π.toCoalgHom.toLinearMap.lTensor _ ∘ₗ adjointCoact k H =
      (FDComod.includeLeftBialgHom k H K).toCoalgHom.toLinearMap.lTensor _ ∘ₗ adjointCoact k H :=
    LinearMap.ext fun ξ => (congrArg (fun φ : H →ₐ[k] H ⊗[k] K =>
      φ.toLinearMap.lTensor _ (adjointCoact k H ξ)) e).trans
        (lTensor_adjointCoact_mul (isCentralPoint_toConv hj _) _ ξ)
  unfold FDComod.restrict
  congr 2

/-- The inverse image of a line along a homomorphism from a product of affine groups goes through
the bundles of the spectrum of the tensor product. -/
theorem nonempty_iso_pullback_specTensorIso [Algebra.FiniteType k (H ⊗[k] K)]
    {ρ : hopfGroup k H ⊗ hopfGroup k K ⟶ hopfGroup k H} [IsMonHom ρ] {π : H →ₐc[k] H ⊗[k] K}
    (hπ : algHomEquivSpec (π : H →ₐ[k] H ⊗[k] K) = (specTensorIso H K).hom ≫ ρ)
    (L : StackLine (bunStack X (hopfGroup k H))) :
    haveI := isMonHom_specTensorIso_hom (k := k) (H := H) (K := K)
    Nonempty (StackLine.Iso ((L.pullback (bunStackMap X (algHomEquivSpec
      (π : H →ₐ[k] H ⊗[k] K)))).pullback (bunStackMap X (specTensorIso H K).inv))
        (L.pullback (bunStackMap X ρ))) := by
  have := isMonHom_specTensorIso_hom (k := k) (H := H) (K := K)
  obtain rfl : (specTensorIso H K).inv ≫ algHomEquivSpec (π : H →ₐ[k] H ⊗[k] K) = ρ := by
    rw [hπ, Iso.inv_hom_id_assoc]
  obtain ⟨α⟩ := nonempty_bunStackMap_comp X (specTensorIso H K).inv
    (algHomEquivSpec (π : H →ₐ[k] H ⊗[k] K))
  exact ⟨(L.pullbackCompIso _ _).trans (L.pullbackTransform α)⟩

/-- **The determinant line is invariant** under the twist by a torsor of a central subgroup. -/
theorem nonempty_iso_pullback_bunTwist [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [Algebra.FiniteType k K] {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    (ξ : SchemeTorsor (hopfGroup k K) X) :
    haveI := isMonHom_centralMul hj
    Nonempty (StackLine.Iso L
      (L.pullback (bunTwist (centralMul (algHomEquivSpec (i : H →ₐ[k] K))) ξ))) := by
  have := isMonHom_centralMul hj
  have := isMonHom_specTensorIso_hom (k := k) (H := H) (K := K)
  have : Algebra.FiniteType k (H ⊗[k] K) := .trans (S := H) inferInstance inferInstance
  obtain ⟨π, hπ⟩ := exists_bialgHom_centralMul hj
  obtain ⟨t⟩ := nonempty_iso_pullback_of_restrict_eq (restrict_eq_of_centralMul hj hπ) hL
  obtain ⟨a⟩ := nonempty_iso_pullback_specTensorIso hπ L
  obtain ⟨b⟩ := nonempty_iso_pullback_specTensorIso
    (π := FDComod.includeLeftBialgHom k H K) (ρ := fst _ _) (specTensorIso_hom_fst).symm L
  obtain ⟨α⟩ := nonempty_hom_bunProd_fst (G := hopfGroup k H) ξ
  let c := (b.symm.trans ((t.symm.pullback _).trans a)).pullback (bunProd ξ)
  exact ⟨L.pullbackIdIso.symm.trans ((L.pullbackTransform α).trans
    ((L.pullbackCompIso _ _).symm.trans (c.trans (L.pullbackCompIso _ _))))⟩

end Product

end SatakeTheory.MainEquivalence

end

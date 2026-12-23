import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocalProductMaps

/-!
# The chart of slice data times jets

Slice data over `R` with an open piece `U = Spec R` of the lattice ambient, over which the slice of
the universal jet lies and is closed in the whole preimage, give over `U × Amb b` the map to pairs
as the shear by the jets followed by the graft, between closed immersions.

## Main results

* `LanglandsSatake.SliceData.exists_jetSliceGeometry`: the geometry of the map to pairs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands
  ClassicalLanglands.ProperComparison

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- The matrices of the universal jet over an algebra have right inverses. -/
theorem exists_jetSliceMatrix_mul_eq_one (a : ℕ) (R : Type u) [CommRing R] [Algebra k R]
    (j : Fin ρ.count) : ∃ T, jetSliceMatrix ρ a j R * T = 1 :=
  ⟨_, Matrix.mul_nonsing_inv _ (isUnit_det_jetSliceMatrix ρ a j R)⟩

namespace SliceData

variable {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ a b R)

/-- The slice times the jets of order `2a`. -/
abbrev jetPointHom : parameterSpace (k := k) (R ⊗[k] JetAlgebra k H (2 * a)) ⟶
    graphAmbient ρ a b :=
  D.pointHom (fun j => jetSliceMatrix ρ a j R) fun j => isUnit_det_jetSliceMatrix ρ a j R

variable [Algebra.Smooth k R] [Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * a))]
  (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k) [IsOpenImmersion u.left]
  (hq : D.jetPointHom.left ≫ (graphLattice ρ a b).left =
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * a)))) ≫ u.left)
  (hsub : Set.range D.jetPointHom.left ⊆
    Set.range ((graphLattice ρ a b).left ⁻¹ᵁ u.left.opensRange).ι)
  (hclosed : IsClosedImmersion (IsOpenImmersion.lift _ D.jetPointHom.left hsub))

include hq hclosed in
/-- **Over the piece times the ambient the map to pairs is the shear by the jets followed by the
graft, between closed immersions.** -/
theorem exists_jetSliceGeometry :
    ∃ (γ : familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * a)) a ⟶ restrictOpen (graphPairs ρ a b)
        (toSchemeHom (pairVarietyHom ρ a b) ⁻¹ᵁ pairBase ρ u))
      (ι : familyVariety ρ R a ⟶ restrictOpen (latticePairs ρ b) (pairBase ρ u)),
      IsClosedImmersion (toSchemeHom γ) ∧ IsClosedImmersion (toSchemeHom ι) ∧
      γ ≫ openInclusion (graphPairs ρ a b) (toSchemeHom (pairVarietyHom ρ a b) ⁻¹ᵁ pairBase ρ u) =
        ObjectProperty.homMk (prod.lift (familyParameter ρ (R ⊗[k] JetAlgebra k H (2 * a)) a ≫
          D.jetPointHom) (ρ.ambientProjection a (R ⊗[k] JetAlgebra k H (2 * a)))) ∧
      ι ≫ openInclusion (latticePairs ρ b) (pairBase ρ u) = ObjectProperty.homMk
        (prod.lift (familyParameter ρ R a ≫ u) (D.graftHom ≫ ρ.ambientProjection b R)) ∧
      γ ≫ restrictHom (pairVarietyHom ρ a b) (pairBase ρ u) _ le_rfl =
        (ObjectProperty.homMk (familyMap ρ a
          (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a))
            (fun j => jetSliceMatrix ρ a j R) (exists_jetSliceMatrix_mul_eq_one a R)) :
          familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * a)) a ⟶ familyVariety ρ R a) ≫ ι := by
  have := D.isClosedImmersion_graftHom
  exact exists_sectionGeometry ρ _ _ u D.jetPointHom hq
    (IsOpenImmersion.lift _ D.jetPointHom.left hsub)
    (IsOpenImmersion.lift_fac _ _ _) D.graftHom D.graftHom_parameter
    (D.pointHom_graphAct (fun j => jetSliceMatrix ρ a j R)
      (fun j => isUnit_det_jetSliceMatrix ρ a j R) (exists_jetSliceMatrix_mul_eq_one a R))

end SliceData

end SatakePackage.LanglandsSatake

end

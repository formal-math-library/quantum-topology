import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DimensionParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartData
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetProducts

/-!
# Pairs of modules are invariant under the jets of the second factor

The action of the jets on a window, written with graphs, is the action on the product of the jets
and the window.  So the inverse images of `A ⊠ B` along `1 × act` and `1 × pr` agree when `B` is
invariant under the jets, and `A ⊠ B` vanishes where `A` does in the first factor.

## Main results

* `LanglandsSatake.jetActMap_hom`: the two forms of the action.
* `LanglandsSatake.nonempty_holPull_externalProduct_jetAct_iso`: the invariance of `A ⊠ B`.
* `LanglandsSatake.vanishesOn_externalProduct_pair`: the support of `A ⊠ B`.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_line smooth_coordinates

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a : ℕ} [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- **The action of the jets through their graphs is their action.** -/
theorem jetActMap_hom : (jetActMap ρ a).hom = jetAction ρ a := by
  have h : ρ.ambientAction a =
      prod.lift (familyParameter ρ (JetAlgebra k H (2 * a)) a ≫ jetGraph ρ a)
        (ρ.ambientProjection a (JetAlgebra k H (2 * a))) ≫ graphAct ρ a a :=
    (lift_translationGraph_act ρ (fun j => ρ.jetMatrix j a)
      fun j => ρ.jetMatrix_rightInverse j a).symm
  rw [jetAction, h, prod.comp_lift_assoc]
  refine congrArg (· ≫ graphAct ρ a a) (Limits.prod.hom_ext ?_ ?_)
  · refine (prod.map_fst _ _).trans (Eq.trans ?_ (prod.lift_fst _ _).symm)
    exact (congrArg (· ≫ jetGraph ρ a)
      (familyProductIso_inv_parameter ρ a _).symm).trans (Category.assoc _ _ _)
  · refine (prod.map_snd _ _).trans (Eq.trans ?_ (prod.lift_snd _ _).symm)
    exact (Category.comp_id _).trans (familyProductIso_inv_projection ρ a _).symm

/-- The shear by the jets turns the projection into the action. -/
theorem jetShear_hom_snd :
    (jetShear ρ (𝟙 (jetVariety k H a))).hom ≫ prodVarietySnd _ _ = jetActMap ρ a := by
  refine ObjectProperty.hom_ext _ ((shearHom_jet_snd (ρ := ρ) _).trans ?_)
  refine congrArg (· ≫ graphAct ρ a a) (Limits.prod.hom_ext ?_ ?_)
  · rw [prod.lift_fst]
    exact (congrArg (prod.fst ≫ ·) (Category.id_comp _)).trans (prod.map_fst _ _).symm
  · rw [prod.lift_snd]
    exact (Category.comp_id _).symm.trans (prod.map_snd _ _).symm

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {A : SheafOfModules.{u}
    (differentialOperatorSheaf (ambientVariety ρ N).obj)} (hA : IsHolonomicDModule A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ a).obj)}
  (hB : IsHolonomicDModule B)
  (hBinv : IsInvariantAlong (ρ.ambientAction a)
    (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B)

include hG in
/-- The action and the projection have the dimension of the jets. -/
theorem smoothOfRelativeDimension_jetActMap :
    SmoothOfRelativeDimension (jetsDimension k H (2 * a))
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom.left ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (jetActMap ρ a).hom.left := by
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (jetVariety k H a).obj.hom :=
    smoothOfRelativeDimension_jets hG (2 * a)
  have h₁ := smoothOfRelativeDimension_prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)
    (jetsDimension k H (2 * a))
  refine ⟨h₁, ?_⟩
  have : IsIso (jetShear ρ (𝟙 (jetVariety k H a))).hom.hom.left :=
    (((ObjectProperty.ι _) ⋙ Over.forget _).mapIso (jetShear ρ (𝟙 (jetVariety k H a)))).isIso_hom
  have h₂ : SmoothOfRelativeDimension (0 + jetsDimension k H (2 * a))
      ((jetShear ρ (𝟙 (jetVariety k H a))).hom.hom.left ≫
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom.left) := inferInstance
  rw [zero_add] at h₂
  rw [← jetShear_hom_snd]
  exact h₂

include hA hB hBinv in
omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **`A ⊠ B` is invariant along the jets of the second factor.** -/
theorem isInvariantAlong_externalProduct_jetAct :
    IsInvariantAlong (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom)
      (prod.map (𝟙 (ambientVariety ρ N).obj)
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom)
      (((externalProduct (ambientVariety ρ N).obj (ambientVariety ρ a).obj).obj A).obj B) := by
  have := (ambientVariety ρ N).property.1
  have := (ambientVariety ρ a).property.1
  have := (prodVariety (jetVariety k H a) (ambientVariety ρ a)).property.1
  have := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * a)) a).1
  obtain ⟨e⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong
    (familyProductIso ρ a (JetAlgebra k H (2 * a))).inv _ _ hB.isQuasicoherent hBinv
  refine isInvariantAlong_externalProduct _ _ _ _ hA.isQuasicoherent hB.isQuasicoherent
    (isHolonomicDModule_externalProduct
      (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.1 hA hB).isQuasicoherent
    (isInvariantAlong_of_nonempty_iso _ _ hA.isQuasicoherent ⟨Iso.refl _⟩)
    (isInvariantAlong_of_nonempty_iso _ _ hB.isQuasicoherent ⟨?_⟩)
  exact (transferPullbackCongr (jetActMap_hom ρ)).app B ≪≫ e ≪≫
    (transferPullbackCongr (familyProductIso_inv_projection ρ a _)).app B

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (eM : M.obj ≅ (singleFunctor _ 0).obj
    (((externalProduct (ambientVariety ρ N).obj (ambientVariety ρ a).obj).obj A).obj B))

include hG hA hB hBinv eM in
/-- **The inverse images of `A ⊠ B` along the action and the projection agree.** -/
theorem nonempty_holPull_externalProduct_jetAct_iso :
    Nonempty ((Q.holPull (ObjectProperty.homMk
        (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
          prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
            prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
      (Q.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
          prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
            prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M) := by
  obtain ⟨hp, ha⟩ := smoothOfRelativeDimension_jetActMap ρ (a := a) hG
  let d := jetsDimension k H (2 * a)
  have h₀ : SmoothOfRelativeDimension 0 (𝟙 (ambientVariety ρ N).obj : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  have ha' : SmoothOfRelativeDimension d (toSchemeHom (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
      prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
        prodVariety (ambientVariety ρ N) (ambientVariety ρ a))) := by
    have h :=  smoothOfRelativeDimension_prod_map
      (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom 0 d
    rwa [zero_add] at h
  have hp' : SmoothOfRelativeDimension d (toSchemeHom (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj)
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
      prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
        prodVariety (ambientVariety ρ N) (ambientVariety ρ a))) := by
    have h :=  smoothOfRelativeDimension_prod_map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom 0 d
    rwa [zero_add] at h
  exact nonempty_holPull_iso_of_isInvariantAlong (P := Q) eM
    (isHolonomicDModule_externalProduct
      (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.1 hA hB) _ _ d
    (isInvariantAlong_externalProduct_jetAct ρ hA hB hBinv)

variable (I : HolonomicInputs Q) {off : (ambientVariety ρ N).obj.left.Opens}

include hA hB eM in
omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- **`A ⊠ B` vanishes where `A` does.** -/
theorem vanishesOn_externalProduct_pair (hoff : IsZeroOn A off) :
    I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
      (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ off) M := by
  have := (ambientVariety ρ N).property.1
  have := (ambientVariety ρ a).property.1
  refine (vanishesOn_single_iff I _ M (isHolonomicDModule_externalProduct (prodVariety
    (ambientVariety ρ N) (ambientVariety ρ a)).property.1 hA hB).isQuasicoherent eM).2 ?_
  refine isZeroOn_externalProduct (S := (off : Set (ambientVariety ρ N).obj.left)ᶜ) (T := Set.univ)
    off.2.isClosed_compl isClosed_univ
    (fun W hW W' hW' => hoff W' fun t ht => not_not.1 fun h => Set.disjoint_left.1 hW (hW' ht) h)
    (fun W hW W' hW' => ?_) _ (Set.disjoint_left.2 fun t ht h => h.1 ht)
  exact isZeroOn_bot _ W' fun t ht => Set.disjoint_left.1 hW (hW' ht) trivial

end SatakePackage.LanglandsSatake

end

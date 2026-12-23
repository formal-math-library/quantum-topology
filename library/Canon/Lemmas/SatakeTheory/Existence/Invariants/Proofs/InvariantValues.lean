import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantArrows
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionFunctor
import Canon.Lemmas.SatakeTheory.Existence.Pairs.ExternalValues
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.Values

/-!
# Maps over one label into products with representations without invariants

On the classifying stack of a reductive group a representation without invariants has no global
sections.  So there is only one map from a sheaf pulled back from the local Hecke space over one
label to the product of the representation with such a sheaf.

## Main results

* `SatakeTheory.IsGivenAtLabels.exists_isRepresentationClass`: the sheaf at the only label.
* `SatakeTheory.hom_eq_of_isGivenAtLabels`: there is only one map.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack InfinityFoundations
  LanglandsSpectral.RankOne InfinityCat.Operators
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A]
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  {X : Over (Spec (CommRingCat.of k))}

/-- **An object given at its only label by a representation** is that of the sheaf of the
representation. -/
theorem IsGivenAtLabels.exists_isRepresentationClass (hη : IsClassifyingStack k A η)
    {U : FDComod.{u, u} k A} {O : (spaceSheaves (spectralSpace X W)) _⦋0⦌}
    (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule U) O) :
    ∃ (h : O.1 = wholeVertex 0) (E : (QCoh W : SSet.{u + 1}) _⦋0⦌),
      IsRepresentationClass η (degreeZero U) (sheafClass E) ∧
        AreNaturallyEquivalentOver (moduleFamilyProj k)
          (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
          (onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ sectionMap W E) := by
  obtain ⟨h, E', hE', e⟩ := hO
  obtain ⟨c, hc, -⟩ := SatakeTheory.exists_isRepresentationClass hη
  obtain ⟨s, x, hs, -, hx⟩ := hc (degreeZero U)
  refine ⟨h, x, ⟨s, x, hs, rfl, hx⟩, ?_⟩
  have hR : classEvaluation X W 0 ≫ sectionMap _ ((underlyingPullback
      (ObjectProperty.homMk (powerEval W 1 0) : prestackPower W 1 ⟶ W)).app _ x) =
      onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ sectionMap W x := by
    rw [sectionMap_pullback, ← Category.assoc, classEvaluation_powerEval, Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_trans (isCoCartesianFibration_moduleFamilyProj k) e
    ((congrArg (AreNaturallyEquivalentOver _ _) hR).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη hE'
          (isRepresentationSheaf_powerEval hs U hx))))

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (τ : PointwiseTensor (moduleFamilyProj k))
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]
  {F : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  {G : OneLabelFunctor D (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}

include hA in
/-- **There is only one map** from a sheaf on the local Hecke space over one label to the product
of such a sheaf with a representation without invariants. -/
theorem hom_eq_of_isGivenAtLabels (hη : IsClassifyingStack k A η) {U : FDComod.{u, u} k A}
    (hU : ∀ f : 𝟙_ (FDComod k A) ⟶ U, f = 0) {O : (spaceSheaves (spectralSpace X W)) _⦋0⦌}
    (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule U) O) {V : C × D}
    (e₁ : F.toFunctor.obj V.1 ≅ HomotopyCategory.mk O)
    (h₁ : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) e₁.hom)
    {a b : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory}
    (e₂ : G.toFunctor.obj V.2 ≅ (mapHomotopyCategory ((truncation 2).map
      (middleSheaves.fromChains k H (spectralSpace X W)))).obj a)
    (h₂ : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      e₂.hom)
    {d d' : (mapHomotopyCategory ((truncation 2).map
      (middleSheaves.fromChains k H (spectralSpace X W)))).obj b ⟶
        (actionFunctor hH W τ F G).toFunctor.obj V}
    (hd : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d)
    (hd' : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d') :
    d = d' := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  have : Algebra.Smooth k A := hA.1
  have : Injective U.toComod := injective_comod hA _
  have hq : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have hW := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨_, adj, -⟩ := exists_pushforward_toPoint hq W hW.2.1 hW.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq W)
    (isSymMonFunctor_pullback hq (toPoint W)) adj
  obtain ⟨h₀, E, hE, e⟩ := hO.exists_isRepresentationClass hη
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  obtain ⟨z, hz₁, hz₂, i, hi⟩ := OneLabelFunctor.exists_iso_external (spaceAction_proj _ H τ)
    (isCoCartesianFibration_actionPairs hH W) (fun _ => isCoCartesianEdge_spaceAction hH W τ)
    (hasTuples_spectralSheaves X W) (hasTuples_middleSheaves hH W) (hasTuples_middleSheaves hH W)
    (F := F) (G := G) (V := V) e₁ h₁ e₂ h₂
  subst hz₁
  let Q := indexFunctor (middleSheaves.proj k H (spectralSpace X W))
  let j : (actionFunctor hH W τ F G).toFunctor.obj V ≅
    HomotopyCategory.mk ((spaceAction (spectralSpace X W) H τ).app _ z) := i
  have hj : Q.IsHomLift (𝟙 (steps 1)) j.hom := hi
  have hc {x} {f : x ⟶ (actionFunctor hH W τ F G).toFunctor.obj V}
      (hf : Q.IsHomLift (𝟙 (steps 1)) f) : Q.IsHomLift (𝟙 (steps 1)) (f ≫ j.hom) := inferInstance
  have hz := congrArg (HomotopyCategory.mk
    (V := (truncation 2).obj (middleSheaves k H (spectralSpace X W)))) hz₂
  have h₃ := IsHomLift.codomain_eq Q (𝟙 (steps 1)) e₂.hom
  let adj₀ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (toPoint W))
  exact (cancel_mono j.hom).1 (hom_eq_of_isZero_sections (leftFibrations_chains (X := X) hH).1 adj₀
    hW τ (isZero_sections_of_isRepresentationClass hW hη hU hE adj₀) h₀ e (Iso.refl _)
    (IsHomLift.id (IsHomLift.codomain_eq _ (𝟙 (steps 1)) e₁.hom)) (eqToIso hz)
    (IsHomLift.eqToHom_codomain_lift_id hz h₃) (hc hd) (hc hd'))

end SatakeTheory

end

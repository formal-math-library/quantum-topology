import Canon.Bridge.Proofs.DerivedGeometry.ExteriorProductExistence
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.DetectedUnit

/-!
# Sheaves are linear over the ground field

Over a field `k` of characteristic zero the scalars act on the structure sheaf of the point, hence
on every structure sheaf, and through tensor products on all sheaves.  So the triangulated category
of sheaves on a prestack is linear over `k`, and pullbacks and tensor products are linear.  It is
cocomplete, so idempotents split.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.linearColours`: the linear structure of the monoidal category, with
  `SatakeTheory.CoarseFunctor.monoidalLinearColours` and
  `SatakeTheory.CoarseFunctor.linear_pullbackColourMap`.
* `SatakeTheory.CoarseFunctor.hoEvaluation_smul`: scalars act on values by multiplication.
* Instances: the triangulated category is linear over `k` and over `ℚ`, pullbacks are linear, and
  idempotents split.
-/

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf in the triangulated category of sheaves. -/
abbrev unitObject (Y : Prestack k) : StableHomotopy (isStableCategory_qcoh Y) :=
  hoObj (structureSheaf Y)

/-- Pullback in the triangulated categories of sheaves. -/
abbrev hoPull {X Y : Prestack k} (f : X ⟶ Y) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh X) :=
  StableHomotopy.map _ _ (underlyingPullback f)

instance {X Y : Prestack k} (f : X ⟶ Y) : (hoPull f).Additive := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh X) (preservesSmallColimits_underlyingPullback_field f)
  infer_instance

/-- Pullback keeps the structure sheaf. -/
theorem hoPull_obj_unitObject {X Y : Prestack k} (f : X ⟶ Y) :
    (hoPull f).obj (unitObject Y) = unitObject X :=
  congrArg hoObj (underlyingPullback_structureSheaf f)

section Colours

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  (Y : Prestack k)

/-- The comparison with the monoidal homotopy category of sheaves. -/
abbrev toColours : StableHomotopy (isStableCategory_qcoh Y) ⥤ ColoursQCoh hm Y :=
  hoToColours hm Y

instance : (toColours hm Y).IsEquivalence :=
  have := quasicategory_qcoh Y
  isEquivalence_underlyingToColours (qcohMonoidal hm Y)

instance : (toColours hm Y).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (toColours hm Y)
  Functor.additive_of_preservesBinaryBiproducts _

/-- Pullback of sheaves and of colours. -/
def toColoursPull {X Y : Prestack k} (f : X ⟶ Y) :
    hoPull f ⋙ toColours hm X ≅ toColours hm Y ⋙ pullbackColourMap hm f :=
  (underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
    (isSymMonFunctor_pullback hm f)).symm

/-- The colour of the structure sheaf is the unit. -/
theorem nonempty_toColours_unitObject_iso :
    Nonempty ((toColours hm Y).obj (unitObject Y) ≅ 𝟙_ (ColoursQCoh hm Y)) :=
  nonempty_objColour_iso_unit (C := qcohMonoidal hm Y)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y))

/-- **Scalars act on the structure sheaf of the point**, by multiplication on the values of its
pullback to the de Rham space. -/
theorem exists_scalars_point : ∃ ρ : k →+* End (𝟙_ (ColoursQCoh hm (point k))), ∀ c,
    ∃ (σ : End (unitObject (deRham (point k)))) (e : (toColours hm _).obj _ ≅ 𝟙_ _),
      (hoEvaluation k).map σ = hoScalar c _ ∧
        mapUnit (pullbackColourMap hm (toPoint (deRham (point k)))) (ρ c) =
          e.inv ≫ (toColours hm _).map σ ≫ e.hom := by
  have := isIso_proj_deRham_point k
  have := (isStableCategory_qcoh (point k)).quasicategory
  have := (isStableCategory_qcoh (deRham (point k))).quasicategory
  let q := toPoint (deRham (point k))
  have : (hoPull q).IsEquivalence := isEquivalence_hoFunctor_map
    (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  have : (toColours hm _ ⋙ pullbackColourMap hm q).IsEquivalence :=
    Functor.isEquivalence_of_iso (toColoursPull hm q)
  have := Functor.isEquivalence_of_comp_left (toColours hm _) (pullbackColourMap hm q)
  obtain ⟨σ, hσ⟩ : ∃ σ : k →+* End (unitObject (deRham (point k))), ∀ c,
      (hoEvaluation k).map (σ c) = hoScalar c _ :=
    (exists_ringEquiv_end isShiftedField_structureSheaf).elim fun σ hσ => ⟨σ.toRingHom, hσ⟩
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (deRham (point k))
  obtain ⟨τ, hτ⟩ := Tori.exists_ringHom_map (toColours hm _) e σ
  obtain ⟨ρ, hρ⟩ := Tori.exists_ringHom_preimage (pullbackColourMap hm q)
    (Functor.Monoidal.εIso _).symm τ
  exact ⟨ρ, fun c => ⟨σ c, e, hσ c, by simp [mapUnit_apply, hρ, hτ]⟩⟩

/-- Scalars act on the unit. -/
def scalars : k →+* End (𝟙_ (ColoursQCoh hm Y)) :=
  (mapUnit (pullbackColourMap hm (toPoint Y))).comp (exists_scalars_point hm).choose

/-- **Sheaves are linear** over the field. -/
@[reducible] def linearColours : Linear k (ColoursQCoh hm Y) :=
  linearOfUnit (scalars hm Y)

attribute [local instance] linearColours

/-- **Tensor products of sheaves are linear.** -/
theorem monoidalLinearColours : MonoidalLinear k (ColoursQCoh hm Y) :=
  monoidalLinear_linearOfUnit _

/-- **Pullbacks of sheaves are linear.** -/
theorem linear_pullbackColourMap {X Y : Prestack k} (f : X ⟶ Y) :
    (pullbackColourMap hm f).Linear k :=
  linear_of_mapUnit _ fun _ =>
    mapUnit_mapUnit _ (pullbackColourMapOfEq hm (comp_toPoint f)).inv _

end Colours

attribute [local instance] linearColours

/-- **Sheaves are linear** over the field. -/
instance (Y : Prestack k) : Linear k (StableHomotopy (isStableCategory_qcoh Y)) :=
  have := quasicategory_dgAlgebra k
  linearOfFaithful k (toColours (isCoCartesianFamily_moduleFamilyProj k) Y)

instance (Y : Prestack k) [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) : (toColours hm Y).Linear k :=
  linear_linearOfFaithful k _

instance {X Y : Prestack k} (f : X ⟶ Y) : (hoPull f).Linear k :=
  have := quasicategory_dgAlgebra k
  have := linear_pullbackColourMap (isCoCartesianFamily_moduleFamilyProj k) f
  linear_of_comp_iso (toColoursPull (isCoCartesianFamily_moduleFamilyProj k) f)

/-- Scalars act on the values of the structure sheaf of the point by multiplication. -/
theorem hoEvaluation_smul (c : k) :
    (hoEvaluation k).map (c • 𝟙 (unitObject (deRham (point k)))) = hoScalar c _ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨σ, e, h, h'⟩ := (exists_scalars_point hm).choose_spec c
  rw [← h]
  refine congrArg _ ((toColours hm _).map_injective ?_)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  change unitScalar (mapUnit _ _) _ ≫ 𝟙 _ = _
  rw [h', Category.comp_id, unitScalar_of_iso e]
  simp

/-- Sheaves are linear over the rational numbers. -/
instance (Y : Prestack k) : Linear ℚ (StableHomotopy (isStableCategory_qcoh Y)) :=
  Linear.ofRingMorphism ((Linear.toCatCenter k _).comp (algebraMap ℚ k))

/-- **Idempotents of sheaves split.** -/
instance (Y : Prestack k) : IsIdempotentComplete (StableHomotopy (isStableCategory_qcoh Y)) := by
  have := quasicategory_qcoh Y
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : HasCoproductsOfShape ℕ (StableHomotopy (isStableCategory_qcoh Y)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  exact Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts

end SatakeTheory.CoarseFunctor

end

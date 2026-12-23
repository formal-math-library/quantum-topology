import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafMultiples
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ImageScalars
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointClasses

/-!
# Scalars on modules and on sheaves

## Main results

* `SatakeTheory.MainEquivalence.map_algebraMap_smul`: the functor from modules to sheaves on an affine
  derived scheme is linear over the ground field.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditiveColours linearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k}
  {v : (dgPoints O : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {hR : (dgPoints.algebra O).app _ v = algebraVertex R}
  {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ColoursQCoh hm O}
  (e : toColours hm O ≅ stableValue hR ⋙ E)

include hv e in
/-- **Modules and sheaves have the same scalars.** -/
theorem map_algebraMap_smul (c : k) {X Y : StableHomotopy (isStableCategory_moduleCategory R)}
    (f : X ⟶ Y) : E.map (algebraMap k (CommDGAlgCat.zeroHomology R.1) c • f) = c • E.map f := by
  let V := stableValue hR
  have : V.IsEquivalence := StableHomotopy.isEquivalence_map (isEquivalence_pointValue hm.1 hR hv)
  let a : V.obj (V.objPreimage X) ≅ X := V.objObjPreimageIso X
  have h₁ : V.map (c • 𝟙 (V.objPreimage X)) = algebraMap k R.1.zeroHomology c • 𝟙 _ := by
    rw [← sectionScalar_eq_smul_id]
    exact map_pointValue_sectionScalar hR _ c
  have h₂ : (V ⋙ E).map (c • 𝟙 (V.objPreimage X)) = c • 𝟙 _ := by
    rw [← cancel_epi (e.hom.app _), ← e.hom.naturality, Functor.map_smul,
      CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    exact congrArg (c • ·) (Category.comp_id _).symm
  have h₃ : algebraMap k R.1.zeroHomology c • f = a.inv ≫ V.map (c • 𝟙 _) ≫ a.hom ≫ f := by
    rw [h₁]
    simp
  rw [h₃, E.map_comp, E.map_comp]
  refine (congrArg (_ ≫ · ≫ _) h₂).trans ?_
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← E.map_comp, a.inv_hom_id_assoc]

end SatakeTheory.MainEquivalence

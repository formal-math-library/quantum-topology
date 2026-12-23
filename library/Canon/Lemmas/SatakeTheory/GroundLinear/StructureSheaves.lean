import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The tuples of structure sheaves

On every prestack the tuples of copies of the structure sheaf, with the products along pointed maps,
form a functor from pointed finite sets that keeps tensor products.

## Main results

* `SatakeTheory.exists_structureSheaves`
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory

/-- **The structure sheaves form a functor from pointed finite sets** that sends every map to a
tensor product. -/
theorem exists_structureSheaves {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) :
    ∃ U : InfinityCat.NFin.{u + 1} ⟶ (QCohTensor Y : SSet.{u + 1}), U ≫ qcohProj Y = 𝟙 _ ∧
      (∀ e, IsCoCartesianEdge (qcohProj Y) (U.app _ e)) ∧
        IsUnitVertex (qcohProj Y) (U.app _ (InfinityCat.NFin.pt 1)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨U, hU, hUp⟩ := exists_hom_coCartesianFamilies (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})
    (dgPoints.algebra Y ▷ _ ≫ UnitPower.section_ k) (𝟙 _)
    (by rw [Category.assoc, UnitPower.section_comp_proj, Category.comp_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    fun _ _ => UnitPower.isCoCartesianEdge_section _
  have hc : ∀ e, IsCoCartesianEdge (qcohProj Y) (U.app _ e) := fun e => by
    refine (hq.isCoCartesianEdge_familiesProj_iff _).2 fun y => ?_
    have h := congrArg (fun f => f.app _ ((dgPoints Y : SSet).σ 0 y, e))
      ((uncurry_eq_familiesMap U).symm.trans hU)
    exact h ▸ UnitPower.isCoCartesianEdge_section _
  refine ⟨U, hUp, hc, U.app _ (InfinityCat.NFin.fold 0).edge, ?_, hc _, ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hUp _) (InfinityCat.NFin.fold 0).edge
  · exact (δ_naturality_apply U 0 _).symm.trans
      (congrArg (U.app _) (InfinityCat.NFin.fold 0).tgt_eq)

end SatakeTheory

import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.SectionMaps

/-!
# Morphisms of sheaves determined at classical points

If the sheaves on a prestack are the coCartesian sections over a family of its points, two morphisms
from a connective sheaf to one with coconnective values there are equal as soon as their values at
these points are.

## Main results

* `SatakeTheory.Tori.qcohHom_ext`: the statement.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

/-- The values at a vertex of restricted families. -/
theorem comp_lift_const_of_whiskerLeft {J L Q Q' E : SSet.{u}} {j : J ⟶ L} {ρ : Q ⟶ Q'}
    {F' : J ⊗ Q' ⟶ E} {F : L ⊗ Q ⟶ E} (h : J ◁ ρ ≫ F' = j ▷ Q ≫ F) (b : J _⦋0⦌) :
    ρ ≫ CartesianMonoidalCategory.lift (SSet.const b) (𝟙 Q') ≫ F' =
      CartesianMonoidalCategory.lift (SSet.const (j.app _ b)) (𝟙 Q) ≫ F := by
  have h' := congrArg (CartesianMonoidalCategory.lift (SSet.const b) (𝟙 Q) ≫ ·) h
  simp only [lift_whiskerLeft_assoc, lift_whiskerRight_assoc, const_comp, Category.id_comp] at h'
  rw [← h', comp_lift_assoc, comp_const, Category.comp_id]

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The module of a sheaf at a point. -/
theorem tupleOf_pointValue {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    tupleOf ((moduleCategoryIncl R).app _ ((pointValue hy).app _ M)) = valueTuple Y M y := by
  exact (tupleOf_moduleCategoryIncl R _).trans (valueTuple_eq_pointValue hy M).symm

/-- Over points whose coCartesian sections are the sheaves, the values of sheaves are those of
sections. -/
theorem exists_equivalence_sectionsAt {J : SSet.{u + 1}} (j : J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hj : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) j)) :
    ∃ ρ : (QCoh Y : SSet.{u + 1}) ⟶ (sectionsAt (moduleFamilyProj k)
        ((j ≫ dgPoints.algebra Y) ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1}),
      InfinityCat.IsEquivalence ρ ∧
        ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {b : J _⦋0⦌}
          (hb : (j ≫ dgPoints.algebra Y).app _ b = algebraVertex R)
          (hb' : (dgPoints.algebra Y).app _ (j.app _ b) = algebraVertex R),
          ρ ≫ sectionPointValue rfl hb = pointValue hb' := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.1
  let g := dgPoints.algebra Y ▷ NFin.{u + 1}
  let t : NFin.{u + 1} _⦋0⦌ := NFin.pt.{u + 1} 1
  have hΓ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g) :=
    hq.isCoCartesianFibration_familiesProj
  have hΓ' : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k)
      (j ▷ NFin.{u + 1} ≫ g)) := hq.isCoCartesianFibration_familiesProj
  have := hΓ.1
  have := hΓ'.1
  have ha := coCartesianSectionsRestrict_proj (moduleFamilyProj k) g j
  have key : ∀ g' (_ : j ▷ NFin.{u + 1} ≫ g = g') (hg' : (j ≫ dgPoints.algebra Y) ▷ NFin.{u + 1} =
      g'), ∃ ρ : (QCoh Y : SSet.{u + 1}) ⟶ (sectionsAt (moduleFamilyProj k) g' t : SSet.{u + 1}),
      InfinityCat.IsEquivalence ρ ∧
        ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {b : J _⦋0⦌}
          (hb : (j ≫ dgPoints.algebra Y).app _ b = algebraVertex R)
          (hb' : (dgPoints.algebra Y).app _ (j.app _ b) = algebraVertex R),
          ρ ≫ sectionPointValue hg' hb = pointValue hb' := by
    rintro g' rfl hg'
    let ρ : (QCoh Y : SSet.{u + 1}) ⟶ (sectionsAt (moduleFamilyProj k) (j ▷ NFin.{u + 1} ≫ g) t :
      SSet.{u + 1}) := fibreMap _ ha t
    refine ⟨ρ, (hj.isEquivalenceOver hΓ hΓ' ha).isEquivalence_fibreMap t,
      fun {R b} hb hb' => ?_⟩
    rw [← cancel_mono (moduleCategoryIncl R), Category.assoc, sectionPointValue_incl,
      pointValue_incl]
    have e := whiskerLeft_fibreMap_restrict_family (moduleFamilyProj k) g j t
    rw [← MarkedPair.sectionFamily_eq_family, ← MarkedPair.sectionFamily_eq_family] at e
    exact comp_lift_const_of_whiskerLeft e b
  exact key _ (comp_whiskerRight _ _ _).symm rfl

/-- **Morphisms of sheaves are determined at classical points** over which the sheaves are the
coCartesian sections. -/
theorem qcohHom_ext {J : SSet.{u + 1}} (j : J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hj : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) j)) {M N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ b a, ∀ n : ℤ, n < 0 →
      ((valueTuple Y M (j.app _ b)).obj a).toDGModule.HomologyVanishes n)
    (hN : ∀ b a, ∀ n : ℤ, 0 < n →
      ((valueTuple Y N (j.app _ b)).obj a).toDGModule.HomologyVanishes n)
    {f f' : (hoObj M : qcohHo.obj (op Y)) ⟶ hoObj N}
    (h : ∀ (b : J _⦋0⦌) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hb : (dgPoints.algebra Y).app _ (j.app _ b) = algebraVertex R),
        (valueFunctor hb).map f = (valueFunctor hb).map f') : f = f' := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.1
  obtain ⟨ρ, hρ, hval⟩ := exists_equivalence_sectionsAt j hj
  have := MarkedPair.quasicategory_sectionsAt (g := (j ≫ dgPoints.algebra Y) ▷ NFin.{u + 1})
    (t := NFin.pt.{u + 1} 1) hq.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
  have hv : ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {b : J _⦋0⦌}
      (hb : (j ≫ dgPoints.algebra Y).app _ b = algebraVertex R) (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      tupleOf ((moduleCategoryIncl R).app _ ((sectionPointValue rfl hb).app _ (ρ.app _ L))) =
        valueTuple Y L (j.app _ b) := fun {R b} hb L =>
    (congrArg (fun f : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R =>
      tupleOf ((moduleCategoryIncl R).app _ (f.app _ L))) (hval hb hb)).trans
        (tupleOf_pointValue hb L)
  have := isEquivalence_hoFunctor_map hρ
  refine (hoFunctor.map ρ).toFunctor.map_injective
    (sectionHom_ext rfl hq (fun R b hb n β => ?_) fun R b hb => ?_)
  · exact LanglandsTheory.exists_filler_mapSpace_of_tStructure (isTStructure_moduleCategory R)
      ((congrArg (fun T : SemifreeTuple k => ∀ a, ∀ i : ℤ, i < 0 →
        (T.obj a).toDGModule.HomologyVanishes i) (hv hb M)).mpr (hM b))
      ((congrArg (fun T : SemifreeTuple k => ∀ a, ∀ i : ℤ, 0 < i →
        (T.obj a).toDGModule.HomologyVanishes i) (hv hb N)).mpr (hN b)) n β
  · have key : ∀ V, V = valueFunctor (a := j.app _ b) hb → V.map f = V.map f' := by
      rintro _ rfl
      exact h b R hb
    exact key (hoFunctor.map ρ ≫ hoFunctor.map (sectionPointValue rfl hb)).toFunctor
      (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
        (congrArg hoFunctor.map (hval hb hb))))

end SatakeTheory.Tori

end

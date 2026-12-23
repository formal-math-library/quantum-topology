import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.StatementNotions.UnitaryModel.CanonicalPivotal
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.Unitary.Dimension
import Canon.Lemmas.TensorCat.Unitary.Presented

/-!
# A spherical unitary model that lies strictly over a category

Let `U` be a unitary modular category whose dimensions are positive and let `F : U ⥤ Q` be a
linear braided equivalence with a spherical category `Q` that carries the twist of `U` to a twist
of `Q`. The objects of `Q` with a presentation by `U` form a unitary modular category `W`. With
standard solutions of the conjugate equations as duals, its canonical spherical structure is that
of a ribbon structure which lies over the one of `Q`.

## Main results

* `StatementNotions.UnitaryModel.rightTrace_eq_ribbonTrace`: the trace of a spherical structure
  with positive dimensions is that of the ribbon structure with positive dimensions.
* `StatementNotions.UnitaryModel.exists_sphericalModel_surjective`: the model `W`.
-/

universe v v' u

namespace StatementNotions.UnitaryModel

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped ComplexOrder

/-- A faithful linear monoidal functor detects whether an endomorphism of the unit is a given
scalar. -/
theorem unit_map_eq_smul_iff {W : Type*} [Category* W] [Preadditive W] [Linear ℂ W]
    [MonoidalCategory W] {Q : Type*} [Category* Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] (G : W ⥤ Q) [G.Monoidal] [G.Faithful] [G.Additive] [G.Linear ℂ]
    (x : 𝟙_ W ⟶ 𝟙_ W) (a : ℂ) :
    Functor.LaxMonoidal.ε G ≫ G.map x ≫ Functor.OplaxMonoidal.η G = a • 𝟙 (𝟙_ Q) ↔
      x = a • 𝟙 (𝟙_ W) := by
  refine ⟨fun h => G.map_injective ?_, fun h => by simp [h, Functor.map_smul]⟩
  calc G.map x = Functor.OplaxMonoidal.η G ≫ (Functor.LaxMonoidal.ε G ≫ G.map x ≫
        Functor.OplaxMonoidal.η G) ≫ Functor.LaxMonoidal.ε G := by simp
    _ = G.map (a • 𝟙 (𝟙_ W)) := by simp [h, Functor.map_smul]

/-- In a braided spherical fusion category with positive dimensions, the trace of the spherical
structure is the trace of any ribbon structure with positive dimensions, as there is only one. -/
theorem rightTrace_eq_ribbonTrace {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q] [PivotalCategoryB Q]
    [IsSpherical Q] [IsFusion ℂ Q] {θ : 𝟭 Q ≅ 𝟭 Q}
    (hpos : IsPositiveTwist (RingHom.id ℂ) θ)
    (htr : ∀ X : Q, 𝟙 X ≠ 0 → ∃ r : ℝ, 0 < r ∧
      PivotalCategoryB.rightTrace (𝟙 X) = (r : ℂ) • 𝟙 (𝟙_ Q)) {X : Q} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = ribbonTrace θ f := by
  have h1 : IsPremodular ℂ (pivotalTwist Q pivotalIso pivotalIso_naturality) :=
    ⟨inferInstance, isRibbon_pivotalTwist_of_isTwist ℂ (isTwist_pivotalTwist Q)
      fun X _ => exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end ℂ X).2⟩
  have h2 : IsPositiveTwist (RingHom.id ℂ) (pivotalTwist Q pivotalIso pivotalIso_naturality) := by
    refine ⟨h1, fun a => ?_⟩
    obtain ⟨r, hr, e⟩ := htr a.out (id_nonzero _)
    refine ⟨r, hr, ?_⟩
    rw [RingHom.id_apply, ribbonScalarDim, ribbonDim_pivotalTwist, e]
    exact endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := ℂ) (C := Q))) _
  have h3 := IsPositiveTwist.eq_of_isPremodular h1 hpos.1 h2 hpos
  rw [← h3, ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism]
  rfl

/-- **A spherical unitary model that lies strictly over a category.** A unitary modular category
`U` with positive dimensions that is braided equivalent to a spherical category `Q` with positive
dimensions, with the twist of `Q`, can be replaced by one that is a unitary fusion category with
its canonical spherical structure and lies strictly over `Q`: its equivalence with `Q` is
surjective on objects, has identities as structure morphisms and preserves the twists and the
traces. The twist of the model is unitary, the trace of `f† ∘ f` is positive for `f ≠ 0`, and the
dimensions are those that the dagger gives. -/
theorem exists_sphericalModel_surjective {U : Type u} [Category.{v} U] [Preadditive U]
    [Linear ℂ U] [MonoidalCategory U] [BraidedCategory U] [RightRigidCategory U] [IsFusion ℂ U]
    [DaggerCategory U] [IsUnitaryModular U] {Q : Type u} [Category.{v'} Q] [Preadditive Q]
    [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q]
    [PivotalCategoryB Q] [IsSpherical Q] [IsFusion ℂ Q] (F : U ⥤ Q) [F.Braided] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] {θ' : 𝟭 U ≅ 𝟭 U} {θ : 𝟭 Q ≅ 𝟭 Q}
    (h : ∀ A, F.map (θ'.hom.app A) = θ.hom.app (F.obj A)) (hθ : IsModular ℂ θ')
    (hpos : IsPositiveTwist (RingHom.id ℂ) θ')
    (htr : ∀ X : Q, 𝟙 X ≠ 0 → ∃ r : ℝ, 0 < r ∧
      PivotalCategoryB.rightTrace (𝟙 X) = (r : ℂ) • 𝟙 (𝟙_ Q)) :
    ∃ (W : Type (max u v')) (_ : Category.{v} W) (_ : Preadditive W) (_ : Linear ℂ W)
      (_ : MonoidalCategory W) (_ : BraidedCategory W) (_ : RightRigidCategory W)
      (_ : PivotalCategoryB W) (_ : IsFusion ℂ W) (_ : DaggerCategory W) (η : 𝟭 W ≅ 𝟭 W)
      (G : W ⥤ Q) (_ : G.Braided),
      (G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧ Function.Surjective G.obj ∧
        Functor.Monoidal.IsStrict G ∧ IsRibbonFunctor G η θ ∧
        ∀ (X : W) (f : X ⟶ X) (a : ℂ), PivotalCategoryB.rightTrace f = a • 𝟙 (𝟙_ W) ↔
          PivotalCategoryB.rightTrace (G.map f) = a • 𝟙 (𝟙_ Q)) ∧
      IsUnitaryModular W ∧
      (∀ X : W, DaggerCategory.dagger (η.hom.app X) = η.inv.app X) ∧
      (∀ (X Y : W) (f : X ⟶ Y), f ≠ 0 → ∃ r : ℝ, 0 < r ∧
        PivotalCategoryB.rightTrace (f ≫ DaggerCategory.dagger f) = (r : ℂ) • 𝟙 (𝟙_ W)) ∧
      (∀ X : W, ∃ d : ℝ, (0 < d ∨ Limits.IsZero X) ∧ IsUnitaryDim X d ∧
        ribbonDim η X = (d : ℂ) • 𝟙 (𝟙_ W)) ∧
      IsUnitarySphericalFusion W ∧
      ∀ X : W, (PivotalCategoryB.pivotalIso X).hom = η.hom.app X ≫ drinfeldMorphism X := by
  have : IsCStarFusion U := FurtherNotions.isCStarFusion U
  have hM := Presented.isUnitaryModular F
  have hC : IsCStarFusion (Presented F) := FurtherNotions.isCStarFusion (Presented F)
  choose sd sp hsp using fun a : Presented F => exists_exactPairing_trace_eq_fpTrace a
  let r : RightRigidCategory (Presented F) :=
    { rightDual := fun X => { rightDual := sd X, exact := sp X } }
  choose t ht htd using Presented.exists_iso_toBase_map_eq F h hθ.dagger_twist
  let η : 𝟭 (Presented F) ≅ 𝟭 (Presented F) := NatIso.ofComponents t fun {p p'} f =>
    (Presented.toBase F).map_injective (by
      rw [Functor.map_comp, Functor.map_comp]
      exact (congrArg (_ ≫ ·) (ht p')).trans
        ((θ.hom.naturality _).trans (congrArg (· ≫ _) (ht p).symm)))
  have hη : PreservesTwist (Presented.toBase F) η θ := ht
  have hposQ : IsPositiveTwist (RingHom.id ℂ) θ := (isPositiveTwist_map_iff F h).1 hpos
  have hposW : IsPositiveTwist (RingHom.id ℂ) η :=
    (isPositiveTwist_map_iff (Presented.toBase F) hη).2 hposQ
  let P : PivotalCategoryB (Presented F) := twistPivotal η hposW.1.2.1
  refine ⟨Presented F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    r, P, inferInstance, inferInstance, η, Presented.toBase F, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance, Presented.toBase_obj_surjective F,
      ⟨Presented.exists_toBase_ε_eq F, Presented.exists_toBase_μ_eq F⟩,
      ⟨hposW.1.2, hposQ.1.2, hη⟩, fun p f a => ?_⟩, hM, htd, fun p p' f hf => ?_, fun p => ?_,
    isUnitarySphericalFusion_twistPivotal hposW fun p => (hsp p).1, fun p => rfl⟩
  · rw [rightTrace_eq_ribbonTrace hposQ htr, ribbonTrace_map (Presented.toBase F) hη]
    exact (unit_map_eq_smul_iff (Presented.toBase F) _ a).symm
  · obtain ⟨r, hr, e⟩ := RCLike.pos_iff_exists_ofReal.1 ((fpTrace_comp_dagger_nonneg f).lt_of_ne'
      fun e => hf ((fpTrace_comp_dagger_eq_zero_iff f).1 e))
    exact ⟨r, hr, (ribbonTrace_eq_fpTrace hposW _).trans (congrArg (· • 𝟙 _) e.symm)⟩
  · refine ⟨FPdim p, ?_, isUnitaryDim_iff.2 rfl, ?_⟩
    · exact or_iff_not_imp_right.2 FPdim_pos_of_not_isZero
    · rw [ribbonDim, ribbonTrace_eq_fpTrace hposW, fpTrace_id]

end StatementNotions.UnitaryModel

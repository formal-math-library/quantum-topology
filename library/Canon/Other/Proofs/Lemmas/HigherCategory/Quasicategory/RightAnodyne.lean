import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Right anodyne maps by the small object argument

The right anodyne maps are the retracts of countable composites of pushouts of coproducts of horn
inclusions of positive index. So every map factors as a right anodyne monomorphism followed by a
right fibration, and right anodyne maps stay so in a larger universe.
-/

open CategoryTheory Simplicial Limits Opposite MorphismProperty

universe u

namespace SSet

/-- The inclusions of the horns of positive index. -/
def rightHornInclusions_o : MorphismProperty SSet.{u} :=
  ⨆ n, MorphismProperty.ofHoms fun (i : {i : Fin (n + 2) // 0 < i}) ↦
    (Λ[n + 1, i.1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι

/-- The inclusion of a horn of positive index is one of the generators. -/
theorem horn_ι_mem_rightHornInclusions {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i) :
    rightHornInclusions_o.{u} Λ[n + 1, i].ι := by
  simp only [rightHornInclusions_o, iSup_iff]
  exact ⟨n, MorphismProperty.ofHoms.mk (ι := {j : Fin (n + 2) // 0 < j}) ⟨i, hi⟩⟩

/-- The right fibrations are the maps lifting against the horns of positive index. -/
theorem rightHornInclusions_rlp : rightHornInclusions_o.{u}.rlp = rightFibrations_o := by
  ext X Y q
  refine ⟨fun h n i hi ↦ h _ (horn_ι_mem_rightHornInclusions i hi), fun h A B j hj ↦ ?_⟩
  simp only [rightHornInclusions_o, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact h n i.1 i.2

/-- Horn inclusions are monomorphisms. -/
theorem rightHornInclusions_le_monomorphisms :
    rightHornInclusions_o.{u} ≤ monomorphisms SSet.{u} := by
  intro A B j hj
  simp only [rightHornInclusions_o, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact inferInstanceAs (Mono _)

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- The horns of positive index form a small class. -/
instance isSmall_rightHornInclusions : MorphismProperty.IsSmall.{u} rightHornInclusions_o.{u} := by
  have : ∀ n : ℕ, MorphismProperty.IsSmall.{u} (MorphismProperty.ofHoms
      fun (i : {i : Fin (n + 2) // 0 < i}) ↦
        (Λ[n + 1, i.1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) :=
    fun _ ↦ isSmall_ofHoms ..
  exact isSmall_iSup ..

/-- Horns are finitely presentable, so countable composites suffice. -/
instance isCardinalForSmallObjectArgument_rightHornInclusions :
    IsCardinalForSmallObjectArgument rightHornInclusions_o.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [rightHornInclusions_o, iSup_iff] at hi
      obtain ⟨n, ⟨i⟩⟩ := hi
      infer_instance
    infer_instance

/-- The small object argument applies to the horns of positive index. -/
instance hasSmallObjectArgument_rightHornInclusions :
    HasSmallObjectArgument.{u} rightHornInclusions_o.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- The right anodyne maps are the retracts of countable composites of cells on horns of positive
index. -/
theorem rightAnodyne_eq_retracts_transfiniteCompositionsOfShape :
    rightAnodyne.{u} = (transfiniteCompositionsOfShape
      (coproducts.{u} rightHornInclusions_o.{u}).pushouts ℕ).retracts := by
  rw [rightAnodyne, ← rightHornInclusions_rlp,
    SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]

/-- A right anodyne map is a monomorphism. -/
theorem rightAnodyne_le_monomorphisms : rightAnodyne.{u} ≤ monomorphisms SSet.{u} := by
  rw [rightAnodyne_eq_retracts_transfiniteCompositionsOfShape]
  refine (retracts_monotone ?_).trans (retracts_le _)
  have h : (coproducts.{u} rightHornInclusions_o.{u}).pushouts ≤ monomorphisms SSet.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
    exact rightHornInclusions_le_monomorphisms
  exact (transfiniteCompositionsOfShape_monotone ℕ h).trans
    (transfiniteCompositionsOfShape_le _ _)

/-- Every map is a right anodyne monomorphism followed by a right fibration. -/
theorem exists_rightAnodyne_comp_isRightFibration {X Y : SSet.{u}} (f : X ⟶ Y) :
    ∃ (Z : SSet.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      Mono i ∧ rightAnodyne i ∧ IsRightFibration_o p ∧ i ≫ p = f := by
  let d := factorizationData rightHornInclusions_o.{u}.rlp.llp rightHornInclusions_o.{u}.rlp f
  have hi : rightAnodyne d.i := by
    rw [rightAnodyne, ← rightHornInclusions_rlp]
    exact d.hi
  have hp : rightFibrations_o d.p := by
    rw [← rightHornInclusions_rlp]
    exact d.hp
  exact ⟨d.Z, d.i, d.p, rightAnodyne_le_monomorphisms _ hi, hi, hp, d.fac⟩

/-- A standard simplex in a larger universe. -/
def stdSimplexUliftIso (n : ℕ) :
    uliftFunctor.{u, 0}.obj (Δ[n] : SSet.{0}) ≅ (Δ[n] : SSet.{u}) :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm))

/-- A horn in a larger universe. -/
def hornUliftIso {n : ℕ} (i : Fin (n + 1)) :
    uliftFunctor.{u, 0}.obj (Λ[n, i] : SSet.{0}) ≅ (Λ[n, i] : SSet.{u}) :=
  NatIso.ofComponents fun m ↦ Equiv.toIso
    { toFun x := ⟨(stdSimplexUliftIso n).hom.app m ⟨x.down.1⟩, x.down.2⟩
      invFun x := ⟨⟨((stdSimplexUliftIso n).inv.app m x.1).down, x.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The horn inclusions of positive index are right anodyne in a larger universe. -/
theorem rightAnodyne_uliftFunctor_map_horn {A B : SSet.{0}} {i : A ⟶ B}
    (hi : rightHornInclusions_o i) : rightAnodyne.{u} (uliftFunctor.{u, 0}.map i) := by
  simp only [rightHornInclusions_o, iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  exact (rightAnodyne.arrow_mk_iso_iff
    (Arrow.isoMk (hornUliftIso i.1) (stdSimplexUliftIso (n + 1)) rfl)).2
      (rightAnodyne_horn i.2.ne')

/-- Right anodyne maps stay right anodyne in a larger universe. -/
theorem rightAnodyne_uliftFunctor_map {A B : SSet.{0}} {i : A ⟶ B} (hi : rightAnodyne i) :
    rightAnodyne.{u} (uliftFunctor.{u, 0}.map i) := by
  have : PreservesColimitsOfSize.{0, 0} uliftFunctor.{u, 0} :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, 0}))
  suffices h : (coproducts.{0} rightHornInclusions_o.{0}).pushouts ≤
      rightAnodyne.{u}.inverseImage uliftFunctor.{u, 0} by
    rw [rightAnodyne_eq_retracts_transfiniteCompositionsOfShape] at hi
    obtain ⟨A', B', g, r, hg⟩ := hi
    refine MorphismProperty.of_retract (r.map uliftFunctor.{u, 0}) ?_
    obtain ⟨hg⟩ := transfiniteCompositionsOfShape_monotone ℕ h _ hg
    have : PreservesWellOrderContinuousOfShape ℕ uliftFunctor.{u, 0} := ⟨fun _ _ ↦ inferInstance⟩
    exact transfiniteCompositionsOfShape_le _ _ _ hg.map.mem
  rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
  refine MorphismProperty.of_isPushout (P := rightAnodyne.{u}) (sq.map uliftFunctor.{u, 0}) ?_
  rw [coproducts_iff] at hg'
  obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩⟩ := hg'
  refine colimitsOfShape_le _ (colimitsOfShape.mk' (X₁ ⋙ uliftFunctor.{u, 0})
    (X₂ ⋙ uliftFunctor.{u, 0}) _ _ (isColimitOfPreserves _ h₁) (isColimitOfPreserves _ h₂)
    (Functor.whiskerRight f _) (fun j ↦ ?_) _ fun j ↦ ?_)
  · exact rightAnodyne_uliftFunctor_map_horn (hf j)
  · simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
      IsColimit.fac, NatTrans.comp_app]

end SSet

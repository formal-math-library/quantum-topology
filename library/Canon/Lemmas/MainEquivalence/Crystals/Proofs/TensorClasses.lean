import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor

/-!
# Tensor products with classes of sheaves

Tensor products with a class of sheaves are linear functors of the triangulated category of sheaves.
An arrow universal to pullback can be twisted by an invertible class.

## Main definitions and results

* `SatakeTheory.MainEquivalence.hoTensor`: tensor products with a class of sheaves.
* `SatakeTheory.MainEquivalence.exists_twistedArrow`: twisted universal arrows.
* `CategoryTheory.Functor.IsUniversalArrowTo.exists_lift`: natural arrows and equivalences.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

/-- Natural universal arrows lift along equivalences of the categories. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_lift {C D D' V V' : Type*} [Category* C]
    [Category* D] [Category* D'] [Category* V] [Category* V'] {E : D ⥤ D'} {E' : V ⥤ V'}
    [E.IsEquivalence] [E'.IsEquivalence] {T : D ⥤ V} {T' : D' ⥤ V'} (t : E ⋙ T' ≅ T ⋙ E')
    {G : C ⥤ V} {Q : C ⥤ D} {G' : C ⥤ V'} (g : G ⋙ E' ≅ G') (η : G' ⟶ Q ⋙ E ⋙ T')
    (hη : ∀ F, T'.IsUniversalArrowTo (η.app F)) :
    ∃ θ : G ⟶ Q ⋙ T, ∀ F, T.IsUniversalArrowTo (θ.app F) := by
  let θ (F : C) : G.obj F ⟶ T.obj (Q.obj F) :=
    E'.preimage (g.hom.app F ≫ η.app F ≫ t.hom.app (Q.obj F))
  refine ⟨⟨θ, fun F F' f => E'.map_injective ?_⟩, fun F =>
    (map_equivalence_iff t.symm (θ F)).1 ?_⟩
  · have h₁ := g.hom.naturality f
    have h₂ := η.naturality f
    have h₃ := t.hom.naturality (Q.map f)
    dsimp at h₁ h₂ h₃
    simp only [θ, Functor.map_comp, Functor.map_preimage, Functor.comp_map, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  · have h : E'.map (θ F) ≫ t.symm.hom.app (Q.obj F) = g.hom.app F ≫ η.app F := by simp [θ]
    exact h ▸ (precomp_iff (G := T') (N := E.obj (Q.obj F)) (g.hom.app F) (η.app F)).2 (hη F)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- Tensor products with a class of sheaves, in the triangulated category of sheaves. -/
abbrev hoTensor (c : SheafClasses Z) :
    StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Z) :=
  Tori.tensorClass c

section Linear

attribute [local instance] preadditiveColours monoidalPreadditiveColours linearColours
  monoidalLinearColours

/-- **Tensor products with a class of sheaves are linear.** -/
theorem exists_linear_hoTensor (c : SheafClasses Z) :
    ∃ _ : (hoTensor c).Additive, (hoTensor c).Linear k := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have key {R : StableHomotopy (isStableCategory_qcoh Z) ⥤
      StableHomotopy (isStableCategory_qcoh Z)} {K : ColoursQCoh hm Z}
      (j : toColours hm Z ⋙ tensorRight K ≅ R ⋙ toColours hm Z) : ∃ _ : R.Additive, R.Linear k :=
    have := Functor.additive_of_iso j
    have := Functor.additive_of_comp_faithful R (toColours hm Z)
    ⟨this, linear_of_comp_iso j.symm⟩
  obtain ⟨o, rfl⟩ := Quotient.exists_rep c
  obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso o
  exact key (R := hoTensor (toSkeleton o)) j

end Linear

instance (c : SheafClasses Z) : (hoTensor c).Additive :=
  (exists_linear_hoTensor c).choose

instance (c : SheafClasses Z) : (hoTensor c).Linear k :=
  (exists_linear_hoTensor c).choose_spec

/-- The class of a tensor product with a class of sheaves. -/
theorem sheafClass_hoTensor (c : SheafClasses Z) (M : StableHomotopy (isStableCategory_qcoh Z)) :
    sheafClass ((hoTensor c).obj M).as.as = sheafClass M.as.as * c := by
  obtain ⟨o, rfl⟩ := Quotient.exists_rep c
  obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso o
  refine Eq.trans ?_ (Skeleton.toSkeleton_tensorObj _ _)
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨j.app M⟩).symm

/-- **Twists of universal arrows** by an invertible class. -/
theorem exists_twistedArrow (p : Z ⟶ Y) (c : (SheafClasses Y)ˣ)
    {M : StableHomotopy (isStableCategory_qcoh Z)} {N : StableHomotopy (isStableCategory_qcoh Y)}
    {η : M ⟶ (hoPull p).obj N} (hη : (hoPull p).IsUniversalArrowTo η) :
    ∃ θ : (hoTensor (pullbackClass p c)).obj M ⟶ (hoPull p).obj ((hoTensor c).obj N),
      (hoPull p).IsUniversalArrowTo θ ∧
        ∀ {a : M ⟶ M} {b : N ⟶ N}, a ≫ η = η ≫ (hoPull p).map b →
          (hoTensor _).map a ≫ θ = θ ≫ (hoPull p).map ((hoTensor _).map b) := by
  obtain ⟨t⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso p (c : SheafClasses Y)
  have : (hoTensor (c : SheafClasses Y)).IsEquivalence := Tori.isEquivalence_tensorClass c
  have : (hoTensor (pullbackClass p (c : SheafClasses Y))).IsEquivalence :=
    Tori.isEquivalence_tensorClass (Units.map (pullbackClass p) c)
  let t' : hoPull p ⋙ hoTensor (pullbackClass p (c : SheafClasses Y)) ≅
    hoTensor (c : SheafClasses Y) ⋙ hoPull p := t.symm
  refine ⟨(hoTensor _).map η ≫ t'.hom.app N,
    (Functor.IsUniversalArrowTo.map_equivalence_iff t' η).2 hη, fun {a b} h => ?_⟩
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (t'.hom.naturality b)

end SatakeTheory.MainEquivalence

end

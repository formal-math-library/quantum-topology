import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SlicePush
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements

/-!
# Direct images of crystals along equivalences

A direct image along an equivalence of prestacks in groupoids followed by another map is one along
the other map.  An element of the centre of the points that does nothing on a crystal does nothing
on its pullback, and conversely for pullback along an equivalence.

## Main results

* `SatakeTheory.Transforms.IsPushed.exists_of_isPointEquivalence`
* `SatakeTheory.Transforms.hoCentre_app_pull_iff`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh sheafPullback)
open Functor.Monoidal (μIso)

/-- An element of the centre that does nothing on an object does nothing on isomorphic ones. -/
theorem CategoryTheory.CatCenter.app_eq_id_of_iso {C : Type*} [Category* C] (c : CatCenter C)
    {M N : C} (i : M ≅ N) (h : c.app M = 𝟙 M) : c.app N = 𝟙 N := by
  rw [← cancel_epi i.hom, c.naturality, h, Category.id_comp, Category.comp_id]

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k] [CharZero k] {S R Q W V : ClassicalPrestack k}

section Centre

variable {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- The pullback of a crystal, seen on homotopy categories. -/
def toStablePull (M : Crystals V) : (toStable W).obj ((pull F).obj M) ≅
    (sheafPullback (deRhamMap F)).obj ((toStable V).obj M) :=
  (toStable W).mapIso ((pull F).mapIso ((ofStable V).asEquivalence.counitIso.app M).symm ≪≫
    (pullIso F).app ((toStable V).obj M)) ≪≫ ((ofStable W).asEquivalence.unitIso.app _).symm

/-- An element of the centre of the points does nothing on the pullback of a crystal when pullback
sends the action of the element below it to the identity. -/
theorem hoCentre_app_pull_iff [Quasicategory (QCoh W.deRham : SSet.{u + 1})]
    [Quasicategory (QCoh V.deRham : SSet.{u + 1})] {β : W.baseCenter} {γ : V.baseCenter}
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P)) (M : Crystals V) :
    (W.hoCentre β).app ((toStable W).obj ((pull F).obj M)) = 𝟙 _ ↔
      (sheafPullback (deRhamMap F)).map ((V.hoCentre γ).app ((toStable V).obj M)) = 𝟙 _ :=
  have e := LanglandsTheory.sheafPullback_map_hoCentre_app F β γ h ((toStable V).obj M)
  ⟨fun h' => e.trans ((W.hoCentre β).app_eq_id_of_iso (toStablePull M) h'),
    fun h' => (W.hoCentre β).app_eq_id_of_iso (toStablePull M).symm (e.symm.trans h')⟩

end Centre

variable {q : S.toBasedCategory ⥤ᵇ R.toBasedCategory} (hq : IsPointEquivalence q)

include hq in
/-- Pullback along an equivalence is an equivalence. -/
theorem isEquivalence_pull : (pull q).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_dgAlgebra k
  have h₁ : (sheafPullback (deRhamMap q)).IsEquivalence :=
    hq.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have h₂ : (ofStable S).IsEquivalence := inferInstance
  have h₃ := @Functor.isEquivalence_trans _ _ _ _ _ _ (sheafPullback (deRhamMap q)) (ofStable S)
    h₁ h₂
  have : (ofStable R ⋙ pull q).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (pullIso q).symm h₃
  exact Functor.isEquivalence_of_comp_left (ofStable R) (pull q)

variable {A : Type u} [CommRing A] [Algebra k A]

include hq in
/-- **Direct images along equivalences.** -/
theorem IsPushed.exists_of_isPointEquivalence {M : Crystals S} {α : A →ₐ[k] End M} {N : Crystals V}
    {β : A →ₐ[k] End N} {g : R.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : IsPushed (q.comp g) α β) :
    ∃ (M₀ : Crystals R) (α₀ : A →ₐ[k] End M₀), IsPushed g α₀ β ∧
      ∃ i : (pull q).obj M₀ ≅ M, ∀ a, mapAction (pull q) α₀ a ≫ i.hom = i.hom ≫ α a := by
  have := isEquivalence_pull hq
  let i := ((pull q).objObjPreimageIso M).symm
  have hη : (pull q).IsUniversalArrowTo i.hom := fun L => (i.symm.homFromEquiv.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful (pull q)).map_bijective _ L) :)
  obtain ⟨α₀, hα⟩ := hη.exists_action α
  exact ⟨_, α₀, .of_comp ⟨i.hom, hη, hα⟩ h, i.symm, fun a => (Iso.comp_inv_eq i).2
    (((Iso.eq_inv_comp i).2 (hα a).symm).trans (Category.assoc _ _ _).symm)⟩

variable {p : R.toBasedCategory ⥤ᵇ Q.toBasedCategory} {t : S.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {r : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {P : Crystals Q} {π : A →ₐ[k] End P} {M : Crystals R}
  {μ : A →ₐ[k] End M} {K : Crystals W} {N : Crystals V} {ν : A →ₐ[k] End N}

/-- A description of the pullback of a crystal as a product gives one of the pullback of a crystal
below it. -/
theorem exists_iso_pull_comp (j : (pull p).obj P ≅ M)
    (hj : ∀ a, mapAction (pull p) π a ≫ j.hom = j.hom ≫ μ a)
    (i : (pull q).obj M ≅ (pull t).obj (K ⊗ (pull r).obj N))
    (hi : ∀ a, mapAction (pull q) μ a ≫ i.hom =
      i.hom ≫ mapAction (pull t) (tensorAction K (mapAction (pull r) ν)) a) :
    ∃ i : (pull (q.comp p)).obj P ≅ (pull t).obj K ⊗ (pull (t.comp r)).obj N,
      ∀ a, mapAction (pull (q.comp p)) π a ≫ i.hom =
        i.hom ≫ tensorAction _ (mapAction (pull (t.comp r)) ν) a := by
  change ∃ i : (pull (q.comp p)).obj P ≅ (pull t).obj K ⊗ (pull (t.comp r)).obj N,
    ∀ a, (pull (q.comp p)).map (π a) ≫ i.hom = i.hom ≫ _ ◁ (pull (t.comp r)).map (ν a)
  rw [Crystals.pull_comp, Crystals.pull_comp]
  refine ⟨(pull q).mapIso j ≪≫ i ≪≫ (μIso (pull t) _ _).symm, fun a => ?_⟩
  have hi' := hi a
  have hj' := congrArg (pull q).map (hj a)
  rw [Functor.map_comp, Functor.map_comp] at hj'
  change (pull q).map ((pull p).map (π a)) ≫ (pull q).map j.hom ≫ i.hom ≫
    Functor.OplaxMonoidal.δ _ _ _ = ((pull q).map j.hom ≫ i.hom ≫
      Functor.OplaxMonoidal.δ _ _ _) ≫ _ ◁ (pull t).map ((pull r).map (ν a))
  refine ((reassoc_of% hj') _).trans
    ((congrArg ((pull q).map j.hom ≫ ·) ((reassoc_of% hi') _)).trans ?_)
  simp only [Category.assoc, Functor.OplaxMonoidal.δ_natural_right]
  rfl

end SatakeTheory.Transforms

end

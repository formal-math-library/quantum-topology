import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedCrystals
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedExtension

/-!
# Morphisms into a part of a prestack

Let `j` be a morphism of prestacks in groupoids that is fully faithful on points over reduced
algebras.  A morphism `κ` to its source is universally left adjointable if the composite with `j` is
so.  If `j` is universally left adjointable, too, crystals on its source are seen at fields as soon
as those on its target are.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_of_comp`
* `MainEquivalence.IsSeenAtFields.of_bijective_map`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap restrictPointsι fiberProduct
  fiberProductSnd FiberProductPoint fiberInclusion_comp_eq)
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory (HoCrystals)
open SatakeTheory.OneLabel (crystalPullback homologyVanishes_crystalPullback_iff mem_zeroCrystals_iff
  zeroOver_reached)

namespace MainEquivalence

variable {k : Type u} [Field k] {E Z P : ClassicalPrestack k}
  (κ : E.toBasedCategory ⥤ᵇ Z.toBasedCategory) (j : Z.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- A point with its image and the identity of the image of the latter. -/
def graphPoints : E.toBasedCategory ⥤ᵇ
    (fiberProduct (κ.comp j) (j.comp (BasedFunctor.id _))).toBasedCategory where
  obj x :=
    { fst := x
      snd := κ.obj x
      iso := Iso.refl _
      isHomLift := IsHomLift.id ((κ.comp j).w_obj x) }
  map f := { fst := f, snd := κ.map f, w := (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id x := FiberProductPoint.Hom.ext rfl (κ.map_id x)
  map_comp f g := FiberProductPoint.Hom.ext rfl (κ.map_comp f g)
  w := rfl

variable {κ j} (hj : ∀ a b : Z.obj, IsReduced (Z.p.obj b) →
  Function.Bijective (j.map : (a ⟶ b) → (j.obj a ⟶ j.obj b)))

include hj

/-- Over reduced algebras these are all points of the fibre product. -/
theorem isEquivalence_fiber_graphPoints (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (graphPoints κ j) R)).IsEquivalence := by
  let D := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (graphPoints κ j) R)
  have hκ {x : E.obj} (hx : E.p.obj x = R) : IsReduced (Z.p.obj (κ.obj x)) :=
    ((κ.w_obj x).trans hx).symm ▸ hR
  have : D.Faithful := ⟨fun h => Subtype.ext
    (congrArg FiberProductPoint.Hom.fst (congrArg Subtype.val h) :)⟩
  have : D.Full := ⟨fun {x y} f => by
    have hf : κ.map f.1.fst = f.1.snd := (hj _ _ (hκ y.2)).1
      ((Category.comp_id _).symm.trans (f.1.w.trans (Category.id_comp _)))
    refine ⟨⟨f.1.fst, ?_⟩, Subtype.ext (FiberProductPoint.Hom.ext rfl hf)⟩
    exact IsHomLift.of_fac' E.p _ _ x.2 y.2
      (@IsHomLift.fac' _ _ _ _
        (fiberProduct (κ.comp j) (j.comp (BasedFunctor.id _))).p _ _ _ _ _ f.1 f.2)⟩
  have : D.EssSurj := ⟨fun T => by
    let Q : FiberProductPoint (κ.comp j) (j.comp (BasedFunctor.id _)) := T.1
    have hx : IsReduced (Z.p.obj (κ.obj Q.fst)) := hκ (show E.p.obj Q.fst = R from T.2)
    have hy : IsReduced (Z.p.obj Q.snd) := by
      have : IsReduced (E.p.obj Q.fst) := (show E.p.obj Q.fst = R from T.2).symm ▸ hR
      exact Q.base_eq.symm ▸ this
    obtain ⟨g, hg⟩ := (hj (κ.obj Q.fst) Q.snd hy).2 Q.iso.hom
    obtain ⟨g', hg'⟩ := (hj Q.snd (κ.obj Q.fst) hx).2 Q.iso.inv
    have h₁ : g ≫ g' = 𝟙 _ := (hj _ _ hx).1 (by
      rw [j.map_comp, hg, hg', j.map_id]
      exact Q.iso.hom_inv_id)
    have h₂ : g' ≫ g = 𝟙 _ := (hj _ _ hy).1 (by
      rw [j.map_comp, hg, hg', j.map_id]
      exact Q.iso.inv_hom_id)
    let e : (graphPoints κ j).obj Q.fst ≅ Q :=
      { hom := ⟨𝟙 _, g, (congrArg (· ≫ Q.iso.hom) ((κ.comp j).map_id _)).trans
          ((Category.id_comp _).trans (hg.symm.trans (Category.id_comp _).symm))⟩
        inv := ⟨𝟙 _, g', (Category.comp_id _).trans (((κ.comp j).map_id _).trans
          (Q.iso.hom_inv_id.symm.trans (congrArg (Q.iso.hom ≫ ·) hg'.symm)))⟩
        hom_inv_id := FiberProductPoint.Hom.ext (Category.id_comp _) h₁
        inv_hom_id := FiberProductPoint.Hom.ext (Category.id_comp _) h₂ }
    refine ⟨⟨Q.fst, T.2⟩, ⟨⟨⟨e.hom, IsHomLift.of_fac' (fiberProduct (κ.comp j)
        (j.comp (BasedFunctor.id _))).p _ _ T.2 T.2 (eq_eqToHom_conj_id T.2 (E.p.map_id _))⟩,
      ⟨e.inv, IsHomLift.of_fac' (fiberProduct (κ.comp j) (j.comp (BasedFunctor.id _))).p _ _ T.2
        T.2 (eq_eqToHom_conj_id T.2 (E.p.map_id _))⟩,
      Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩⟩⟩⟩
  exact { }

variable [CharZero k]

/-- **A morphism to a part is universally left adjointable** if the composite with the inclusion
is so. -/
theorem isUniversallyLeftAdjointable_of_comp
    (h : IsUniversallyLeftAdjointable (deRhamMap (κ.comp j))) :
    IsUniversallyLeftAdjointable (deRhamMap κ) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have e := deRhamMap_comp' (graphPoints κ j)
    (fiberProductSnd (κ.comp j) (j.comp (BasedFunctor.id P.toBasedCategory)))
  refine isUniversallyLeftAdjointable_iff_forall.2 fun A t => ?_
  have h' := (hasKeptUniversalArrows_comp_iff (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap
    (graphPoints κ j) (isEquivalence_fiber_graphPoints hj)) _ t).2
      (isUniversallyLeftAdjointable_iff_forall.1
        (Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd h j) A t)
  rw [← e] at h'
  exact h'

/-- **A part of a prestack is seen at fields** if the prestack is. -/
theorem IsSeenAtFields.of_bijective_map (hP : IsSeenAtFields P)
    (h : IsUniversallyLeftAdjointable (deRhamMap j)) : IsSeenAtFields Z := by
  intro C hC
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_hoPullback_iso_of_pointsOff hj h C
  suffices hM' : IsZero M from (SatakeTheory.Tori.isZero_obj_sheafPullback _ hM').of_iso e.symm
  refine hP M fun a ha => ?_
  by_cases haj : a ∈ pointsOff j
  · exact ⟨a, ha, ⟨𝟙 a⟩, mem_zeroCrystals_iff.2 fun y ⟨f⟩ =>
      mem_zeroCrystals_iff.1 hM y (mem_pointsOff_of_hom f haj)⟩
  simp only [pointsOff, Set.mem_ofPred_eq, not_forall, not_isEmpty_iff] at haj
  obtain ⟨b, hb, ⟨f⟩⟩ := haj
  obtain ⟨b', hb', ⟨g⟩, hCb⟩ := hC b hb
  refine ⟨j.obj b', (j.w_obj b').symm ▸ hb', ⟨f ≫ j.map g⟩, mem_zeroCrystals_iff.2 fun y hy => ?_⟩
  let ι := restrictPointsι Z (fun a => Nonempty (b' ⟶ a)) fun f ⟨g⟩ => ⟨g ≫ f⟩
  have hι : IsZero ((crystalPullback ι).obj C) :=
    (isZero_iff_forall_homologyVanishes _).2 fun y n =>
      (homologyVanishes_crystalPullback_iff ι C y n).2 (mem_zeroCrystals_iff.1 hCb _ (by
        rw [classicalPointAt_dgPointsMap]
        exact (classicalPointAt y).2) n)
  have hι' : IsZero ((crystalPullback (ι.comp j)).obj M) := by
    have e' : crystalPullback (ι.comp j) = crystalPullback j ⋙ crystalPullback ι :=
      (congrArg sheafPullback (deRhamMap_comp' ι j)).trans (sheafPullback_comp _ _)
    have h' : IsZero ((crystalPullback ι).obj ((crystalPullback j).obj M)) :=
      hι.of_iso ((crystalPullback ι).mapIso e)
    exact (Functor.congr_obj e' M).symm ▸ h'
  exact zeroOver_reached hι' y ⟨⟨b', ⟨𝟙 b'⟩⟩, hy⟩

end MainEquivalence

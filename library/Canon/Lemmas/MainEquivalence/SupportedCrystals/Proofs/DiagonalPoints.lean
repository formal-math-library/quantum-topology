import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube

/-!
# The diagonal of a morphism that is fully faithful over reduced algebras

The de Rham prestack of a 2-fibre product of prestacks in groupoids is the fibre product by paths of
the de Rham prestacks.  So a morphism that is fully faithful over reduced algebras has a de Rham map
whose diagonal is a pointwise equivalence.

## Main results

* `MainEquivalence.isPointwiseEquivalence_lift_deRhamMap`: 2-fibre products.
* `MainEquivalence.isPointwiseEquivalence_diagonal`: the diagonal.
-/

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  fiberProductMap fiberInclusion_comp_eq FiberProductPoint)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- The de Rham prestack of a 2-fibre product, taken over reduced algebras, is the fibre product by
paths of the de Rham prestacks. -/
theorem isPointwiseEquivalence_lift_deRhamMap {X U V T : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ V.toBasedCategory} {G : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {a : T.toBasedCategory ⥤ᵇ X.toBasedCategory} {b : T.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (i : T.toBasedCategory ⥤ᵇ (fiberProduct F (G.comp (BasedFunctor.id _))).toBasedCategory)
    (hi₁ : i.comp (fiberProductMap F (BasedFunctor.id _) G) = a.comp (toImagePoints F))
    (hi₂ : i.comp (fiberProductSnd F (G.comp (BasedFunctor.id _))) = b)
    (hi : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq i R)).IsEquivalence)
    (w : ClassicalPrestack.deRhamMap a ≫ ClassicalPrestack.deRhamMap F =
      ClassicalPrestack.deRhamMap b ≫ ClassicalPrestack.deRhamMap G) :
    IsPointwiseEquivalence
      (fibreProduct.lift (ClassicalPrestack.deRhamMap a) (ClassicalPrestack.deRhamMap b) w) := by
  let e := ClassicalPrestack.deRhamMap (toImagePoints F)
  let F₁ := ClassicalPrestack.deRhamMap (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))
  let t₁ := ClassicalPrestack.deRhamMap (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G)
  let b₁ := ClassicalPrestack.deRhamMap (fiberProductSnd F (G.comp (BasedFunctor.id _)))
  have he : e ≫ F₁ = ClassicalPrestack.deRhamMap F :=
    (deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap (toImagePoints_snd F))
  have hw₁ : t₁ ≫ F₁ = b₁ ≫ ClassicalPrestack.deRhamMap G :=
    (deRhamMap_comp' _ _).symm.trans
      ((congrArg ClassicalPrestack.deRhamMap (fiberProductMap_snd F G)).trans (deRhamMap_comp' _ _))
  have hsq := isPointwiseEquivalence_lift_left
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints F))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_fiberProduct F G) hw₁)
    hw₁
  have hdi : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap i) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap i hi
  have hde : IsPointwiseEquivalence e :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap (toImagePoints F)
      fun R _ => isEquivalence_fiber_toImagePoints F R
  let m := fibreProduct.mapLeft (g := ClassicalPrestack.deRhamMap G)
    (f := ClassicalPrestack.deRhamMap F) e he
  have hm : IsPointwiseEquivalence m := by
    have key : ∀ {f : ClassicalPrestack.deRham X ⟶ ClassicalPrestack.deRham V} (h : e ≫ F₁ = f),
        IsPointwiseEquivalence
          (fibreProduct.mapLeft (g := ClassicalPrestack.deRhamMap G) (f := f) e h) := by
      rintro _ rfl
      exact SatakeTheory.isPointwiseEquivalence_baseChange hde
        (fibreProduct.leftFibrations_fst F₁ (ClassicalPrestack.deRhamMap G))
        (fibreProduct.isPullback_fst_mapLeft e F₁ (ClassicalPrestack.deRhamMap G))
    exact key he
  have h₁ : ClassicalPrestack.deRhamMap i ≫ t₁ = ClassicalPrestack.deRhamMap a ≫ e :=
    ((deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap hi₁)).trans
      (deRhamMap_comp' _ _)
  have h₂ : ClassicalPrestack.deRhamMap i ≫ b₁ = ClassicalPrestack.deRhamMap b :=
    (deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap hi₂)
  refine hm.of_comp_right ?_
  have hc : fibreProduct.lift (ClassicalPrestack.deRhamMap a) (ClassicalPrestack.deRhamMap b) w ≫
      m = ClassicalPrestack.deRhamMap i ≫ fibreProduct.lift t₁ b₁ hw₁ := by
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp only [m, Category.assoc, fibreProduct.mapLeft_fst, fibreProduct.lift_fst_assoc]
      exact h₁.symm.trans (congrArg (ClassicalPrestack.deRhamMap i ≫ ·)
        (fibreProduct.lift_fst t₁ b₁ hw₁)).symm
    · simp only [m, Category.assoc, fibreProduct.mapLeft_snd, fibreProduct.lift_snd]
      exact h₂.symm
    · have h : ClassicalPrestack.deRhamMap a ≫ ClassicalPrestack.deRhamMap F =
          ClassicalPrestack.deRhamMap i ≫ t₁ ≫ F₁ := by
        rw [reassoc_of% h₁, he]
      simp [m, fibreProduct.mapLeft_path, fibreProduct.lift_path, h]
      exact congrArg (_ ≫ ·) (fibreProduct.lift_path t₁ b₁ hw₁).symm
  rw [hc]
  exact hdi.comp hsq

variable {E P : ClassicalPrestack k} (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- A point with the identity between its two images. -/
def diagonalPoints : E.toBasedCategory ⥤ᵇ
    (fiberProduct Φ (Φ.comp (BasedFunctor.id _))).toBasedCategory where
  obj x :=
    { fst := x
      snd := x
      iso := Iso.refl _
      isHomLift := IsHomLift.id (Φ.w_obj x) }
  map f := { fst := f, snd := f, w := (Category.comp_id _).trans (Category.id_comp _).symm }
  w := rfl

variable {Φ}
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))

include hff

/-- A morphism that is fully faithful over reduced algebras has a diagonal that is an equivalence
over them. -/
theorem isEquivalence_fiber_diagonalPoints (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (diagonalPoints Φ) R)).IsEquivalence := by
  let D := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (diagonalPoints Φ) R)
  have : D.Faithful := ⟨fun h => Subtype.ext
    (congrArg FiberProductPoint.Hom.fst (congrArg Subtype.val h) :)⟩
  have : D.Full := ⟨fun {x y} f => by
    have hy : IsReduced (E.p.obj y.1) := y.2.symm ▸ hR
    have hf : f.1.fst = f.1.snd := (hff x.1 y.1 hy).1
      ((Category.comp_id _).symm.trans (f.1.w.trans (Category.id_comp _)))
    refine ⟨⟨f.1.fst, ?_⟩, Subtype.ext (FiberProductPoint.Hom.ext rfl hf)⟩
    exact IsHomLift.of_fac' E.p _ _ x.2 y.2
      (@IsHomLift.fac' _ _ _ _
        (fiberProduct Φ (Φ.comp (BasedFunctor.id _))).p _ _ _ _ _ f.1 f.2)⟩
  have : D.EssSurj := ⟨fun T => by
    let Q : FiberProductPoint Φ (Φ.comp (BasedFunctor.id _)) := T.1
    have hx : IsReduced (E.p.obj Q.fst) := (show E.p.obj Q.fst = R from T.2).symm ▸ hR
    have hy : IsReduced (E.p.obj Q.snd) := Q.base_eq.symm ▸ hx
    obtain ⟨g, hg⟩ := (hff Q.fst Q.snd hy).2 Q.iso.hom
    obtain ⟨g', hg'⟩ := (hff Q.snd Q.fst hx).2 Q.iso.inv
    have h₁ : g ≫ g' = 𝟙 _ := (hff _ _ hx).1 (by
      rw [Φ.map_comp, hg, hg', Φ.map_id]
      exact Q.iso.hom_inv_id)
    have h₂ : g' ≫ g = 𝟙 _ := (hff _ _ hy).1 (by
      rw [Φ.map_comp, hg, hg', Φ.map_id]
      exact Q.iso.inv_hom_id)
    let e : (diagonalPoints Φ).obj Q.fst ≅ Q :=
      { hom := ⟨𝟙 _, g, (congrArg (· ≫ Q.iso.hom) (Φ.map_id _)).trans
          ((Category.id_comp _).trans (hg.symm.trans (Category.id_comp _).symm))⟩
        inv := ⟨𝟙 _, g', (Category.comp_id _).trans ((Φ.map_id _).trans
          (Q.iso.hom_inv_id.symm.trans (congrArg (Q.iso.hom ≫ ·) hg'.symm)))⟩
        hom_inv_id := FiberProductPoint.Hom.ext (Category.id_comp _) h₁
        inv_hom_id := FiberProductPoint.Hom.ext (Category.id_comp _) h₂ }
    refine ⟨⟨Q.fst, T.2⟩, ⟨⟨⟨e.hom, IsHomLift.of_fac' (fiberProduct Φ
        (Φ.comp (BasedFunctor.id _))).p _ _ T.2 T.2 (eq_eqToHom_conj_id T.2 (E.p.map_id _))⟩,
      ⟨e.inv, IsHomLift.of_fac' (fiberProduct Φ (Φ.comp (BasedFunctor.id _))).p _ _ T.2 T.2
        (eq_eqToHom_conj_id T.2 (E.p.map_id _))⟩,
      Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩⟩⟩⟩
  exact { }

/-- **The diagonal** of the de Rham map is a pointwise equivalence. -/
theorem isPointwiseEquivalence_diagonal :
    IsPointwiseEquivalence (fibreProduct.lift (f := ClassicalPrestack.deRhamMap Φ)
      (g := ClassicalPrestack.deRhamMap Φ) (𝟙 _) (𝟙 _) rfl) :=
  isPointwiseEquivalence_lift_deRhamMap (F := Φ) (G := Φ) (a := BasedFunctor.id _)
    (b := BasedFunctor.id _) (diagonalPoints Φ) rfl rfl
    (isEquivalence_fiber_diagonalPoints hff) rfl

end MainEquivalence

end

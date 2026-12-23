import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreConvolution
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreProductArrows
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ContractionFunctor
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.BaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Pullbacks of sheaves along isomorphic maps of prestacks

Isomorphic maps of prestacks in groupoids have isomorphic pullbacks of sheaves on the de Rham
prestacks.  On sheaves that come from a prestack over which the isomorphism is trivial, the
isomorphism of the pullbacks is an equality.  Both are read on the pairs of isomorphic points, which
have the sheaves of the prestack itself.

## Main definitions

* `SatakeTheory.MainEquivalence.isoPoints`: pairs of isomorphic points.
* `SatakeTheory.MainEquivalence.isoPointsMap`: maps of such pairs.

## Main results

* `SatakeTheory.MainEquivalence.exists_colourPullback_iso`: isomorphic maps have isomorphic pullbacks.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral SatakeTheory.HeckeKernel
open LanglandsTheory.Hecke (pairTransformation)
open DerivedGeometry.ClassicalPrestack (deRhamMap FiberProductPoint
  isWeakEquivalence_fibre_deRhamMap)

namespace CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Functors that agree after a fully faithful functor are isomorphic. -/
theorem Functor.exists_iso_of_comp_eq {G G' : D ⥤ C} (K : C ⥤ E) [K.Full] [K.Faithful]
    (e : G ⋙ K = G' ⋙ K) : ∃ j : G ≅ G', ∀ F, ∃ e, K.map (j.hom.app F) = eqToHom e :=
  ⟨((FullyFaithful.ofFullyFaithful K).whiskeringRight D).preimageIso (eqToIso e), fun F =>
    ⟨Functor.congr_obj e F, (NatTrans.congr_app (((FullyFaithful.ofFullyFaithful
      K).whiskeringRight D).map_preimage _) F).trans (eqToHom_app e F)⟩⟩

/-- An isomorphism of functors, followed by a functor. -/
theorem Functor.exists_iso_map_heq {G G' : D ⥤ C} (j : G ≅ G') (K : C ⥤ E) {P P' : D ⥤ E}
    (e : P = G ⋙ K) (e' : P' = G' ⋙ K) :
    ∃ i : P ≅ P', ∀ F, HEq (i.hom.app F) (K.map (j.hom.app F)) := by
  subst e e'
  exact ⟨Functor.isoWhiskerRight j K, fun _ => HEq.rfl⟩

variable {A B A' B' : C} {m : A ⟶ B} {m' : A' ⟶ B'}

/-- Arrows that a faithful functor carries to equalities agree. -/
theorem Functor.heq_of_map_eq_eqToHom (K : C ⥤ D) [K.Faithful] (hA : A = A') (hB : B = B')
    (h : ∃ e, K.map m = eqToHom e) (h' : ∃ e, K.map m' = eqToHom e) : HEq m m' := by
  subst hA hB
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact heq_of_eq (K.map_injective (h.trans h'.symm))

/-- An arrow is an equality if it agrees with one. -/
theorem exists_eq_eqToHom (hA : A = A') (hB : B = B') (h : HEq m m') (h' : ∃ e, m' = eqToHom e) :
    ∃ e, m = eqToHom e := by
  subst hA hB
  exact eq_of_heq h ▸ h'

/-- Arrows agree if they commute with equalities of their ends. -/
theorem heq_of_comp_eqToHom (e : A = A') (e' : B = B') (h : m ≫ eqToHom e' = eqToHom e ≫ m') :
    HEq m' m := by
  subst e e'
  simpa using h.symm

end CategoryTheory

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [CommRing k] {U V S T : ClassicalPrestack k}

variable (V) in
/-- The pairs of isomorphic points of a prestack. -/
abbrev isoPoints : ClassicalPrestack k :=
  imagePoints (BasedFunctor.id V.toBasedCategory)

variable (V) in
/-- A point with its identity. -/
abbrev toIsoPoints : V.toBasedCategory ⥤ᵇ (isoPoints V).toBasedCategory :=
  toImagePoints (BasedFunctor.id V.toBasedCategory)

/-- Isomorphic maps, as a map to the pairs of isomorphic points. -/
abbrev isoLift {f f' : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : f ⟶ f') :
    U.toBasedCategory ⥤ᵇ (isoPoints V).toBasedCategory :=
  pairLift (p := BasedFunctor.id V.toBasedCategory) (q := BasedFunctor.id V.toBasedCategory) f f' α

/-- The image of a pair of isomorphic points. -/
def isoPointsMap (h : V.toBasedCategory ⥤ᵇ S.toBasedCategory) :
    (isoPoints V).toBasedCategory ⥤ᵇ (isoPoints S).toBasedCategory :=
  isoLift (BasedCategory.whiskerRight (pairTransformation (BasedFunctor.id V.toBasedCategory)
    (BasedFunctor.id V.toBasedCategory)) h)

/-- Morphisms of pairs of points agree when their components do. -/
theorem fiberProductHom_heq {F : U.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {G : V.toBasedCategory ⥤ᵇ S.toBasedCategory} {P Q P' Q' : FiberProductPoint F G} (hP : P = P')
    (hQ : Q = Q') {m : P ⟶ Q} {m' : P' ⟶ Q'} (h : HEq m.fst m'.fst) (h' : HEq m.snd m'.snd) :
    HEq m m' := by
  subst hP hQ
  exact heq_of_eq (FiberProductPoint.Hom.ext (eq_of_heq h) (eq_of_heq h'))

/-- The image of a point with its identity. -/
theorem toIsoPoints_comp (h : V.toBasedCategory ⥤ᵇ S.toBasedCategory) :
    (toIsoPoints V).comp (isoPointsMap h) = h.comp (toIsoPoints S) := by
  have hx (x : V.obj) :
      ((toIsoPoints V).comp (isoPointsMap h)).obj x = (h.comp (toIsoPoints S)).obj x :=
    fiberProductPoint_ext rfl rfl
      ((Category.comp_id _).trans ((h.map_id x).trans (Category.comp_id _).symm))
  exact basedFunctor_ext (CategoryTheory.Functor.hext hx fun x y m =>
    fiberProductHom_heq (hx x) (hx y) HEq.rfl HEq.rfl)

/-- If an isomorphism of maps becomes trivial, its pairs become pairs of equal points. -/
theorem isoLift_comp {f f' : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : f ⟶ f')
    {h : V.toBasedCategory ⥤ᵇ S.toBasedCategory} (hα : ∀ x, ∃ e, h.map (α.app x) = eqToHom e) :
    (isoLift α).comp (isoPointsMap h) = (f.comp h).comp (toIsoPoints S) := by
  have hx (x : U.obj) : ((isoLift α).comp (isoPointsMap h)).obj x =
      ((f.comp h).comp (toIsoPoints S)).obj x := by
    obtain ⟨e, he⟩ := hα x
    refine fiberProductPoint_ext rfl e.symm ?_
    change h.map (α.app x) ≫ _ = _
    rw [he]
    exact (eqToHom_trans _ _).trans (Category.comp_id _).symm
  refine basedFunctor_ext (CategoryTheory.Functor.hext hx fun x y m =>
    fiberProductHom_heq (hx x) (hx y) HEq.rfl ?_)
  obtain ⟨e, he⟩ := hα x
  obtain ⟨e', he'⟩ := hα y
  refine heq_of_comp_eqToHom e e' (show h.map (f.map m) ≫ eqToHom e' =
    eqToHom e ≫ h.map (f'.map m) from ?_)
  rw [← he, ← he']
  exact (h.map_comp _ _).symm.trans ((congrArg h.map (α.naturality m)).trans (h.map_comp _ _))

/-- Maps of de Rham prestacks for equal composites. -/
theorem deRhamMap_comp_of_eq {a : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {b : V.toBasedCategory ⥤ᵇ T.toBasedCategory} {c : U.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (e : a.comp b = c) : deRhamMap a ≫ deRhamMap b = deRhamMap c :=
  (deRhamMap_comp' a b).symm.trans (congrArg deRhamMap e)

end Points

variable {k : Type u} [Field k] [CharZero k] {U V S T : ClassicalPrestack k}

/-- Pullbacks along equal composites keep equalities. -/
theorem exists_map_eq_eqToHom {a : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {b : V.toBasedCategory ⥤ᵇ T.toBasedCategory} {c : U.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {d : S.toBasedCategory ⥤ᵇ T.toBasedCategory} (e : a.comp b = c.comp d)
    {A B : sheafColours T.deRham} {m : A ⟶ B}
    (h : ∃ e, (colourPullback (deRhamMap d)).map m = eqToHom e) :
    ∃ e, (colourPullback (deRhamMap a)).map ((colourPullback (deRhamMap b)).map m) = eqToHom e := by
  have w : deRhamMap a ≫ deRhamMap b = deRhamMap c ≫ deRhamMap d :=
    (deRhamMap_comp_of_eq e).trans (deRhamMap_comp' _ _)
  obtain ⟨e', h⟩ := h
  exact exists_eq_eqToHom (colourPullback_obj_eq w A) (colourPullback_obj_eq w B)
    ((colourPullback_map_heq w m).trans (colourPullback_map_heq rfl m).symm)
    ⟨congrArg (colourPullback (deRhamMap c)).obj e', (congrArg _ h).trans (eqToHom_map _ _)⟩

variable (V) in
/-- A prestack and its pairs of isomorphic points have the same sheaves. -/
theorem isEquivalence_toIsoPoints : (colourPullback (deRhamMap (toIsoPoints V))).IsEquivalence :=
  Tori.isEquivalence_colourPullback
    (isWeakEquivalence_fibre_deRhamMap _ fun R _ => isEquivalence_fiber_toImagePoints _ R)

variable (V) in
/-- The two pullbacks to the pairs of isomorphic points are isomorphic. -/
theorem exists_isoPoints_iso :
    ∃ j : colourPullback (deRhamMap (imageFst (BasedFunctor.id V.toBasedCategory))) ≅
        colourPullback (deRhamMap (imageSnd (BasedFunctor.id V.toBasedCategory))),
      ∀ F, ∃ e, (colourPullback (deRhamMap (toIsoPoints V))).map (j.hom.app F) = eqToHom e := by
  have := isEquivalence_toIsoPoints V
  refine Functor.exists_iso_of_comp_eq _ ?_
  rw [← colourPullback_comp rfl, ← colourPullback_comp rfl]
  rfl

/-- **Isomorphic maps of prestacks have isomorphic pullbacks**, and for sheaves from a prestack over
which the isomorphism is trivial this is the equality. -/
theorem exists_colourPullback_iso {f f' : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : f ⟶ f') :
    ∃ i : colourPullback (deRhamMap f) ≅ colourPullback (deRhamMap f'),
      ∀ {S : ClassicalPrestack k} {h : V.toBasedCategory ⥤ᵇ S.toBasedCategory},
        (∀ x, ∃ e, h.map (α.app x) = eqToHom e) → ∀ F, ∃ e,
          i.hom.app ((colourPullback (deRhamMap h)).obj F) = eqToHom e := by
  obtain ⟨j, hj⟩ := exists_isoPoints_iso V
  have e₁ : colourPullback (deRhamMap f) = _ :=
    colourPullback_deRhamMap_comp (isoLift α) (imageFst (BasedFunctor.id V.toBasedCategory))
  have e₂ : colourPullback (deRhamMap f') = _ :=
    colourPullback_deRhamMap_comp (isoLift α) (imageSnd (BasedFunctor.id V.toBasedCategory))
  obtain ⟨i, hi⟩ := Functor.exists_iso_map_heq j _ e₁ e₂
  refine ⟨i, fun {S h} hα F => ?_⟩
  obtain ⟨j', hj'⟩ := exists_isoPoints_iso S
  have := isEquivalence_toIsoPoints V
  have w₁ := colourPullback_obj_eq (φ := deRhamMap (imageFst (BasedFunctor.id V.toBasedCategory)))
    (ψ := deRhamMap h) (φ' := deRhamMap (isoPointsMap h)) (ψ' := deRhamMap (imageFst _))
    ((deRhamMap_comp_of_eq rfl).trans (deRhamMap_comp' _ _)) F
  have w₂ := colourPullback_obj_eq (φ := deRhamMap (imageSnd (BasedFunctor.id V.toBasedCategory)))
    (ψ := deRhamMap h) (φ' := deRhamMap (isoPointsMap h)) (ψ' := deRhamMap (imageSnd _))
    ((deRhamMap_comp_of_eq rfl).trans (deRhamMap_comp' _ _)) F
  have key := Functor.heq_of_map_eq_eqToHom (colourPullback (deRhamMap (toIsoPoints V))) w₁ w₂
    (m := j.hom.app _) (m' := (colourPullback (deRhamMap (isoPointsMap h))).map (j'.hom.app F))
    (hj _) (exists_map_eq_eqToHom (toIsoPoints_comp h) (hj' F))
  exact exists_eq_eqToHom
    ((Functor.congr_obj e₁ _).trans (congrArg (colourPullback (deRhamMap (isoLift α))).obj w₁))
    ((Functor.congr_obj e₂ _).trans (congrArg (colourPullback (deRhamMap (isoLift α))).obj w₂))
    ((hi _).trans (map_heq _ w₁ w₂ key))
    (exists_map_eq_eqToHom (isoLift_comp α hα) (hj' F))

end SatakeTheory.MainEquivalence

end

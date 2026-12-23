import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.RestrictedArrows

/-!
# Universal arrows over strict squares

A square of functors of prestacks may commute on the nose, while it is only an equivalence, or an
embedded part, of the 2-fibre product. A universal arrow out of a crystal restricts along such a
square as it stands: no isomorphism has to be chosen.

## Main results

* `MainEquivalence.isUniversalArrowTo_of_strictEquivalence`: the restricted arrow is universal when
  the square is equivalent to the 2-fibre product over the reduced algebras.
* `MainEquivalence.isUniversalArrowTo_of_strictSquare`: the same for an embedded part of the
  2-fibre product off which the crystal vanishes.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsStatement SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq fiberProduct
  fiberProductFst fiberProductMap fiberProductSnd isPullback_points_deRhamMap
  isWeakEquivalence_fibre_deRhamMap leftFibrations_points_deRhamMap pointsMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.Tori (toSkeleton_colourPullback)

/-- Arrows equal to a universal arrow are universal, also when their ends are only equal. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.of_heq {C D : Type*} [Category* C] [Category* D]
    {G G' : D ⥤ C} (e : G = G') {M M' : C} (hM : M = M') {N N' : D} (hN : N = N')
    {u : M ⟶ G.obj N} {u' : M' ⟶ G'.obj N'} (h : HEq u' u) (hu : G.IsUniversalArrowTo u) :
    G'.IsUniversalArrowTo u' := by
  subst e hM hN
  exact eq_of_heq h ▸ hu

namespace MainEquivalence

section Points

variable {k : Type u} [CommRing k] {W V Q Z : ClassicalPrestack k}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- Pairs of points with equal images are points with the identity of their image. -/
theorem pairLift_comp_fiberProductMap (w : a.comp b = q.comp h) :
    (pairLift (p := b) (q := h.comp (BasedFunctor.id _)) a q (eqToHom w)).comp
      (fiberProductMap b (BasedFunctor.id _) h) = a.comp (toImagePoints b) := by
  have hw (x : Z.obj) : ∃ e, (eqToHom w : a.comp b ⟶ q.comp h).app x = eqToHom e := by
    have key : ∀ {F G : Z.toBasedCategory ⥤ᵇ V.toBasedCategory} (w : F = G),
        ∃ e, (eqToHom w).app x = eqToHom e := by
      rintro F _ rfl
      exact ⟨rfl, rfl⟩
    exact key w
  have hx (x : Z.obj) : ((pairLift (p := b) (q := h.comp (BasedFunctor.id _)) a q
      (eqToHom w)).comp (fiberProductMap b (BasedFunctor.id _) h)).obj x =
        (a.comp (toImagePoints b)).obj x := by
    obtain ⟨e, he⟩ := hw x
    refine fiberProductPoint_ext rfl e.symm ?_
    change (eqToHom w : a.comp b ⟶ q.comp h).app x ≫ _ = _
    rw [he]
    exact (eqToHom_trans _ _).trans (Category.comp_id _).symm
  refine basedFunctor_ext (CategoryTheory.Functor.hext hx fun x y m =>
    fiberProductHom_heq (hx x) (hx y) HEq.rfl ?_)
  obtain ⟨e, he⟩ := hw x
  obtain ⟨e', he'⟩ := hw y
  refine heq_of_comp_eqToHom e e' (show b.map (a.map m) ≫ eqToHom e' =
    eqToHom e ≫ h.map (q.map m) from ?_)
  exact (congrArg (b.map (a.map m) ≫ ·) he'.symm).trans
    (((eqToHom w : a.comp b ⟶ q.comp h).naturality m).trans (congrArg (· ≫ h.map (q.map m)) he))

end Points

variable {k : Type u} [Field k] [CharZero k] {W V Q Z : ClassicalPrestack k}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}

variable (b) in
/-- Crystals on the points come back from the points with an isomorphism from their image. -/
theorem toImagePoints_imageFst_obj (M : sheafColours W.deRham) :
    (colourPullback (deRhamMap (toImagePoints b))).obj
      ((colourPullback (deRhamMap (imageFst b))).obj M) = M :=
  colourPullback_obj_eq_self ((deRhamMap_comp' (toImagePoints b)
    (imageFst b)).symm.trans (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))) M

/-- Universal arrows come from the points with an isomorphism from their image. -/
theorem exists_imageArrow_heq {M : sheafColours W.deRham} {N : sheafColours V.deRham}
    {u : M ⟶ (colourPullback (deRhamMap b)).obj N}
    (hu : (colourPullback (deRhamMap b)).IsUniversalArrowTo u) :
    ∃ v : (colourPullback (deRhamMap (imageFst b))).obj M ⟶
        (colourPullback (deRhamMap (imageSnd b))).obj N,
      (colourPullback (deRhamMap (imageSnd b))).IsUniversalArrowTo v ∧
        HEq ((colourPullback (deRhamMap (toImagePoints b))).map v) u := by
  let T := colourPullback (deRhamMap (toImagePoints b))
  have : T.IsEquivalence := Tori.isEquivalence_colourPullback
    (isWeakEquivalence_fibre_deRhamMap _ fun R _ => isEquivalence_fiber_toImagePoints b R)
  have h₁ : T.obj ((colourPullback (deRhamMap (imageFst b))).obj M) = M :=
    toImagePoints_imageFst_obj b M
  have e : colourPullback (deRhamMap b) = colourPullback (deRhamMap (imageSnd b)) ⋙ T :=
    colourPullback_deRhamMap_comp (toImagePoints b) (imageSnd b)
  let v := T.preimage (eqToHom h₁ ≫ u ≫ eqToHom (Functor.congr_obj e N))
  have hv : HEq (T.map v) u := by
    rw [T.map_preimage]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  refine ⟨v, (Functor.IsUniversalArrowTo.map_equivalence_iff (K := T) (U := 𝟭 _)
    (Functor.leftUnitor _).symm v).1 ?_, hv⟩
  simpa using hu.of_heq e h₁.symm rfl hv

/-- Universal arrows restrict along strict pullbacks. -/
theorem isUniversalArrowTo_of_isPullback_heq (w : a.comp b = q.comp h)
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) (hb' : SSet.leftFibrations (pointsMap b))
    (sq : IsPullback (pointsMap a) (pointsMap q) (pointsMap b) (pointsMap h))
    {M : sheafColours W.deRham} {N : sheafColours V.deRham}
    {u : M ⟶ (colourPullback (deRhamMap b)).obj N}
    (hu : (colourPullback (deRhamMap b)).IsUniversalArrowTo u)
    {v : (colourPullback (deRhamMap a)).obj M ⟶
      (colourPullback (deRhamMap q)).obj ((colourPullback (deRhamMap h)).obj N)}
    (hv : HEq v ((colourPullback (deRhamMap a)).map u)) :
    (colourPullback (deRhamMap q)).IsUniversalArrowTo v := by
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hw : deRhamMap a ≫ deRhamMap b = deRhamMap q ≫ deRhamMap h :=
    (deRhamMap_comp' a b).symm.trans ((congrArg deRhamMap w).trans (deRhamMap_comp' q h))
  obtain ⟨e, -, he⟩ := exists_colourPullback_square hw
  refine (isUniversalArrowTo_colourPullback_push hw (fun ζ hζ =>
    (hb.isLeftAdjointableAt_field (𝟙 V.deRham)).isKeptUniversal_of_isPullback
      (leftFibrations_points_deRhamMap b hb') (isPullback_points_deRhamMap sq hw) hw hζ)
        hu he).of_heq rfl rfl rfl (hv.trans ?_)
  rw [he N]
  exact (CategoryTheory.comp_eqToHom_heq _ _).symm

/-- Universal arrows restrict along strict squares when the restriction from the 2-fibre product is
bijective on the arrows out of their source. -/
theorem isUniversalArrowTo_of_bijective_pairLift (w : a.comp b = q.comp h)
    (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    {M : sheafColours W.deRham} {N : sheafColours V.deRham}
    {u : M ⟶ (colourPullback (deRhamMap b)).obj N}
    (hu : (colourPullback (deRhamMap b)).IsUniversalArrowTo u)
    (hM : ∀ A, Function.Bijective ((colourPullback (deRhamMap (pairLift a q (eqToHom w)))).map :
      ((colourPullback (deRhamMap (fiberProductFst b h))).obj M ⟶ A) → _))
    {v : (colourPullback (deRhamMap a)).obj M ⟶
      (colourPullback (deRhamMap q)).obj ((colourPullback (deRhamMap h)).obj N)}
    (hv : HEq v ((colourPullback (deRhamMap a)).map u)) :
    (colourPullback (deRhamMap q)).IsUniversalArrowTo v := by
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨v₀, hv₀, h₀⟩ := exists_imageArrow_heq hu
  let m := fiberProductMap b (BasedFunctor.id V.toBasedCategory) h
  let E := pairLift (p := b) (q := h.comp (BasedFunctor.id _)) a q (eqToHom w)
  have hm : deRhamMap m ≫ deRhamMap (imageSnd b) = deRhamMap (fiberProductSnd b h) ≫ deRhamMap h :=
    (deRhamMap_comp' m (imageSnd b)).symm.trans (deRhamMap_comp' (fiberProductSnd b h) h)
  have e₁ : (colourPullback (deRhamMap m)).obj ((colourPullback (deRhamMap (imageFst b))).obj M) =
    (colourPullback (deRhamMap (fiberProductFst b h))).obj M :=
      colourPullback_obj_comp (deRhamMap_comp_of_eq rfl) M
  let v₁ := (colourPullback (deRhamMap m)).map v₀ ≫ eqToHom (colourPullback_obj_eq hm N)
  have hv₁ : (colourPullback (deRhamMap (fiberProductSnd b h))).IsUniversalArrowTo v₁ :=
    isUniversalArrowTo_of_isPullback_heq (fiberProductMap_snd b h)
      (LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hb
        (BasedFunctor.id V.toBasedCategory)) (leftFibrations_pointsMap_imagePoints b)
      (isPullback_pointsMap_fiberProduct b h) hv₀ (CategoryTheory.comp_eqToHom_heq _ _)
  have h₁ := isUniversalArrowTo_map_of_bijective (K := colourPullback (deRhamMap E)) hv₁
    fun Z => (congrArg (fun A => Function.Bijective
      ((colourPullback (deRhamMap E)).map : (A ⟶ _) → _)) e₁).mpr (hM _)
  refine h₁.of_heq (colourPullback_deRhamMap_comp E (fiberProductSnd b h)).symm ?_ rfl ?_
  · exact (congrArg _ e₁).trans (colourPullback_obj_comp (deRhamMap_comp_of_eq rfl) M)
  have h₂ : HEq ((colourPullback (deRhamMap E)).map v₁)
      ((colourPullback (deRhamMap E)).map ((colourPullback (deRhamMap m)).map v₀)) :=
    map_heq _ rfl (colourPullback_obj_eq hm N).symm (CategoryTheory.comp_eqToHom_heq _ _)
  refine hv.trans (HEq.trans ?_ h₂.symm)
  refine (map_heq _ ?_ ?_ h₀.symm).trans ((colourPullback_map_heq
    (deRhamMap_comp_of_eq (rfl : a.comp (toImagePoints b) = _)) v₀).trans
      (colourPullback_map_heq (deRhamMap_comp_of_eq (pairLift_comp_fiberProductMap w)) v₀).symm)
  · exact (toImagePoints_imageFst_obj b M).symm
  · exact Functor.congr_obj (colourPullback_deRhamMap_comp (toImagePoints b) (imageSnd b)) N

/-- **Universal arrows restrict along strict squares** that are equivalent to the 2-fibre product
over the reduced algebras. -/
theorem isUniversalArrowTo_of_strictEquivalence (w : a.comp b = q.comp h)
    (hE : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (pairLift a q (eqToHom w)) R)).IsEquivalence)
    (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    {M : sheafColours W.deRham} {N : sheafColours V.deRham}
    {u : M ⟶ (colourPullback (deRhamMap b)).obj N}
    (hu : (colourPullback (deRhamMap b)).IsUniversalArrowTo u)
    {v : (colourPullback (deRhamMap a)).obj M ⟶
      (colourPullback (deRhamMap q)).obj ((colourPullback (deRhamMap h)).obj N)}
    (hv : HEq v ((colourPullback (deRhamMap a)).map u)) :
    (colourPullback (deRhamMap q)).IsUniversalArrowTo v := by
  have := Tori.isEquivalence_colourPullback (isWeakEquivalence_fibre_deRhamMap _ hE)
  exact isUniversalArrowTo_of_bijective_pairLift w hb hu
    (fun _ => Functor.FullyFaithful.map_bijective (.ofFullyFaithful _) _ _) hv

/-- **Universal arrows restrict along strict squares** that are an embedded part of the 2-fibre
product off which their source vanishes. -/
theorem isUniversalArrowTo_of_strictSquare (w : a.comp b = q.comp h)
    (hE : IsEmbeddedPart (pairLift a q (eqToHom w)))
    (hP : IsSeenAtFields (fiberProduct b h)) (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    {M : sheafColours W.deRham} {N : sheafColours V.deRham}
    {u : M ⟶ (colourPullback (deRhamMap b)).obj N}
    (hu : (colourPullback (deRhamMap b)).IsUniversalArrowTo u)
    (hM : ∀ x ∈ pointsOff (pairLift a q (eqToHom w)), IsField ((fiberProduct b h).p.obj x) →
      VanishesAt (toSkeleton M) x.fst)
    {v : (colourPullback (deRhamMap a)).obj M ⟶
      (colourPullback (deRhamMap q)).obj ((colourPullback (deRhamMap h)).obj N)}
    (hv : HEq v ((colourPullback (deRhamMap a)).map u)) :
    (colourPullback (deRhamMap q)).IsUniversalArrowTo v :=
  isUniversalArrowTo_of_bijective_pairLift w hb hu (fun _ => hE.bijective_colourPullback_map hP
    (fun x hx hf => toSkeleton_colourPullback (deRhamMap (fiberProductFst b h)) M ▸
      (vanishesAt_pullbackClass_iff (fiberProductFst b h)).2 (hM x hx hf)) _) hv

end MainEquivalence

end

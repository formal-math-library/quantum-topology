import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.UniversalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartCompact

/-!
# Direct images along smooth affine maps preserve coproducts

Along a smooth affine map of prestacks in groupoids the structure sheaf of the de Rham prestack is
compact over each affine dg point, as such maps are smooth maps of affine schemes there.  The points
over those with a map from a point `x` are the ones with a map from the universal point over `x`.

## Main definitions

* `SatakeTheory.Transforms.mapsImage`: maps out of a point as maps out of its image.
* `SatakeTheory.Transforms.sliceImage`: the map of dg points that it induces.

## Main results

* `SatakeTheory.Transforms.isPullback_sliceImage`: the fibre product with the points under `x`.
* `SatakeTheory.Transforms.HasUniversalPoints.hasCompactUnits`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack InfinityCat
open DerivedGeometry.Prestack (dgPoints.algebra)
open InfinityCat.FamilySheaves SatakeTheory.CoarseFunctor.Frame SatakeTheory.CoarseFunctor.Vanishing

namespace SatakeTheory.Transforms

section Points

variable {k : Type u} [CommRing k] {E X : ClassicalPrestack k}
  (q : E.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- The maps out of a point, as maps out of its image. -/
def mapsImage (e : E.obj) : (E.mapsFrom e).Elements ⥤ (X.mapsFrom (q.obj e)).Elements where
  obj t := ⟨q.obj t.1, ⟨q.map t.2.down⟩⟩
  map s := ⟨q.map s.1, ULift.ext _ _ ((q.map_comp _ _).symm.trans
    (congrArg (fun t => q.map (ULift.down t)) s.2))⟩
  map_id t := Subtype.ext (q.map_id t.1)
  map_comp s s' := Subtype.ext (q.map_comp s.1 s'.1)

variable {q} in
/-- **Left fibrations are equivalences on the maps out of a point.** -/
theorem trivialFibrations_nerveMap_mapsImage (hq : leftFibrations (pointsMap q)) (e : E.obj) :
    trivialFibrations (nerveMap (mapsImage q e)) := by
  have : (mapsImage q e).Full := ⟨fun {t t'} r => by
    obtain ⟨s, hs, hs'⟩ := exists_factor_of_map q t.2.down t'.2.down r.1 (congrArg ULift.down r.2)
    exact ⟨⟨s, ULift.ext _ _ hs⟩, Subtype.ext hs'⟩⟩
  have : (mapsImage q e).Faithful := ⟨fun {t t'} s s' h => by
    have h' := congrArg (fun r => X.p.map r.1) h
    refine Subtype.ext (E.hom_ext_of_factor t.2.down ?_ ((congrArg ULift.down s.2).trans
      (congrArg ULift.down s'.2).symm))
    exact (cancel_mono _).1 ((cancel_epi _).1 ((map_map_eq q s.1).symm.trans
      (h'.trans (map_map_eq q s'.1))))⟩
  refine trivialFibrations_nerveMap _ fun r => ?_
  obtain ⟨y, ⟨r⟩⟩ := r
  obtain ⟨b, t, ht⟩ := LanglandsTheory.exists_isHomLift_of_leftFibrations hq e r
  obtain rfl := IsHomLift.codomain_eq q.toFunctor r t
  exact ⟨⟨b, ⟨t⟩⟩, Sigma.ext rfl (heq_of_eq (ULift.ext _ _ ((IsHomLift.fac' q.toFunctor r t).trans
    ((Category.id_comp _).trans (Category.comp_id r)))))⟩

end Points

section Slices

variable {k : Type u} [CommRing k] {E X : ClassicalPrestack k}
  (q : E.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- The dg points with a map from a point, as points with a map from its image. -/
def sliceImage (e : E.obj) : (nerveElements (classicalPoints E) (E.mapsFrom e)).left ⟶
    (nerveElements (classicalPoints X) (X.mapsFrom (q.obj e))).left :=
  pullback.lift (slicePoints E e ≫ Prestack.dgPointsMap (deRhamMap q))
    (pullback.snd (classicalPoints E) (nerveMap (CategoryOfElements.π (E.mapsFrom e))) ≫
      nerveMap (mapsImage q e)) ((Category.assoc _ _ _).trans ((congrArg (slicePoints E e ≫ ·)
        (dgPointsMap_classicalPoints q)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pointsMap q) pullback.condition).trans ((Category.assoc _ _ _).trans
            (Category.assoc _ _ _).symm)))))

theorem sliceImage_slicePoints (e : E.obj) : sliceImage q e ≫ slicePoints X (q.obj e) =
    slicePoints E e ≫ Prestack.dgPointsMap (deRhamMap q) :=
  pullback.lift_fst _ _ _

variable {q} in
/-- **Along a left fibration the dg points with a map from a point** are those with a map from its
image. -/
theorem trivialFibrations_sliceImage (hq : leftFibrations (pointsMap q)) (e : E.obj) :
    trivialFibrations (sliceImage q e) := by
  have h₁ := (IsPullback.of_hasPullback (classicalPoints E)
    (nerveMap (CategoryOfElements.π (E.mapsFrom e)))).flip.paste_vert
      (isPullback_dgPointsMap_classicalPoints q)
  have h₂ := (IsPullback.of_hasPullback (classicalPoints X)
    (nerveMap (CategoryOfElements.π (X.mapsFrom (q.obj e))))).flip
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (IsPullback.of_bot (v₁₁ := sliceImage q e) (v₁₂ := nerveMap (mapsImage q e)) ?_
      (pullback.lift_snd _ _ _).symm h₂) (trivialFibrations_nerveMap_mapsImage hq e)
  change IsPullback _ (sliceImage q e ≫ slicePoints X (q.obj e)) _ _
  rw [sliceImage_slicePoints]
  exact h₁

variable {q} {x : X.obj} {e : E.obj} {m : x ⟶ q.obj e}

/-- The points over those with a map from `x` are the ones with a map from a universal point. -/
theorem isPullback_mapsImage (h : q.toFunctor.IsUniversalArrowTo m) :
    IsPullback (nerveMap (mapsImage q e ⋙ NatTrans.mapElements
        (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})))
      (nerveMap (CategoryOfElements.π (E.mapsFrom e)))
      (nerveMap (CategoryOfElements.π (X.mapsFrom x))) (pointsMap q) := by
  refine isPullback_of_vertices rfl (isDiscreteLeftFibration_nerveMap_π (E.mapsFrom e))
    (isDiscreteLeftFibration_nerveMap_π (X.mapsFrom x)) fun a b hab => ?_
  change ComposableArrows (X.mapsFrom x).Elements 0 at a
  change ComposableArrows E.obj 0 at b
  obtain ⟨⟨y, ⟨f⟩⟩, rfl⟩ := ComposableArrows.mk₀_surjective a
  obtain ⟨c, rfl⟩ := ComposableArrows.mk₀_surjective b
  obtain rfl : y = q.obj c := congrArg (fun z : ComposableArrows X.obj 0 => z.obj 0) hab
  obtain ⟨t, rfl⟩ := (h c).2 f
  refine ⟨ComposableArrows.mk₀ ⟨c, ⟨t⟩⟩, ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩,
    fun z hz => ?_⟩
  change ComposableArrows (E.mapsFrom e).Elements 0 at z
  obtain ⟨⟨c', ⟨t'⟩⟩, rfl⟩ := ComposableArrows.mk₀_surjective z
  obtain rfl : c' = c := congrArg (fun z : ComposableArrows E.obj 0 => z.obj 0) hz.2
  have h' := congrArg (fun z : ComposableArrows (X.mapsFrom x).Elements 0 => z.obj 0) hz.1
  refine ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq (ULift.ext _ _ ((h c').1 ?_))))
  exact congrArg ULift.down (eq_of_heq (Sigma.mk.inj h').2)

/-- **The dg points over those with a map from `x`** are the ones with a map from a universal
point. -/
theorem isPullback_sliceImage (h : q.toFunctor.IsUniversalArrowTo m) :
    IsPullback (sliceImage q e ≫ (sliceMap X m).left) (slicePoints E e) (slicePoints X x)
      (Prestack.dgPointsMap (deRhamMap q)) := by
  have h₁ := (IsPullback.of_hasPullback (classicalPoints E)
    (nerveMap (CategoryOfElements.π (E.mapsFrom e)))).flip.paste_horiz (isPullback_mapsImage h)
  have h₂ : (sliceImage q e ≫ (sliceMap X m).left) ≫ pullback.snd (classicalPoints X)
      (nerveMap (CategoryOfElements.π (X.mapsFrom x))) = pullback.snd (classicalPoints E)
        (nerveMap (CategoryOfElements.π (E.mapsFrom e))) ≫ nerveMap (mapsImage q e ⋙
          NatTrans.mapElements (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})) :=
    (Category.assoc _ _ _).trans ((congrArg (sliceImage q e ≫ ·) (elementsOverMap_snd _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        (Category.assoc _ _ _))))
  refine .of_right ((congrArg₂ (fun a b => IsPullback a (slicePoints E e) _ b) h₂
    (dgPointsMap_classicalPoints q)).mpr h₁) ?_ (IsPullback.of_hasPullback (classicalPoints X)
      (nerveMap (CategoryOfElements.π (X.mapsFrom x)))).flip
  refine (Category.assoc _ _ _).trans ((congrArg (sliceImage q e ≫ ·)
    (elementsOverMap_fst _ _)).trans (sliceImage_slicePoints q e))

end Slices

variable {k : Type u} [Field k] [CharZero k] {E X : ClassicalPrestack k}
  {q : E.toBasedCategory ⥤ᵇ X.toBasedCategory}

variable (X) in
/-- Along a smooth map of points the charts have compact units. -/
theorem hasCompactUnits_sliceMap [Quasicategory (DGAlgebra k)] {x y : X.obj} (m : x ⟶ y)
    (hm : (X.p.map m).hom.toRingHom.Smooth) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k)
      (slicePoints X x ≫ dgPoints.algebra X.deRham) (sliceMap X m).left := by
  have h := (hasCompactUnits_of_smooth (X.p.map m) hm).of_isPullback
    (isPullback_sliceScheme X m (𝟙 (pointSpec x)) (𝟙 (pointSpec y))
      ((algSpec (CommRingCat.of k)).map (X.p.map m).op)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    (leftFibrations_of_trivialFibrations (trivialFibrations_sliceScheme X _))
  exact sliceScheme_algebra X (𝟙 (pointSpec x)) ▸ h

/-- **Smooth affine maps have compact units.** -/
theorem HasUniversalPoints.hasCompactUnits [Quasicategory (DGAlgebra k)]
    (hq : HasUniversalPoints (smoothMaps k) q) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra X.deRham)
      (Prestack.dgPointsMap (deRhamMap q)) := by
  intro U W g s f hsq hg c hc
  obtain ⟨x, g, rfl, hl⟩ : ∃ (x : X.obj) (g' : U ⟶ _), g' ≫ slicePoints X x = g ∧
    SSet.leftFibrations g' := ⟨_, exists_lift_slicePoints X hg hc ⟨𝟙 _⟩⟩
  obtain ⟨e, m, hm, hu⟩ := hq.exists_universal x
  have h₁ := (isPullback_sliceImage hu).flip
  obtain ⟨r, hr, hr'⟩ : ∃ r : W ⟶ _, r ≫ slicePoints E e = s ∧
      r ≫ sliceImage q e ≫ (sliceMap X m).left = f ≫ g :=
    ⟨_, h₁.lift_fst _ _ (hsq.w.trans (Category.assoc _ _ _).symm), h₁.lift_snd _ _ _⟩
  have h₂ := IsPullback.of_hasPullback (sliceMap X m).left g
  obtain ⟨z, hz, hz'⟩ : ∃ z : W ⟶ pullback (sliceMap X m).left g,
      z ≫ pullback.fst _ _ = r ≫ sliceImage q e ∧ z ≫ pullback.snd _ _ = f :=
    ⟨_, h₂.lift_fst _ _ ((Category.assoc _ _ _).trans hr'), h₂.lift_snd _ _ _⟩
  have hzt : trivialFibrations z :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_bot (hz' ▸ .of_right (hr ▸ hsq) hr' h₁) hz.symm h₂)
      (trivialFibrations_sliceImage hq.leftFibrations e)
  have key := hasCompactUnits_sliceMap X m
    (((smoothMaps k).cancel_right_of_respectsIso _ (eqToHom _)).1 hm) g _ _ h₂ hl c hc
  have hp := isModuleFamily_moduleFamilyProj k
  refine .of_isEquivalence (z := z) (isEquivalence_pullbackFunctor_of_descends hp.family ?_
    (MarkedPair.descends_of_trivialFibration (isCoCartesianFibration_oneProj hp.family.1).1 hzt))
      key
  rw [← Category.assoc, hz', Category.assoc]

end SatakeTheory.Transforms

end

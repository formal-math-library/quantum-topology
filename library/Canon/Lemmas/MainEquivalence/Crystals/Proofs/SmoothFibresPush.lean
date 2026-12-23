import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartCompact
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush
import Canon.MainEquivalence.SmoothFibres

/-!
# Push-forward of crystals along maps with smooth fibres

Let a morphism of prestacks in groupoids have smooth fibres.  Over the chart of a point of the
target the source is the chart of the universal point, so there the morphism is a smooth map of
affine schemes.  Hence the unit sheaf is compact along the morphism, and push-forward of crystals is
pointwise.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPullback_slicePoints`: the points over a chart.
* `SatakeTheory.MainEquivalence.hasCompactUnits_of_hasSmoothFibres`: the unit sheaf.
* `SatakeTheory.MainEquivalence.hasPointwisePushforward_imagePoints`: push-forward.
-/

universe u v

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (dgPoints.algebra dgPointsMap)
open SatakeTheory.CoarseFunctor.Vanishing InfinityCat.FamilySheaves

noncomputable section

/-- A morphism lifts along a functor whose nerve is a left fibration. -/
theorem InfinityCat.exists_lift_of_leftFibrations {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} (hF : SSet.leftFibrations (nerveMap F)) {b : C} {v : D} (s : F.obj b ⟶ v) :
    ∃ (w : C) (t : b ⟶ w) (h : F.obj w = v), F.map t ≫ eqToHom h = s := by
  obtain ⟨y, e, hy, he⟩ := SSet.leftFibrations.exists_edge_lift hF (nerveEquiv.symm b)
    (b := nerveEquiv.symm v)
    ⟨ComposableArrows.mk₁ s, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
  obtain ⟨X₀, X₁, f, hf⟩ := ComposableArrows.mk₁_surjective (C := C) e.edge
  have h₀ := congrArg (fun G : ComposableArrows C 0 => G.obj 0) e.src_eq
  rw [hf] at h₀ he
  obtain rfl : X₀ = b := h₀
  have h₁ : F.obj X₁ = v := Functor.congr_obj he 1
  have h₂ := Functor.congr_hom he (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  refine ⟨X₁, f, h₁, ?_⟩
  replace h₂ : F.map f = 𝟙 _ ≫ s ≫ eqToHom h₁.symm := h₂
  rw [h₂]
  simp

namespace SatakeTheory.MainEquivalence

section Slices

variable {k : Type u} [CommRing k] {E V : ClassicalPrestack k}
  (π : E.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- Maps of points factor uniquely as their images do. -/
theorem existsUnique_factor_image {a b c : E.obj} (φ : a ⟶ b) (g : a ⟶ c)
    (h : π.obj b ⟶ π.obj c) (e : π.map φ ≫ h = π.map g) :
    ∃! χ : b ⟶ c, φ ≫ χ = g ∧ π.map χ = h := by
  have hw {x y : E.obj} (t : x ⟶ y) : V.p.map (π.map t) =
      eqToHom (π.w_obj x) ≫ E.p.map t ≫ eqToHom (π.w_obj y).symm := Functor.congr_hom π.w t
  have e' := congrArg V.p.map e
  rw [Functor.map_comp, hw, hw] at e'
  obtain ⟨χ, ⟨h₁, h₂⟩, hχ⟩ := E.existsUnique_factor φ g
    (eqToHom (π.w_obj b).symm ≫ V.p.map h ≫ eqToHom (π.w_obj c)) (by
      simpa using congrArg (fun t => eqToHom (π.w_obj a).symm ≫ t ≫ eqToHom (π.w_obj c)) e')
  refine ⟨χ, ⟨h₂, (V.existsUnique_factor (π.map φ) (π.map g) (V.p.map h) ?_).unique
    ⟨by simp [hw, h₁], ?_⟩ ⟨rfl, e⟩⟩, fun χ' h' => hχ χ' ⟨?_, h'.1⟩⟩
  · rw [← Functor.map_comp, e]
  · rw [← Functor.map_comp, h₂]
  · rw [← h'.2, hw]
    simp

/-- The maps out of a point, as maps out of its image. -/
def mapsToImage (b : E.obj) : (E.mapsFrom b).Elements ⥤ (V.mapsFrom (π.obj b)).Elements where
  obj z := ⟨π.obj z.1, ⟨π.map z.2.down⟩⟩
  map {_ _} f := ⟨π.map f.1, ULift.ext _ _ ((π.map_comp _ _).symm.trans
    (congrArg (fun t => π.map t) (congrArg ULift.down f.2)))⟩
  map_id _ := CategoryOfElements.ext _ _ _ (π.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (π.map_comp _ _)

/-- **The maps out of a point of a left fibration** are those out of its image. -/
theorem trivialFibrations_mapsToImage (hπ : leftFibrations (pointsMap π)) (b : E.obj) :
    trivialFibrations (nerveMap (mapsToImage π b)) := by
  have : (mapsToImage π b).Full := ⟨fun {z w} g => by
    obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := existsUnique_factor_image π (a := b) (b := z.1) (c := w.1) z.2.down
      w.2.down g.1 (congrArg ULift.down g.2)
    exact ⟨⟨χ, ULift.ext _ _ h₁⟩, CategoryOfElements.ext _ _ _ h₂⟩⟩
  have : (mapsToImage π b).Faithful := ⟨fun {z w} f f' h => CategoryOfElements.ext _ _ _
    ((existsUnique_factor_image π (a := b) (b := z.1) (c := w.1) z.2.down w.2.down
      (π.map f.1) ((π.map_comp _ _).symm.trans (congrArg (fun t => π.map t)
        (congrArg ULift.down f.2)))).unique
      ⟨congrArg ULift.down f.2, rfl⟩ ⟨congrArg ULift.down f'.2, (congrArg Subtype.val h).symm⟩)⟩
  refine trivialFibrations_nerveMap _ fun ⟨v, ⟨s⟩⟩ => ?_
  obtain ⟨w, t, rfl, h⟩ := exists_lift_of_leftFibrations hπ s
  exact ⟨⟨w, ⟨t⟩⟩, Sigma.ext rfl (heq_of_eq (ULift.ext _ _
    ((Category.comp_id _).symm.trans h)))⟩

variable {π} {a : V.obj} {b : E.obj} {m : a ⟶ π.obj b}
  (h : ∀ {c : E.obj} (f : a ⟶ π.obj c), ∃! t : b ⟶ c, m ≫ π.map t = f)

include h in
/-- The points under a point are the maps out of the universal one. -/
theorem isPullback_mapsToImage : IsPullback (nerveMap (mapsToImage π b ⋙ NatTrans.mapElements
      (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})))
    (nerveMap (CategoryOfElements.π (E.mapsFrom b)))
      (nerveMap (CategoryOfElements.π (V.mapsFrom a))) (pointsMap π) := by
  refine isPullback_of_vertices rfl (isDiscreteLeftFibration_nerveMap_π _)
    (isDiscreteLeftFibration_nerveMap_π (V.mapsFrom a)) fun x y hxy => ?_
  change ComposableArrows (V.mapsFrom a).Elements 0 at x
  change ComposableArrows E.obj 0 at y
  have h₀ : (x.obj 0).1 = π.obj (y.obj 0) :=
    congrArg (fun z : ComposableArrows V.obj 0 => z.obj 0) hxy
  obtain ⟨⟨v, ⟨f⟩⟩, rfl⟩ : ∃ t, x = ComposableArrows.mk₀ t := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨c, rfl⟩ : ∃ t, y = ComposableArrows.mk₀ t := ⟨y.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain rfl : v = π.obj c := h₀
  obtain ⟨t, rfl, ht⟩ := h f
  refine ⟨ComposableArrows.mk₀ ⟨c, ⟨t⟩⟩, ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩,
    fun w hw => ?_⟩
  change ComposableArrows (E.mapsFrom b).Elements 0 at w
  obtain ⟨⟨c', ⟨t'⟩⟩, rfl⟩ : ∃ t, w = ComposableArrows.mk₀ t := ⟨w.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain rfl : c' = c := congrArg (fun z : ComposableArrows E.obj 0 => z.obj 0) hw.2
  have h₁ := congrArg (fun z : ComposableArrows (V.mapsFrom a).Elements 0 => z.obj 0) hw.1
  rw [ht t' (congrArg ULift.down (eq_of_heq (Sigma.mk.inj h₁).2))]

include h in
/-- The points over the chart of a point are the chart of the universal one, up to a trivial
fibration. -/
theorem exists_isPullback_slicePoints (hπ : leftFibrations (pointsMap π)) :
    ∃ j : (nerveElements (classicalPoints E) (E.mapsFrom b)).left ⟶
        (nerveElements (classicalPoints V) (V.mapsFrom (π.obj b))).left,
      trivialFibrations j ∧ IsPullback (slicePoints E b) (j ≫ (sliceMap V m).left)
        (dgPointsMap (deRhamMap π)) (slicePoints V a) := by
  have hE := (IsPullback.of_hasPullback (classicalPoints E)
    (nerveMap (CategoryOfElements.π (E.mapsFrom b)))).flip
  have hV (c : V.obj) := (IsPullback.of_hasPullback (classicalPoints V)
    (nerveMap (CategoryOfElements.π (V.mapsFrom c)))).flip
  have hP := isPullback_dgPointsMap_classicalPoints π
  have h₁ := hE.paste_vert hP
  have w : pullback.snd (classicalPoints E) (nerveMap (CategoryOfElements.π (E.mapsFrom b))) ≫
      nerveMap (mapsToImage π b) ≫ nerveMap (CategoryOfElements.π (V.mapsFrom (π.obj b))) =
        (slicePoints E b ≫ dgPointsMap (deRhamMap π)) ≫ classicalPoints V := h₁.w
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j, j ≫ slicePoints V (π.obj b) = _ ∧ j ≫ pullback.snd _ _ = _ :=
    ⟨(hV (π.obj b)).lift _ _ ((Category.assoc _ _ _).trans w), (hV _).lift_snd _ _ _,
      (hV _).lift_fst _ _ _⟩
  refine ⟨j, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_bot (hj₁ ▸ h₁) hj₂.symm (hV (π.obj b))) (trivialFibrations_mapsToImage π hπ b)
  · have e : pullback.snd _ _ ≫ nerveMap (mapsToImage π b ⋙ NatTrans.mapElements
        (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})) =
          (j ≫ (sliceMap V m).left) ≫ pullback.snd _ _ := by
      rw [Category.assoc, show (sliceMap V m).left ≫ pullback.snd (classicalPoints V) (nerveMap
        (CategoryOfElements.π (V.mapsFrom a))) = _ from elementsOverMap_snd _ _, reassoc_of% hj₂]
      rfl
    refine (IsPullback.of_right (Eq.mp (congrArg₂ (fun x y => IsPullback x _ _ y) e hP.w)
      (hE.paste_horiz (isPullback_mapsToImage h))) ?_ (hV a)).flip
    rw [Category.assoc, show (sliceMap V m).left ≫ pullback.fst (classicalPoints V) (nerveMap
      (CategoryOfElements.π (V.mapsFrom a))) = _ from elementsOverMap_fst _ _]
    exact hj₁

/-- Smooth fibres are kept when points with an isomorphism from their image take the place of
points. -/
theorem _root_.DerivedGeometry.ClassicalPrestack.HasSmoothFibres.imagePoints
    {W : ClassicalPrestack k} {θ : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : HasSmoothFibres θ) :
    HasSmoothFibres (fiberProductSnd θ (BasedFunctor.id V.toBasedCategory)) := by
  intro a
  obtain ⟨b, m, hm, hu⟩ := h a
  refine ⟨(LanglandsSpectral.toImagePoints θ).obj b, m, hm, ?_⟩
  rintro ⟨c, c', (e : θ.obj c ≅ c'), he⟩ (f : a ⟶ c')
  obtain ⟨t, ht, hu'⟩ := hu (f ≫ e.inv)
  refine ⟨⟨t, θ.map t ≫ e.hom, (Category.id_comp _).symm⟩, ?_, ?_⟩
  · have key : m ≫ θ.map t ≫ e.hom = f := by simp [reassoc_of% ht]
    exact key
  · rintro ⟨(t₁ : b ⟶ c), (t₂ : θ.obj b ⟶ c'), hw⟩ (rfl : m ≫ t₂ = f)
    replace hw : θ.map t₁ ≫ e.hom = t₂ := hw.trans (Category.id_comp _)
    obtain rfl : t₁ = t := hu' _ (by simp [← hw])
    exact FiberProductPoint.Hom.ext rfl hw.symm

end Slices

/-- Compact units are kept by trivial fibrations of the source. -/
theorem _root_.SatakeTheory.HasCompactUnits.trivialFibration_comp {M S K L L' : SSet.{u + 1}}
    {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S] {hp : IsModuleFamily p} {v : K ⟶ S} {z : L ⟶ K}
    (h : HasCompactUnits hp v z) {j : L' ⟶ L} (hj : trivialFibrations j) :
    HasCompactUnits hp v (j ≫ z) := by
  intro U W g a f hsq hg c hc
  have sq := IsPullback.of_hasPullback z g
  let q : W ⟶ pullback z g := sq.lift (a ≫ j) f ((Category.assoc _ _ _).trans hsq.w)
  have hq : trivialFibrations q := MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (IsPullback.of_bot (h₁₁ := a) (by rwa [sq.lift_snd]) (sq.lift_fst _ _ _).symm sq) hj
  have hv := h g _ _ sq hg c hc
  refine HasCompactUnit.of_isEquivalence (z := q) (h := ?_) ?_ hv
  · rw [← Category.assoc, sq.lift_snd]
  · exact isEquivalence_pullbackFunctor_of_descends hp.family _
      (MarkedPair.descends_of_trivialFibration (isCoCartesianFibration_oneProj hp.family.1).1 hq)

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- The unit sheaf is compact along the smooth maps of charts. -/
theorem hasCompactUnits_sliceMap {X : ClassicalPrestack k} {a b : X.obj} {m : a ⟶ b}
    (hm : (X.p.map m).hom.toRingHom.Smooth) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k)
      (slicePoints X a ≫ dgPoints.algebra X.deRham) (sliceMap X m).left := by
  have key := (hasCompactUnits_of_smooth (X.p.map m) hm).of_isPullback
    (isPullback_sliceScheme X m (𝟙 (pointSpec a)) (𝟙 (pointSpec b))
      ((algSpec (CommRingCat.of k)).map (X.p.map m).op)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    (leftFibrations_of_trivialFibrations (trivialFibrations_sliceScheme X _))
  exact (sliceScheme_algebra X (𝟙 (pointSpec a))) ▸ key

variable {W E V : ClassicalPrestack k}

/-- **The unit sheaf is compact** along left fibrations with smooth fibres. -/
theorem hasCompactUnits_of_hasSmoothFibres {π : E.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hπ : leftFibrations (pointsMap π)) (h : HasSmoothFibres π) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V.deRham)
      (dgPointsMap (deRhamMap π)) := by
  intro U T g s f hsq hg c hc
  obtain ⟨g', hg', hl⟩ :=
    exists_lift_slicePoints V (a := classicalPointAt (g.app _ c)) hg hc ⟨𝟙 _⟩
  obtain ⟨b, m, hm, hu⟩ := h (classicalPointAt (g.app _ c))
  obtain ⟨j, hj, sq⟩ := exists_isPullback_slicePoints hu hπ
  rw [← hg'] at hsq
  have h₁ : IsPullback (sq.lift s (f ≫ g') (hsq.w.trans (Category.assoc _ _ _).symm)) f
      (j ≫ (sliceMap V m).left) g' :=
    IsPullback.of_right (by rwa [sq.lift_fst]) (sq.lift_snd _ _ _) sq
  have key := (hasCompactUnits_sliceMap hm).trivialFibration_comp hj g' _ _ h₁ hl c hc
  rwa [← Category.assoc g', hg'] at key

/-- **Push-forward of crystals** is pointwise along maps with smooth fibres, when points with an
isomorphism from their image take the place of points. -/
theorem hasPointwisePushforward_imagePoints {θ : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (h : HasSmoothFibres θ) : Prestack.HasPointwisePushforward
      (deRhamMap (fiberProductSnd θ (BasedFunctor.id V.toBasedCategory))) :=
  have hθ := LanglandsSpectral.leftFibrations_pointsMap_imagePoints θ
  (exists_pushforward_of_hasCompactUnits _
    (Prestack.leftFibrations_dgPointsMap _ (leftFibrations_points_deRhamMap _ hθ))
    (hasCompactUnits_of_hasSmoothFibres hθ h.imagePoints)).1

end SatakeTheory.MainEquivalence

end

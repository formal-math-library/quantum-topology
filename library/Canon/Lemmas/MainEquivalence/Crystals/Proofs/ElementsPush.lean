import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartCompact
import Canon.MainEquivalence.SmoothElements

/-!
# Push-forward of crystals from prestacks of elements

Let a functor on a prestack in groupoids have smooth elements.  Over the chart of a point they form
the chart of the universal element, a base change of a smooth map of affine schemes.  So crystals
can be pushed forward from the prestack of elements, pointwise and with coproducts.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPullback_elementsProj`: the elements over a chart.
* `SatakeTheory.MainEquivalence.hasCompactUnits_elementsProj`: the unit sheaf.
* `SatakeTheory.MainEquivalence.exists_rightAdjoint_elementsProj`: push-forward.
* `SatakeTheory.MainEquivalence.leftOrthogonal_kernel_elementsProj`: crystals without maps to those
  that vanish over a class of points.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (dgPoints.algebra dgPointsMap isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Vanishing

noncomputable section

namespace SatakeTheory.MainEquivalence

section Square

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {F : X.obj ⥤ Type u} {a b : X.obj}

/-- The maps out of a point with an element, as elements. -/
def mapsToElements (e : F.obj b) : (X.mapsFrom b).Elements ⥤ F.Elements where
  obj z := ⟨z.1, F.map z.2.down e⟩
  map {_ w} f := ⟨f.1, (Functor.map_comp_apply F _ _ _).symm.trans
    (congrArg (fun t : b ⟶ w.1 => F.map t e) (congrArg ULift.down f.2))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

variable {m : a ⟶ b} {e : F.obj b}
  (h : ∀ {c : X.obj} (f : a ⟶ c) (x : F.obj c), ∃! g : b ⟶ c, m ≫ g = f ∧ F.map g e = x)

include h in
/-- The elements over the maps out of `a` are the maps out of the universal one. -/
theorem isPullback_mapsToElements : IsPullback (nerveMap (mapsToElements e))
    (nerveMap (NatTrans.mapElements
      (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})))
    (nerveMap (CategoryOfElements.π F)) (nerveMap (CategoryOfElements.π (X.mapsFrom a))) := by
  refine isPullback_of_vertices rfl (.of_comp (isDiscreteLeftFibration_nerveMap_π _)
    (isDiscreteLeftFibration_nerveMap_π (X.mapsFrom b)))
    (ReducedPoints.isDiscreteLeftFibration_elements_small _) fun x y hxy => ?_
  change ComposableArrows F.Elements 0 at x
  change ComposableArrows (X.mapsFrom a).Elements 0 at y
  have h₀ : (x.obj 0).1 = (y.obj 0).1 := congrArg (fun z : ComposableArrows X.obj 0 => z.obj 0) hxy
  obtain ⟨⟨c, t⟩, rfl⟩ : ∃ t, x = ComposableArrows.mk₀ t := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨⟨c', ⟨f⟩⟩, rfl⟩ : ∃ t, y = ComposableArrows.mk₀ t := ⟨y.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain rfl : c = c' := h₀
  obtain ⟨g, ⟨rfl, rfl⟩, hg⟩ := h f t
  refine ⟨ComposableArrows.mk₀ ⟨c, ⟨g⟩⟩, ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩,
    fun w hw => ?_⟩
  change ComposableArrows (X.mapsFrom b).Elements 0 at w
  obtain ⟨⟨c', ⟨g'⟩⟩, rfl⟩ : ∃ t, w = ComposableArrows.mk₀ t := ⟨w.obj 0, ComposableArrows.ext₀ rfl⟩
  have h₁ := congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0) hw.1
  have h₂ := congrArg (fun z : ComposableArrows (X.mapsFrom a).Elements 0 => z.obj 0) hw.2
  obtain rfl : c' = c := congrArg Sigma.fst h₁
  rw [hg g' ⟨congrArg ULift.down (eq_of_heq (Sigma.mk.inj h₂).2), eq_of_heq (Sigma.mk.inj h₁).2⟩]

include h in
/-- The elements over the chart of `a` are the chart of the point with the universal element. -/
theorem exists_isPullback_elementsProj : ∃ T, IsPullback T (sliceMap X m).left
    (dgPointsMap (deRhamMap (elementsProj X F))) (slicePoints X a) := by
  have h₁ : IsPullback (pullback.snd (classicalPoints X)
        (nerveMap (CategoryOfElements.π (X.mapsFrom b)))) (sliceMap X m).left
      (nerveMap (NatTrans.mapElements (Functor.whiskerRight (coyoneda.map m.op) _)))
      (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFrom a)))) := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst _ _)
      (v₂₂ := nerveMap (CategoryOfElements.π (X.mapsFrom a))) (h₃₁ := classicalPoints X) ?_ ?_
      (IsPullback.of_hasPullback _ _).flip
    · rw [show (sliceMap X m).left ≫ pullback.fst (classicalPoints X) (nerveMap
        (CategoryOfElements.π (X.mapsFrom a))) = _ from elementsOverMap_fst _ _]
      exact (IsPullback.of_hasPullback _ _).flip
    · exact (elementsOverMap_snd _ _).symm
  have h₂ := h₁.paste_horiz (isPullback_mapsToElements h)
  rw [← pullback.condition] at h₂
  have h₃ := isPullback_dgPointsMap_classicalPoints (elementsProj X F)
  have w := h₂.w.trans (Category.assoc _ _ _).symm
  obtain ⟨T, h₄, h₅⟩ : ∃ T, T ≫ classicalPoints (elementsPrestack X F) = _ ∧
    T ≫ dgPointsMap (deRhamMap (elementsProj X F)) = _ :=
      ⟨h₃.lift _ _ w, h₃.lift_fst _ _ w, h₃.lift_snd _ _ w⟩
  exact ⟨T, IsPullback.of_right (h₄ ▸ h₂) h₅ h₃⟩

end Square

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {X : ClassicalPrestack k}
  {F : X.obj ⥤ Type u} (hF : HasSmoothElements F)

include hF in
/-- **The unit sheaf is compact** along prestacks of smooth elements. -/
theorem hasCompactUnits_elementsProj :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra X.deRham)
      (dgPointsMap (deRhamMap (elementsProj X F))) := by
  intro U W g s f hsq hg c hc
  let a := classicalPointAt (g.app _ c)
  obtain ⟨g', hg', hl⟩ := exists_lift_slicePoints X (a := a) hg hc ⟨𝟙 _⟩
  obtain ⟨b, m, e, hm, hu⟩ := hF a
  obtain ⟨T, h₂⟩ := exists_isPullback_elementsProj hu
  rw [← hg'] at hsq
  have h₃ : IsPullback (h₂.lift s (f ≫ g') (hsq.w.trans (Category.assoc _ _ _).symm)) f
      (sliceMap X m).left g' :=
    IsPullback.of_right (by rwa [h₂.lift_fst]) (h₂.lift_snd _ _ _) h₂
  have h₄ := h₃.paste_horiz (isPullback_sliceScheme X m (𝟙 (pointSpec a)) (𝟙 (pointSpec b))
    ((algSpec (CommRingCat.of k)).map (X.p.map m).op)
    ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hτ : leftFibrations (sliceScheme X (𝟙 (pointSpec a))) :=
    leftFibrations_of_trivialFibrations (trivialFibrations_sliceScheme X _)
  have key := hasCompactUnits_of_smooth (X.p.map m) hm _ _ _ h₄
    (leftHornInclusions.rlp.comp_mem _ _ hl hτ) c hc
  have e : (g' ≫ sliceScheme X (𝟙 (pointSpec a))) ≫ dgPoints.algebra _ =
      g ≫ dgPoints.algebra X.deRham := by
    rw [Category.assoc, sliceScheme_algebra, ← hg', Category.assoc]
    rfl
  exact e ▸ key

omit [Quasicategory (DGAlgebra k)]

include hF in
/-- **Push-forward of crystals from a prestack of smooth elements** preserves coproducts. -/
theorem exists_rightAdjoint_elementsProj :
    ∃ R : StableHomotopy (isStableCategory_qcoh (elementsPrestack X F).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh X.deRham),
      Nonempty (pullbackCrystals (elementsProj X F) ⊣ R) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
  have := quasicategory_dgAlgebra k
  exists_rightAdjoint_of_hasCompactUnits _ (Prestack.leftFibrations_dgPointsMap _
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)))
    (hasCompactUnits_elementsProj hF)

include hF in
/-- Push-forward of crystals from a prestack of smooth elements is pointwise. -/
theorem hasPointwisePushforward_elementsProj :
    Prestack.HasPointwisePushforward (deRhamMap (elementsProj X F)) :=
  have := quasicategory_dgAlgebra k
  (exists_pushforward_of_hasCompactUnits _ (Prestack.leftFibrations_dgPointsMap _
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)))
    (hasCompactUnits_elementsProj hF)).1

include hF in
/-- **Pullback to a prestack of smooth elements** keeps the crystals without maps to those that
vanish over a class of points. -/
theorem leftOrthogonal_kernel_elementsProj {O : ObjectProperty X.obj}
    (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b)
    {A : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hA : (restrictCrystals O hO).kernel.leftOrthogonal A) :
    (restrictCrystals (fun b => O ((elementsProj X F).obj b))
      fun f => hO ((elementsProj X F).map f)).kernel.leftOrthogonal
        ((pullbackCrystals (elementsProj X F)).obj A) :=
  leftOrthogonal_kernel_pullbackCrystals (leftFibrations_pointsMap_elementsProj X F)
    (hasPointwisePushforward_elementsProj hF) hO hA

end SatakeTheory.MainEquivalence

end

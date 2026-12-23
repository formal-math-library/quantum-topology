import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ChartIndependence
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.IsolatedCovectors

/-!
# Covectors of inverse images along smooth maps

A covector of a smooth separated scheme belongs to a crystal if and only if its pullback along a
smooth map, for example the inclusion of an open part, belongs to the inverse image of the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_comap_iff`: maps that keep a chart.
* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_comap_iff_of_smooth`: smooth maps.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack
  (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {F F' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F')

/-- **The modules of an inverse image** at a chart are those of the crystal at the image of the
chart, in all degrees. -/
theorem nonempty_shift_chartModule_map_iso (w : F.Elements) [hw : Algebra.Smooth k w.1] (i : ℤ) :
    haveI : Algebra.Smooth k ((ofFunctor F).p.obj w) := hw
    haveI : Algebra.Smooth k ((ofFunctor F').p.obj ((CategoryOfElements.map f).obj w)) := hw
    Nonempty (inverse f ⋙ shiftFunctor _ i ⋙ chartModule (X := ofFunctor F) w ≅
      shiftFunctor _ i ⋙ chartModule (X := ofFunctor F') ((CategoryOfElements.map f).obj w)) := by
  have : Algebra.Smooth k ((ofFunctor F).p.obj w) := hw
  have : Algebra.Smooth k ((ofFunctor F').p.obj ((CategoryOfElements.map f).obj w)) := hw
  obtain ⟨e⟩ := nonempty_chartModule_map_iso f w
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (ofFunctor F').deRham) (hD := isStableCategory_qcoh
      (ofFunctor F).deRham) (F := Prestack.underlyingPullback (deRhamMap (ofFunctorMap f)))
    (preservesSmallColimits_underlyingPullback_field _)
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((inverse f).commShiftIso i).symm (chartModule (X := ofFunctor F) w) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (shiftFunctor _ i) e⟩

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals F'}
  (β : A →ₐ[k] End N) {K : CommAlgCat.{u} k} [IsDomain K] (hK : IsField K) (χ : A →ₐ[k] K)

include hK

/-- **Covectors of an inverse image** along a map that keeps a chart. -/
theorem isCharacteristic_comap_iff
    (hF : ∀ ⦃a b : (ofFunctor F).obj⦄, Algebra.Smooth k ((ofFunctor F).p.obj a) →
      Algebra.Smooth k ((ofFunctor F).p.obj b) → (ofFunctor F).HasInfinitesimalLifting a →
        (ofFunctor F).HasInfinitesimalLifting b → HaveSmoothCoproduct a b)
    (hF' : ∀ ⦃a b : (ofFunctor F').obj⦄, Algebra.Smooth k ((ofFunctor F').p.obj a) →
      Algebra.Smooth k ((ofFunctor F').p.obj b) → (ofFunctor F').HasInfinitesimalLifting a →
        (ofFunctor F').HasInfinitesimalLifting b → HaveSmoothCoproduct a b)
    {w : F.Elements} [hw : Algebra.Smooth k w.1] (h₁ : (ofFunctor F).HasInfinitesimalLifting w)
    (h₂ : (ofFunctor F').HasInfinitesimalLifting ((CategoryOfElements.map f).obj w)) {n : ℕ}
    (c : CoordinateSystem k w.1 (Fin n)) {x : F.obj K} (g : w ⟶ (⟨K, x⟩ : F.Elements))
    {y : F'.obj K} (h : f.app K x = y) (ξ : FunctorCovector y) :
    IsCharacteristic (X := ofFunctor F) (x := (⟨K, x⟩ : F.Elements))
        (((inverse f).mapEndAlgHom N).comp β) χ (ξ.comap f h) ↔
      IsCharacteristic (X := ofFunctor F') (x := (⟨K, y⟩ : F'.Elements)) β χ ξ := by
  have h₃ : Algebra.Smooth k ((ofFunctor F).p.obj w) := hw
  have h₄ : Algebra.Smooth k ((ofFunctor F').p.obj ((CategoryOfElements.map f).obj w)) := hw
  rw [isCharacteristic_iff (X := ofFunctor F) (x := (⟨K, x⟩ : F.Elements)) _ χ hF hK h₁ c g,
    isCharacteristic_iff (X := ofFunctor F') (x := (⟨K, y⟩ : F'.Elements)) β χ hF' hK h₂ c
      (mapTo f h g) ξ]
  refine exists_congr fun i => ?_
  obtain ⟨e⟩ := nonempty_shift_chartModule_map_iso f w i
  have : IsNoetherianRing (A ⊗[k] (ofFunctor F).p.obj w) := Algebra.FiniteType.isNoetherianRing A _
  exact CoordinateSystem.isCharacteristic_iff_of_iso (e.app N) fun a => e.hom.naturality (β a)

/-- **Covectors of an inverse image** along a smooth map of smooth separated schemes. -/
theorem isCharacteristic_comap_iff_of_smooth {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    [Smooth f.left] [Smooth Y.hom] [IsSeparated Y.hom] [IsSeparated X.hom]
    {N : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj Y)} (β : A →ₐ[k] End N)
    {x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj K}
    {y : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj K}
    (h : ((Scheme.schemePoints (CommRingCat.of k)).map f).app K x = y) (ξ : FunctorCovector y) :
    IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X))
        (x := (⟨K, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements))
        (((inverse ((Scheme.schemePoints (CommRingCat.of k)).map f)).mapEndAlgHom N).comp β) χ
        (ξ.comap _ h) ↔
      IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y))
        (x := (⟨K, y⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements)) β χ ξ := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  obtain ⟨B, b, -, -, hb, u, rfl⟩ := exists_scheme_chart hK y
  have sq := (IsPullback.of_hasPullback f b).map (Over.forget _)
  have hp : IsOpenImmersion (pullback.fst f b).left := MorphismProperty.of_isPullback sq.flip hb
  have hq : Smooth (pullback.snd f b).left := MorphismProperty.of_isPullback sq ‹_›
  have hX : Smooth X.hom := by
    rw [← Over.w f]
    infer_instance
  have hP : Smooth (pullback f b).hom := by
    rw [← Over.w (pullback.fst f b)]
    infer_instance
  obtain ⟨C, c, n, e, hc, g, hg⟩ := exists_scheme_chart hK (pullback.lift x _ h)
  obtain rfl : (algSpec (CommRingCat.of k)).map g.op ≫ c ≫ pullback.fst f b = x := by
    rw [reassoc_of% hg]
    exact pullback.lift_fst _ _ _
  obtain ⟨m, hm⟩ := (algSpec (CommRingCat.of k)).map_surjective (c ≫ pullback.snd f b)
  have hm' : m.unop.hom.toRingHom.Smooth := by
    have : Smooth ((algSpec (CommRingCat.of k)).map m).left := by
      rw [hm, Over.comp_left]
      infer_instance
    exact HasRingHomProperty.Spec_iff.1 this
  have hc' : IsOpenImmersion (c ≫ pullback.fst f b).left := by
    rw [Over.comp_left]
    infer_instance
  have h₁ : (algSpec (CommRingCat.of k)).map m ≫ b = (c ≫ pullback.fst f b) ≫ f := by
    rw [hm, Category.assoc, Category.assoc, pullback.condition]
  exact isCharacteristic_comap_iff ((Scheme.schemePoints (CommRingCat.of k)).map f) β hK χ
    (fun _ _ h₁ h₂ h₃ h₄ => haveSmoothCoproduct_scheme rfl h₃ h₄)
    (fun _ _ h₁ h₂ h₃ h₄ => haveSmoothCoproduct_scheme rfl h₃ h₄)
    (w := (⟨C, c ≫ pullback.fst f b⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements))
    (hw := smooth_of_isOpenImmersion c)
    (hasInfinitesimalLifting_of_isOpenImmersion (c ≫ pullback.fst f b))
    (hasInfinitesimalLifting_of_smooth (hasInfinitesimalLifting_of_isOpenImmersion b)
      (CategoryOfElements.homMk _ _ m.unop h₁) hm') e (CategoryOfElements.homMk _ _ g rfl) h ξ

end SatakeTheory.CoarseFunctor.Joint

end

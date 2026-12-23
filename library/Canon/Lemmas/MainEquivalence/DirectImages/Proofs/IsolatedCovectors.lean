import Canon.Lemmas.MainEquivalence.Covectors.FunctorCovectors
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals
import Canon.Lemmas.MainEquivalence.DirectImages.UniversalActions

/-!
# Isolated covectors of direct images

Let a crystal on the source of a map have a direct image, the value of the left adjoint of pullback.
A covector of the target may have a pullback that belongs to the crystal at only finitely many
points. The map sees isolated covectors if every such covector belongs to the direct image exactly
if there is such a point. Maps with this property compose.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.characteristicPoints`: the points over a covector.
* `SatakeTheory.CoarseFunctor.Joint.SeesIsolatedCovectors`: the property of maps.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.SeesIsolatedCovectors.comp`: composition.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  {F F' F'' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F') (f' : F' ⟶ F'')

/-- The crystals on a functor of points. -/
abbrev Crystals (F : CommAlgCat.{u} k ⥤ Type u) :=
  StableHomotopy (isStableCategory_qcoh (ofFunctor F).deRham)

/-- The inverse images of crystals along a map of functors of points. -/
abbrev inverse : Crystals F' ⥤ Crystals F :=
  hoPull (deRhamMap (ofFunctorMap f))

/-- Inverse images along a composite. -/
theorem inverse_comp : inverse (f ≫ f') = inverse f' ⋙ inverse f := by
  refine (congrArg hoPull ((functorDeRham k).map_comp f f')).trans ?_
  rw [hoPull, Prestack.underlyingPullback_comp]
  exact StableHomotopy.map_comp _ _

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The points over the point of a covector at which the pullback of the covector belongs to a
crystal. -/
def characteristicPoints {A : Type u} [CommRing A] [Algebra k A] {G : Crystals F}
    (α : A →ₐ[k] End G) {K : CommAlgCat.{u} k} [IsDomain K] (χ : A →ₐ[k] K) {y : F'.obj K}
    (ξ : FunctorCovector y) : Set (F.obj K) :=
  {x | ∃ h, IsCharacteristic (X := ofFunctor F) (x := (⟨K, x⟩ : F.Elements)) α χ (ξ.comap f h)}

/-- A map *sees isolated covectors* if a covector whose pullback belongs to a crystal at finitely
many points only belongs to the direct image of the crystal exactly if there is such a point. A
Noetherian algebra may act on the crystal. -/
def SeesIsolatedCovectors : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] [Algebra k A] [IsNoetherianRing A] ⦃G : Crystals F⦄
    ⦃N : Crystals F'⦄ (η : G ⟶ (inverse f).obj N) (α : A →ₐ[k] End G) (β : A →ₐ[k] End N),
    (inverse f).IsUniversalArrowTo η →
    (∀ a, (α a : G ⟶ G) ≫ η = η ≫ (inverse f).map (β a : N ⟶ N)) →
    ∀ ⦃K : Type u⦄ [Field K] [Algebra k K] [IsAlgClosed K] (χ : A →ₐ[k] CommAlgCat.of k K)
      ⦃y : F'.obj (CommAlgCat.of k K)⦄ (ξ : FunctorCovector y),
      (characteristicPoints f α χ ξ).Finite →
        (IsCharacteristic (X := ofFunctor F') (x := (⟨_, y⟩ : F'.Elements)) β χ ξ ↔
          (characteristicPoints f α χ ξ).Nonempty)

variable {f f'}

/-- **Maps that see isolated covectors compose**, if the first one has direct images. -/
theorem SeesIsolatedCovectors.comp (hf : SeesIsolatedCovectors f) (hf' : SeesIsolatedCovectors f')
    (h : ∀ G : Crystals F, ∃ (N : Crystals F') (η : G ⟶ (inverse f).obj N),
      (inverse f).IsUniversalArrowTo η) : SeesIsolatedCovectors (f ≫ f') := by
  intro A _ _ _ G N τ α β hτ hαβ K _ _ _ χ z ξ hξ
  obtain ⟨M, σ, hσ⟩ := h G
  obtain ⟨γ, hγ⟩ := hσ.exists_algHom α
  obtain ⟨η, hη, hη'⟩ := hσ.exists_factor (inverse_comp f f') hτ
  have h₁ (x : F.obj (CommAlgCat.of k K)) : x ∈ characteristicPoints (f ≫ f') α χ ξ ↔
      ∃ (y : F'.obj (CommAlgCat.of k K)) (hy : f'.app _ y = z),
        x ∈ characteristicPoints f α χ (ξ.comap f' hy) :=
    ⟨fun ⟨h, hx⟩ => ⟨f.app _ x, h, rfl, hx⟩, fun ⟨_, hy, h, hx⟩ =>
      ⟨(congrArg (f'.app _) h).trans hy, hx⟩⟩
  have h₂ (y : F'.obj (CommAlgCat.of k K)) (hy : f'.app _ y = z) :=
    hf σ α γ hσ hγ χ (ξ.comap f' hy) (hξ.subset fun x hx => (h₁ x).2 ⟨y, hy, hx⟩)
  rw [hf' η γ β hη (fun a => hη' _ _ _ (hγ a) (hαβ a)) χ ξ]
  · exact ⟨fun ⟨y, hy, h⟩ => ((h₂ y hy).1 h).imp fun x hx => (h₁ x).2 ⟨y, hy, hx⟩,
      fun ⟨x, hx⟩ => ((h₁ x).1 hx).imp fun y ⟨hy, hx⟩ => ⟨hy, (h₂ y hy).2 ⟨x, hx⟩⟩⟩
  · refine (hξ.image (f.app (CommAlgCat.of k K))).subset fun y ⟨hy, h⟩ => ?_
    obtain ⟨x, hx⟩ := (h₂ y hy).1 h
    exact ⟨x, (h₁ x).2 ⟨y, hy, hx⟩, hx.1⟩

end SatakeTheory.CoarseFunctor.Joint

end

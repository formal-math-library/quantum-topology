import Canon.Lemmas.FurtherNotions.TheorySpaces.ClassComponents
import Canon.Lemmas.FurtherNotions.TheorySpaces.EquivariantClasses
import Canon.Lemmas.StableHomotopy.SignLoopAdditive

/-!
# The maps of spectra under equivariant classes of maps

The classes of maps between two `ℤ/2`-spectra in the Borel homotopy category are the components of
the space of equivariant maps. Forgetting the action of `ℤ/2` on a class gives the component of the
map of spectra under the equivariant map.

## Main definitions

* `Supplements.TheorySpaces.underlying X Y`: the map of spectra under an equivariant map.

## Main results

* `Supplements.TheorySpaces.mapπ₀_underlying_equivariantClassesEquiv`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram Localization.Construction FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

/-- The map under the identity, as a homotopy fixed point, is the identity. -/
theorem forget_identityVertex {G : Type} [Group G] (F : Action SSet.Spectrum.{0} G) :
    (homotopyFixedPoints.forget (discreteSSet G) (actionSpace (conjugationAction F F))).app _
      (identityVertex F) = coherentMapsSpace.ofHom (𝟙 F.V) := by
  let φ := familyAction.homEquiv (familyAction.unit ((universalAction G).obj Δ[0]) F)
  have h₁ := (fixedPointsEquiv (Δ[0] : SSet.{0}) (conjugationAction F F)).symm_apply_apply φ
  have h₂ : φ.hom = SSet.const (coherentMapsSpace.ofHom (𝟙 F.V)) := familySpectrum.homEquiv_unit
  have h₃ := congrArg (fun k => k.app (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})), fun _ => oneApp (discreteSSet G) (op ⦋0⦌)))
      ((congrArg Action.Hom.hom h₁).trans h₂)
  refine (homotopyFixedPoints.forget_app_apply _ _ _ _).trans (h₃.trans ?_)
  exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => (coherentMapsSpace F.V F.V).map θ.op _)
    SimplexCategory.const_eq_id).trans ((coherentMapsSpace F.V F.V).map_id_apply _ _)

variable {X X' Y : GSpectrum.{0} ℤˣ}

/-- The map of spectra under an equivariant map. -/
abbrev underlying (X Y : GSpectrum.{0} ℤˣ) : equivariantMaps X Y ⟶
    spectrumMaps X.toSequentialSpectrum Y.toSequentialSpectrum :=
  homotopyFixedPoints.forget (discreteSSet ℤˣ) (conjugationMaps X Y)

/-- The map under the identity of a `ℤ/2`-spectrum is the identity. -/
theorem mapπ₀_underlying_identityClass (Y : GSpectrum.{0} ℤˣ) :
    SSet.mapπ₀ (underlying Y Y) (identityClass Y) = componentOf (𝟙 Y.toSequentialSpectrum) := by
  let F := (stabilisedAction ℤˣ).obj Y
  have h := (homotopyFixedPoints.forget_app_apply (discreteSSet ℤˣ) (actionSpace
    (conjugationAction F F)) _ (identityVertex F)).symm.trans (forget_identityVertex F)
  refine congrArg SSet.π₀.mk ((homotopyFixedPoints.forget_app_apply (discreteSSet ℤˣ)
    (conjugationMaps Y Y) _ _).trans ((congrArg (fun k =>
      (conjugationAction.map (stabilisedUnit Y) (𝟙 F)).hom.app (op ⦋0⦌) k) h).trans ?_))
  refine (congrArg (fun k => k.app (op ⦋0⦌) (coherentMapsSpace.ofHom (𝟙 F.V)))
    (conjugationAction.map_hom (stabilisedUnit Y))).trans
      ((coherentMapsSpace.source_ofHom _ _).trans
        (congrArg coherentMapsSpace.ofHom ((Category.comp_id _).trans ?_)))
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (singularSpectrum.map_id _).symm)

/-- The map under the restriction of an equivariant map is the restriction of the map under it. -/
theorem mapπ₀_underlying_map (f : X' ⟶ X) (x : SSet.π₀ (equivariantMaps X Y)) :
    SSet.mapπ₀ (underlying X' Y) (SSet.mapπ₀ (equivariantMaps.map f (𝟙 Y)) x) =
      SSet.mapπ₀ ((spectrumMapsFunctor.map f.hom.op).app Y.toSequentialSpectrum)
        (SSet.mapπ₀ (underlying X Y) x) := by
  induction x with | mk a =>
  have h : conjugationMap f (𝟙 Y) = (spectrumMapsFunctor.map f.hom.op).app Y.toSequentialSpectrum :=
    (congrArg (_ ≫ ·) ((spectrumMapsFunctor.obj _).map_id _)).trans (Category.comp_id _)
  refine congrArg SSet.π₀.mk ((homotopyFixedPoints.forget_app_apply (discreteSSet ℤˣ)
    (conjugationMaps X' Y) _ _).trans ((congrArg (fun k => k.app (op ⦋0⦌)
      (a.1.app _ (𝟙 _) fun _ => oneApp (discreteSSet ℤˣ) _)) h).trans ?_))
  exact congrArg (fun k => ((spectrumMapsFunctor.map f.hom.op).app Y.toSequentialSpectrum).app _ k)
    (homotopyFixedPoints.forget_app_apply (discreteSSet ℤˣ) (conjugationMaps X Y) _ a).symm

/-- **The map under an equivariant class** is the class with the action forgotten. -/
theorem mapπ₀_underlying_equivariantClassesEquiv (φ : GSpectrum.BorelHomotopyClasses X Y) :
    SSet.mapπ₀ (underlying X Y) (equivariantClassesEquiv X Y φ) =
      componentOfClass (GSpectrum.hoForget.map φ) := by
  let c (Z : GSpectrum.{0} ℤˣ) := Equiv.ofBijective _
    (bijective_componentOfClass (X := Z.toSequentialSpectrum) (Y := Y.toSequentialSpectrum))
  let Ψ : (GSpectrum.borelWeakEquivalences ℤˣ).Localization ⥤ (Type 1)ᵒᵖ := GSpectrum.hoForget ⋙
    (yoneda.obj (SequentialSpectrum.toHomotopyCategory.obj Y.toSequentialSpectrum)).rightOp
  have h := apply_pull_of_natural (Φ := hoEquivariantComponents Y) (Ψ := Ψ)
    (fun Z x => (c Z).symm (SSet.mapπ₀ (underlying Z Y) x)) (fun Z Z' f x => by
      refine (c Z).injective (((c Z).apply_symm_apply _).trans ?_)
      refine (congrArg (SSet.mapπ₀ (underlying Z Y)) (pull_toBorelHomotopyCategory_map f x)).trans
        ((mapπ₀_underlying_map f x).trans ?_)
      refine Eq.trans ?_ (componentOfClass_map_comp f.hom _).symm
      exact congrArg _ ((c Z').apply_symm_apply _).symm) φ (identityClass Y)
  refine ((c X).apply_symm_apply _).symm.trans (congrArg (c X) (h.trans ?_))
  have h₁ : (c Y).symm (SSet.mapπ₀ (underlying Y Y) (identityClass Y)) = 𝟙 _ :=
    (c Y).symm_apply_eq.2 ((mapπ₀_underlying_identityClass Y).trans
      ((componentOfClass_map (𝟙 Y.toSequentialSpectrum)).symm.trans
        (congrArg componentOfClass (SequentialSpectrum.toHomotopyCategory.map_id _))))
  exact (congrArg (GSpectrum.hoForget.map φ ≫ ·) h₁).trans (Category.comp_id _)

end Supplements.TheorySpaces

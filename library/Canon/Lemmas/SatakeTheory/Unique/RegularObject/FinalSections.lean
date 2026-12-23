import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Existence.FinalTuples
import Canon.Lemmas.SatakeTheory.Unique.StepSections

/-!
# Sections of sources of final arrows

Let a functor over the operators of the factorisation operad keep universal arrows, and let all maps
of a section of its target be universal.  The sources of final arrows to the values of this section
are a section of the source.  It has exterior products as values at separate labels when final
arrows are transported along the joining of separate labels.

## Main results

* `SatakeTheory.isStronglyCocartesian_map_of_transportsFinal`: universal maps of the section.
* `SatakeTheory.isExteriorSection_of_isFinalFrom`: exterior products.
-/

universe w

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- All arrows are universal for the identity functor. -/
theorem isStronglyCocartesian_id_map {𝒮 : Type*} [Category* 𝒮] {r s : 𝒮} (f : r ⟶ s) :
    (𝟭 𝒮).IsStronglyCocartesian f f where
  toIsHomLift := IsHomLift.map (𝟭 𝒮) f
  universal_property' g φ hφ := by
    have h : φ = f ≫ g := (IsHomLift.fac' (𝟭 𝒮) (f ≫ g) φ).trans (by simp)
    exact ⟨g, ⟨IsHomLift.map (𝟭 𝒮) g, h.symm⟩, fun χ ⟨hχ, _⟩ =>
      (IsHomLift.fac' (𝟭 𝒮) g χ).trans (by simp)⟩

/-- A functor all of whose maps are universal keeps all arrows. -/
theorem keepsAt_id {ℳ 𝒮 : Type*} [Category* ℳ] [Category* 𝒮] {M : ℳ ⥤ 𝒮} {T : 𝒮 ⥤ ℳ}
    (hT : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s), M.IsStronglyCocartesian f (T.map f)) {r s : 𝒮} (f : r ⟶ s)
    (x : 𝒮) : KeepsAt (𝟭 𝒮) M T f x := fun y φ hφ => by
  have := hφ.toIsHomLift
  subst_hom_lift (𝟭 𝒮) f φ
  exact hT φ

/-- The identity functor has universal arrows. -/
theorem hasLifts_id (𝒮 : Type*) [Category* 𝒮] : HasLifts (𝟭 𝒮) := fun r s f x hx => by
  subst hx
  exact ⟨s, f, isStronglyCocartesian_id_map f⟩

section

variable {𝒴 ℳ 𝒮 : Type*} [Category* 𝒴] [Category* ℳ] [Category* 𝒮] {Q : 𝒴 ⥤ 𝒮} {M : ℳ ⥤ 𝒮}
  {F : 𝒴 ⥤ ℳ} {T : 𝒮 ⥤ ℳ} {H : 𝒮 ⥤ 𝒴} (hF : F ⋙ M = Q)
  (hk : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s) a, KeepsAt Q M F f a)
  (hT : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s), M.IsStronglyCocartesian f (T.map f)) (hH : H ⋙ Q = 𝟭 𝒮)
  {σ : H ⋙ F ⟶ T} (hσ : ∀ x, IsFinalFrom Q M F x (σ.app x))

include hF hk hT hH hσ

/-- **The maps of a section of sources of final arrows are universal** along maps along which final
arrows are transported. -/
theorem isStronglyCocartesian_map_of_transportsFinal (hQ : HasLifts Q) {r s : 𝒮} {f : r ⟶ s}
    (hf : TransportsFinal Q M F f) : Q.IsStronglyCocartesian f (H.map f) :=
  KeepsAt.of_transportsFinal hF hk hQ hH σ hσ (hasLifts_id 𝒮) hf rfl (keepsAt_id hT f r) f
    (isStronglyCocartesian_id_map f)

end

variable {𝒴 ℳ : Type*} [Category* 𝒴] [Category* ℳ] {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  {M : ℳ ⥤ FactorisationOperad.{w}} {F : 𝒴 ⥤ ℳ} {T : FactorisationOperad.{w} ⥤ ℳ}
  {H : FactorisationOperad.{w} ⥤ 𝒴} (hF : F ⋙ M = Q)
  (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)
  (hT : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y), M.IsStronglyCocartesian f (T.map f))
  (hTM : T ⋙ M = 𝟭 _) (hH : H ⋙ Q = 𝟭 _) {σ : H ⋙ F ⟶ T}
  (hσ : ∀ X, IsFinalFrom Q M F X (σ.app X)) (hQ : HasTuples Q) (hM : HasTuples M)

include hF hk hT hTM hH hσ hQ hM

/-- **A section of sources of final arrows has exterior products as values** at separate labels if
final arrows exist and are transported along the joining of separate labels. -/
theorem isExteriorSection_of_isFinalFrom
    (hfin : ∀ y, ∃ (a : 𝒴) (c : F.obj a ⟶ y), IsFinalFrom Q M F (M.obj y) c)
    (hj : ∀ ⦃X⦄, IsSeparate X → TransportsFinal Q M F (joinLabels X)) : IsExteriorSection Q H where
  isHomLift_map f := by
    have : (H ⋙ Q).IsHomLift f f := hH ▸ IsHomLift.map (𝟭 _) f
    exact isHomLift_map_of_comp H Q f f
  isStronglyCocartesian_step {p} i := by
    have h := keepsAt_positionMap_of_final (P := 𝟭 _) (X := steps p) (x := steps p) hQ hM hF hk hH
      hTM σ hσ (hasLifts_id _) (fun b => keepsAt_id hT _ _) (fun b z ρ hρ => by
        obtain ⟨a, c, hc⟩ := hfin z
        exact ⟨a, c, IsHomLift.codomain_eq M (positionMap (steps p) b) ρ ▸ hc⟩) i
      (positionMap _ i) (isStronglyCocartesian_id_map _)
    exact positionMap_steps i ▸ h
  isStronglyCocartesian_join hX := isStronglyCocartesian_map_of_transportsFinal hF hk hT hH hσ
    (fun X Y f x hx => hQ.hasImages f x hx) (hj hX)

end SatakeTheory

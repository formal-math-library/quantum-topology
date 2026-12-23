import Canon.Lemmas.HigherCat.TrivialActionFixedPoints
import Canon.Lemmas.Supplements.TheorySpaces.FixedPointSuspension
import Canon.Lemmas.Supplements.TheorySpaces.SignFamilies
import Canon.Lemmas.Supplements.TheorySpaces.UnderlyingClass

/-!
# An equivariant class that vanishes when the action is forgotten

For the trivial actions on a sphere spectrum and on `Σ²Iℤ(1)` there is an equivariant class of maps
that is not zero although the map of spectra under it is: a family over `Bℤ/2` of maps that is zero
at the vertex, but not constant. Suspension gives such a class for the suspended spectra.

## Main results

* `Supplements.TheorySpaces.exists_hoForget_map_eq_zero`
* `Supplements.TheorySpaces.exists_hoForget_map_eq_zero_suspension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat GSpectrum
open CobordismProgram FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

variable (P A : SequentialSpectrum.{0})

/-- The action of `ℤ/2` on the maps between two spectra with the trivial action is trivial. -/
theorem smulApp_trivial (c : SimplexCategoryᵒᵖ) (g : (discreteSSet ℤˣ).obj c)
    (y : (conjugationMaps ((trivial ℤˣ).obj P) ((trivial ℤˣ).obj A)).obj c) :
    smulApp (discreteSSet ℤˣ) _ g y = y :=
  congrArg (fun k : spectrumMaps P A ⟶ spectrumMaps P A => k.app c y)
    (bimap_id spectrumMapsFunctor P A)

/-- The equivariant maps between two spectra with the trivial action are the families over `Bℤ/2` of
maps of spectra, and the map under an equivariant one is the value at the vertex. -/
theorem exists_equiv_signFamilies : ∃ (v : signSpace _⦋0⦌)
    (e : SSet.π₀ ((ihom signSpace).obj (spectrumMaps P A)) ≃
      SSet.π₀ (equivariantMaps ((trivial ℤˣ).obj P) ((trivial ℤˣ).obj A))),
    ∀ x, SSet.mapπ₀ (underlying _ _) (e x) = SSet.mapπ₀ (ihomEvalAt signSpace _ v) x := by
  let Y := conjugationMaps ((trivial ℤˣ).obj P) ((trivial ℤˣ).obj A)
  let q := nerveToFixedPoints (Y := Y) (smulApp_trivial P A)
  have hq : IsIso q := isIso_nerveToFixedPoints _
  let v := (universalSpaceQuotient ℤˣ).app (op ⦋0⦌) fun _ => oneApp (discreteSSet ℤˣ) (op ⦋0⦌)
  refine ⟨v, Equiv.ofBijective _ (isWeakEquivalence_of_isIso q).bijective_mapπ₀, fun x => ?_⟩
  induction x with | mk a =>
  refine congrArg SSet.π₀.mk ((homotopyFixedPoints.forget_app_apply (discreteSSet ℤˣ) Y _ _).trans
    (congrArg (a.app (op ⦋0⦌) (𝟙 _)) ((signSpace.map_id_apply _ v).symm.trans ?_)))
  exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => signSpace.map θ.op v) SimplexCategory.const_eq_id.symm

variable {P}

/-- **A class that is hidden by the action**: for the trivial actions on a sphere spectrum and on
`Σ²Iℤ(1)` some equivariant class of maps that is not zero becomes zero when the action is
forgotten. -/
theorem exists_hoForget_map_eq_zero (hP : Nonempty (SequentialSpectrum.toHomotopyCategory.obj P ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum)) :
    ∃ g : BorelHomotopyClasses ((trivial ℤˣ).obj P)
      ((trivial ℤˣ).obj (dimensionTarget 1 andersonDual)), g ≠ 0 ∧ hoForget.map g = 0 := by
  let A := dimensionTarget 1 andersonDual
  obtain ⟨v, e, he⟩ := exists_equiv_signFamilies P A
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, -⟩ := Nat.card_eq_two_iff.1
    (card_families_sphere hP v (componentOfClass 0))
  let c := (equivariantClassesEquiv ((trivial ℤˣ).obj P) ((trivial ℤˣ).obj A)).symm
  have h {z} (hz : SSet.mapπ₀ (ihomEvalAt signSpace _ v) z = componentOfClass 0) :
      hoForget.map (c (e z)) = 0 := by
    refine bijective_componentOfClass.1 ((mapπ₀_underlying_equivariantClassesEquiv _).symm.trans
      (Eq.trans (congrArg _ ?_) ((he z).trans hz)))
    exact Equiv.apply_symm_apply _ _
  by_cases h₀ : c (e x) = 0
  · refine ⟨c (e y), fun h₁ => hxy (Subtype.ext (e.injective (c.injective (h₀.trans h₁.symm)))),
      h hy⟩
  · exact ⟨c (e x), h₀, h hx⟩

/-- Forgetting the action commutes with the suspension. -/
theorem hoSuspension_comp_hoForget :
    hoSuspension ⋙ hoForget = hoForget ⋙ SequentialSpectrum.hoSuspension.{0} :=
  Localization.Construction.uniq _ _ rfl

/-- A functor `U` that commutes with functors `S` and `S'` and sends `g` to zero sends `S g` to
zero. -/
theorem map_map_eq_zero {C D : Type*} [Category C] [Category D] [Limits.HasZeroMorphisms D]
    {U : C ⥤ D} {S : C ⥤ C} {S' : D ⥤ D} [S'.PreservesZeroMorphisms] (h : S ⋙ U = U ⋙ S') {X Y : C}
    {g : X ⟶ Y} (hg : U.map g = 0) : U.map (S.map g) = 0 := by
  have e := Functor.congr_hom h g
  rw [Functor.comp_map, Functor.comp_map, hg, S'.map_zero] at e
  simpa using e

/-- **A hidden class for the suspended spectra**: some equivariant class of maps from a suspended
sphere spectrum to the suspension of `Σ²Iℤ(1)`, with the trivial actions, is not zero but becomes
zero when the action is forgotten. -/
theorem exists_hoForget_map_eq_zero_suspension {W : SequentialSpectrum.{0}}
    (hW : Nonempty (SequentialSpectrum.toHomotopyCategory.obj W ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.suspension)) :
    ∃ f : BorelHomotopyClasses ((trivial ℤˣ).obj W)
      ((trivial ℤˣ).obj (dimensionTarget 1 andersonDual)).suspension,
        f ≠ 0 ∧ hoForget.map f = 0 := by
  obtain ⟨i⟩ := hW
  obtain ⟨g, hg, hg'⟩ := exists_hoForget_map_eq_zero ⟨Iso.refl _⟩
  let j := (Action.trivialHomotopyFunctor ℤˣ).mapIso i ≪≫ (hoTrivialSuspension.app
    (SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum)).symm
  have := SequentialSpectrum.hoSuspensionLoopAdjunction.{0}.isLeftAdjoint
  have h₁ : hoForget.map (hoSuspension.map g) = 0 := map_map_eq_zero hoSuspension_comp_hoForget hg'
  have h₂ : hoSuspension.map g ≠ 0 := fun h => hg ((hoSuspension.map_eq_zero_iff).1 h)
  refine ⟨j.hom ≫ hoSuspension.map g, fun h => h₂ ?_, ?_⟩
  · exact (cancel_epi j.hom).1 (h.trans Limits.comp_zero.symm)
  · exact (hoForget.map_comp _ _).trans ((congrArg (_ ≫ ·) h₁).trans Limits.comp_zero)

end Supplements.TheorySpaces

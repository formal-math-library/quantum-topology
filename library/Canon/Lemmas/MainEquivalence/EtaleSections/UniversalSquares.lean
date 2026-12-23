import Canon.Lemmas.MainEquivalence.EtaleSections.InjectiveTransport
import Canon.Lemmas.MainEquivalence.EtaleSections.StrictUnder

/-!
# Squares out of a universal point

Maps under `R` out of a universal object that agree along an injective transport have homotopic
squares of arrows.

## Main results

* `MainEquivalence.squareClass_eq_of_isTransportInjective`
* `MainEquivalence.exists_squareClass_eq_of_sections`: the case of two sections of a map
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SimplicialCategory SSet InfinityCat CoherentNerve

noncomputable section

namespace MainEquivalence

/-- Morphisms of one class have one class along a further map. -/
theorem nerveClasses_map_eq_comp {J : Type v} [Category.{w} J] {X Y : SSet.{max v w}}
    (φ : nerve J ⟶ X) (ψ : X ⟶ Y) {a b : J} {f g : a ⟶ b}
    (h : (nerveClasses φ).map f = (nerveClasses φ).map g) :
    (nerveClasses (φ ≫ ψ)).map f = (nerveClasses (φ ≫ ψ)).map g :=
  congrArg (Truncated.mapHomotopyCategory ((truncation 2).map ψ)).map h

/-- Morphisms of one class along a functor of categories have images of one class. -/
theorem nerveClasses_map_eq_of_nerveMap {J J' : Type v} [Category.{w} J] [Category.{w} J']
    {X : SSet.{max v w}} (F : J ⥤ J') (φ : nerve J' ⟶ X) {a b : J} {f g : a ⟶ b}
    (h : (nerveClasses (nerveMap F ≫ φ)).map f = (nerveClasses (nerveMap F ≫ φ)).map g) :
    (nerveClasses φ).map (F.map f) = (nerveClasses φ).map (F.map g) :=
  have key (f : a ⟶ b) : (nerveClasses (nerveMap F ≫ φ)).map f ≍ (nerveClasses φ).map (F.map f) :=
    homMk_map_heq φ ((nerve.edgeMk f).map (nerveMap F)) (F.map f)
      (CategoryTheory.nerveMap_app_mk₁ F f)
  eq_of_heq ((key f).symm.trans ((heq_of_eq h).trans (key g)))

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] {S H : SSet.{u + 1}}
  [Quasicategory S] {q : S ⟶ SimplicialNerve C} {f : H ⟶ S} (hf : leftFibrations f) {R : C}
  {s : S _⦋0⦌} {L : nerve (Under R) ⟶ underObjects (𝟙 S) s}
  (hL : L ≫ underArrow s ≫ (ihom Δ[1]).map q = nerveMap (underToArrow R) ≫ strictArrows C)

include hf hL

/-- Two maps under `R` out of a universal object that agree along an injective transport have
homotopic squares. -/
theorem squareClass_eq_of_isTransportInjective {X Z Y : Under R} {c : (underObjects f s) _⦋0⦌}
    (hc : IsStronglyInitial c) (hcL : (underObjects.toArrowsUnder f s).app _ c =
      L.app (op ⦋0⦌) (ComposableArrows.mk₀ X)) {t₀ t₁ : X ⟶ Z} {π : Z ⟶ Y}
    (hπ : t₀ ≫ π = t₁ ≫ π) (hinj : IsTransportInjective f
      ((underObjects.base (𝟙 S) s).app _ ((nerve.edgeMk π).map L).edge)) :
    squareClass ((underToArrow R).map t₀) = squareClass ((underToArrow R).map t₁) := by
  have := (underObjects.leftFibrations_base (𝟙 S) s).innerFibration
  have : Quasicategory (underObjects (𝟙 S) s) :=
    quasicategory_of_innerFibration (underObjects.base (𝟙 S) s)
  have hcls := nerveClasses_map_eq_comp L (underArrow s ≫ (ihom Δ[1]).map q)
    (nerveClasses_map_eq_of_isTransportInjective
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (underObjects.isPullback_toArrowsUnder f s).flip hf) L hπ hc hcL
      (.of_isPullback (underObjects.isPullback_toArrowsUnder f s).flip hinj))
  rw [hL] at hcls
  exact nerveClasses_map_eq_of_nerveMap (underToArrow R) _ hcls

/-- Two sections under `R` of an injective transport to a universal object have homotopic
squares. -/
theorem exists_squareClass_eq_of_sections {B Z : C} {φ : R ⟶ B} {ρ : R ⟶ Z}
    {c : (underObjects f s) _⦋0⦌} (hc : IsStronglyInitial c)
    (hcL : (underObjects.toArrowsUnder f s).app _ c =
      L.app (op ⦋0⦌) (ComposableArrows.mk₀ (Under.mk φ))) {h₀ h₁ : B ⟶ Z} {p : Z ⟶ B}
    (w₀ : φ ≫ h₀ = ρ) (w₁ : φ ≫ h₁ = ρ) (hp₀ : h₀ ≫ p = 𝟙 B) (hp₁ : h₁ ≫ p = 𝟙 B)
    (hinj : ∀ π : Under.mk ρ ⟶ Under.mk φ, π.right = p → IsTransportInjective f
      ((underObjects.base (𝟙 S) s).app _ ((nerve.edgeMk π).map L).edge)) :
    ∃ a b : Arrow.mk φ ⟶ Arrow.mk ρ, a.right = h₀ ∧ b.right = h₁ ∧
      squareClass a = squareClass b := by
  let π : Under.mk ρ ⟶ Under.mk φ := Under.homMk p (by
    show ρ ≫ p = φ
    rw [← w₀, Category.assoc, hp₀, Category.comp_id])
  let t₀ : Under.mk φ ⟶ Under.mk ρ := Under.homMk h₀ w₀
  let t₁ : Under.mk φ ⟶ Under.mk ρ := Under.homMk h₁ w₁
  exact ⟨_, _, rfl, rfl, squareClass_eq_of_isTransportInjective hf hL hc hcL (t₀ := t₀) (t₁ := t₁)
    (π := π) (Under.UnderMorphism.ext (hp₀.trans hp₁.symm)) (hinj π rfl)⟩

end MainEquivalence

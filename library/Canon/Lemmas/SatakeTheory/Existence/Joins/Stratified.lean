import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Objects with given restrictions to separate labels

Let a category lie over the operators of the factorisation operad, and let a functor to it be given
on the tuples with separate labels.  An object over any tuple is stratified when it has restrictions
to these values, one for each map to separate labels.  Maps of stratified objects respect the
restrictions.  When one such map lies over each map of tuples, stratified objects are the values of
a functor.

## Main definitions and results

* `SatakeTheory.StratifiedObject P K X`: an object over `X` with restrictions to values of `K`.
* `SatakeTheory.StratifiedObject.IsMap`: maps that respect the restrictions.
* `SatakeTheory.StratifiedObject.push`: universal images of stratified objects are stratified.
* `SatakeTheory.StratifiedObject.functor`: functors from unique maps.
-/

universe w v u

open CategoryTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- The tuples of separate labels. -/
abbrev SeparateTuple : Type w := ObjectProperty.FullSubcategory IsSeparate.{w}

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})
  (K : SeparateTuple.{w} ⥤ 𝒳)

section Lifts

variable {P} {X Y Z : FactorisationOperad.{w}} {D E F : 𝒳} {f : X ⟶ Y} {g : Y ⟶ Z} {φ : D ⟶ E}

theorem comp_isHomLift {ψ : E ⟶ F} (hφ : P.IsHomLift f φ) (hψ : P.IsHomLift g ψ) :
    P.IsHomLift (f ≫ g) (φ ≫ ψ) :=
  inferInstance

/-- Arrows factor through universal ones. -/
theorem exists_factor (hφ : P.IsStronglyCocartesian f φ) {ψ : D ⟶ F} (hψ : P.IsHomLift (f ≫ g) ψ) :
    ∃ χ : E ⟶ F, P.IsHomLift g χ ∧ φ ≫ χ = ψ :=
  (Functor.IsStronglyCocartesian.universal_property P f φ g _ rfl ψ).exists

/-- Arrows are known after universal ones. -/
theorem eq_of_factor (hφ : P.IsStronglyCocartesian f φ) {χ χ' : E ⟶ F} (hχ : P.IsHomLift g χ)
    (hχ' : P.IsHomLift g χ') (h : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  Functor.IsStronglyCocartesian.ext P f φ g h

/-- An arrow is universal if its composite with a universal one is. -/
theorem isStronglyCocartesian_of_comp {ψ : E ⟶ F} (hφ : P.IsStronglyCocartesian f φ)
    (h : P.IsStronglyCocartesian (f ≫ g) (φ ≫ ψ)) (hψ : P.IsHomLift g ψ) :
    P.IsStronglyCocartesian g ψ :=
  Functor.IsStronglyCocartesian.of_comp P (f := f) (φ := φ)

end Lifts

/-- An object over a tuple with restrictions to the values of a functor on the tuples with separate
labels. -/
structure StratifiedObject (X : FactorisationOperad.{w}) where
  /-- The object. -/
  obj : 𝒳
  /-- Its restrictions to separate labels. -/
  restrict {U : SeparateTuple.{w}} (r : X ⟶ U.obj) : obj ⟶ K.obj U
  isHomLift_restrict {U : SeparateTuple.{w}} (r : X ⟶ U.obj) :
    P.IsHomLift r (restrict r)
  restrict_map {U V : SeparateTuple.{w}} (r : X ⟶ U.obj) (g : U ⟶ V) :
    restrict r ≫ K.map g = restrict (r ≫ g.hom)

namespace StratifiedObject

variable {P K} {X Y Z : FactorisationOperad.{w}} (A : StratifiedObject P K X)
  (B : StratifiedObject P K Y) (C : StratifiedObject P K Z)

/-- A map of stratified objects over a map of tuples. -/
structure IsMap (f : X ⟶ Y) (φ : A.obj ⟶ B.obj) : Prop where
  /-- It lies over the map of tuples. -/
  isHomLift : P.IsHomLift f φ
  /-- It respects restrictions. -/
  comp_restrict {U : SeparateTuple.{w}} (r : Y ⟶ U.obj) :
    φ ≫ B.restrict r = A.restrict (f ≫ r)

variable {A B C}

theorem IsMap.comp {f : X ⟶ Y} {g : Y ⟶ Z} {φ : A.obj ⟶ B.obj} {ψ : B.obj ⟶ C.obj}
    (hφ : IsMap A B f φ) (hψ : IsMap B C g ψ) : IsMap A C (f ≫ g) (φ ≫ ψ) where
  isHomLift := by
    have := hφ.isHomLift
    have := hψ.isHomLift
    infer_instance
  comp_restrict r := by
    rw [Category.assoc, hψ.comp_restrict, hφ.comp_restrict, Category.assoc]

theorem isMap_id (hA : P.obj A.obj = X) : IsMap A A (𝟙 X) (𝟙 A.obj) where
  isHomLift := IsHomLift.id hA
  comp_restrict r := by rw [Category.id_comp, Category.id_comp]

/-- Maps of stratified objects factor through universal arrows. -/
theorem IsMap.exists_lift {f : X ⟶ Y} {g : Y ⟶ Z} {p : A.obj ⟶ B.obj} (hp : IsMap A B f p)
    (hp' : P.IsStronglyCocartesian f p) {φ : A.obj ⟶ C.obj} (hφ : IsMap A C (f ≫ g) φ) :
    ∃ ψ : B.obj ⟶ C.obj, IsMap B C g ψ ∧ p ≫ ψ = φ := by
  obtain ⟨ψ, hψ, e⟩ := exists_factor hp' hφ.isHomLift
  refine ⟨ψ, ⟨hψ, fun r => eq_of_factor hp' (comp_isHomLift hψ (C.isHomLift_restrict r))
    (B.isHomLift_restrict (g ≫ r)) ?_⟩, e⟩
  rw [← Category.assoc, e, hφ.comp_restrict, hp.comp_restrict, Category.assoc]

variable (A)

variable (hK : ∀ {U V : SeparateTuple.{w}} (g : U ⟶ V), P.IsHomLift g.hom (K.map g))

/-- The universal image of a stratified object, with the restrictions of this object. -/
def push {f : X ⟶ Y} {F : 𝒳} {p : A.obj ⟶ F} (hp : P.IsStronglyCocartesian f p) :
    StratifiedObject P K Y where
  obj := F
  restrict r := (exists_factor hp (A.isHomLift_restrict (f ≫ r))).choose
  isHomLift_restrict r := (exists_factor hp (A.isHomLift_restrict (f ≫ r))).choose_spec.1
  restrict_map r g := by
    have hr := exists_factor hp (A.isHomLift_restrict (f ≫ r))
    have hrg := exists_factor hp (A.isHomLift_restrict (f ≫ r ≫ g.hom))
    refine eq_of_factor hp (comp_isHomLift hr.choose_spec.1 (hK g)) hrg.choose_spec.1 ?_
    rw [← Category.assoc, hr.choose_spec.2, hrg.choose_spec.2, A.restrict_map, Category.assoc]

/-- The universal arrow respects the restrictions. -/
theorem isMap_push {f : X ⟶ Y} {F : 𝒳} {p : A.obj ⟶ F} (hp : P.IsStronglyCocartesian f p) :
    IsMap A (A.push hK hp) f p where
  isHomLift := hp.toIsHomLift
  comp_restrict r := (exists_factor hp (A.isHomLift_restrict (f ≫ r))).choose_spec.2

/-- The value at separate labels. -/
def ofSeparate (U : SeparateTuple.{w}) : StratifiedObject P K U.obj where
  obj := K.obj U
  restrict r := K.map (ObjectProperty.homMk r)
  isHomLift_restrict r := hK (ObjectProperty.homMk r)
  restrict_map _ _ := (K.map_comp _ _).symm

omit A

/-- **Functors from unique maps**: stratified objects over all tuples are the values of a functor if
there is one map over each map of tuples. -/
def functor (A : ∀ X, StratifiedObject P K X)
    (h : ∀ {X Y} (f : X ⟶ Y), ∃! φ, IsMap (A X) (A Y) f φ) : FactorisationOperad.{w} ⥤ 𝒳 where
  obj X := (A X).obj
  map f := (h f).choose
  map_id X := ((h (𝟙 X)).choose_spec.2 _ (isMap_id (by
    have := (h (𝟙 X)).choose_spec.1.isHomLift
    exact IsHomLift.domain_eq P (𝟙 X) (h (𝟙 X)).choose))).symm
  map_comp f g := ((h (f ≫ g)).choose_spec.2 _
    ((h f).choose_spec.1.comp (h g).choose_spec.1)).symm

end StratifiedObject

end SatakeTheory

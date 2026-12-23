import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ThomInjective
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ZeroParts

/-!
# The inverse images of classes on the zeros of coordinates

Let a map of quotient stacks respect two families of characters. Then it gives a map of the sums of
the line bundles, and inverse images of the classes on the zeros of some coordinates.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.zeros`: the inverse image of a sheaf on the sum of line
  bundles, restricted to the zeros of some coordinates.
* `WebsterWilliamson.QuotientStack.lineSum.pullZeros`: the inverse images of its classes.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.comap_pullZeros`: the restriction to the sum of line
  bundles.
* `WebsterWilliamson.QuotientStack.lineSum.pullZeros_pullZeros`: the composite of two maps.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S T U : QuotientStack k}

section Square

variable {S' T' : QuotientStack k} {π : Map S' S} (hπ : π.IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {Φ : Map S' T'} (hΦ : Φ.IsSmooth) {π' : Map T' T} (hπ' : π'.IsSmooth)
  (h : π'.comp Φ = φ.comp π) {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)

/-- The morphism that a morphism to an inverse image gives for a commutative square of maps. -/
def squareMap : (inverseImage hπ ℤ_[ℓ]).obj P ⟶
    (inverseImage hΦ ℤ_[ℓ]).obj ((inverseImage hπ' ℤ_[ℓ]).obj Q) :=
  have hψ : (φ.comp π).IsSmooth := Map.IsSmooth.comp hφ hπ
  (inverseImage hπ ℤ_[ℓ]).map f ≫ (Classes.compIso F ℓ @hπ @hφ @hψ rfl).hom.app Q ≫
    (Classes.compIso F ℓ @hΦ @hπ' @hψ h).inv.app Q

instance [IsIso f] : IsIso (squareMap @hπ @hφ @hΦ @hπ' h f) := by
  rw [squareMap]
  infer_instance

theorem comap_squareMap [NeZero (ℓ : k)]
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (y : Classes Q) : Classes.comap (squareMap @hπ @hφ @hΦ @hπ' h f)
        (Classes.pull @hΦ _ (Classes.pull @hπ' Q y)) =
      Classes.pull @hπ P (Classes.comap f (Classes.pull @hφ Q y)) := by
  have hψ : (φ.comp π).IsSmooth := Map.IsSmooth.comp hφ hπ
  rw [Classes.pull_comap, Classes.pull_pull @hπ @hφ @hψ rfl, Classes.pull_pull @hΦ @hπ' @hψ h,
    Classes.comap_comap, Classes.comap_comap, squareMap, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  exact congrArg (fun g ↦ Classes.comap (_ ≫ g) (Classes.pull @hψ Q y)) (Category.comp_id _)

end Square

namespace lineSum

variable {ι : Type} {χ : ι → Character S} (hπ : (projection χ).IsSmooth)

section Sheaf

variable (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (I : Finset ι)

/-- The restriction of the inverse image of a sheaf to the zeros of some coordinates. -/
abbrev zeros : Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]) :=
  closedPartObj (noCommonZero_of_hom (t := coordinate χ) (I := I)) ((inverseImage hπ ℤ_[ℓ]).obj P)

/-- The restriction map. -/
abbrev toZeros : (inverseImage hπ ℤ_[ℓ]).obj P ⟶ zeros @hπ P I :=
  toClosedPart (noCommonZero_of_hom (t := coordinate χ) (I := I)) ((inverseImage hπ ℤ_[ℓ]).obj P)

variable {I} {I' : Finset ι} (u : I ⟶ I')

/-- The restriction to the zeros of more coordinates. -/
abbrev zerosMap : zeros @hπ P I ⟶ zeros @hπ P I' :=
  ((zeroParts F ℤ_[ℓ] (coordinate χ)).map u).app ((inverseImage hπ ℤ_[ℓ]).obj P)

theorem toZeros_zerosMap : toZeros @hπ P I ≫ zerosMap @hπ P u = toZeros @hπ P I' :=
  toClosedPart_zeroParts_map u _

end Sheaf

section Map

variable {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)

omit [Fintype k] in
theorem projection_comp_map : (projection χ').comp (map φ h) = φ.comp (projection χ) :=
  rfl

/-- A morphism to an inverse image gives one on the sums of line bundles. -/
abbrev sheafHom : (inverseImage hπ ℤ_[ℓ]).obj P ⟶
    (inverseImage hΦ ℤ_[ℓ]).obj ((inverseImage hπ' ℤ_[ℓ]).obj Q) :=
  squareMap @hπ @hφ @hΦ @hπ' projection_comp_map f

variable (I : Finset ι)

/-- The map of the restrictions to the zeros of some coordinates. -/
def zerosHom : zeros @hπ P I ⟶ (inverseImage hΦ ℤ_[ℓ]).obj (zeros @hπ' Q I) :=
  closedPartHom le_rfl (sheafHom @hπ @hπ' @hφ @hΦ f) ≫ (isOpenQuotient_inverseImage_toClosedPart
    @hΦ (fun _ _ _ _ _ ↦ rfl) ((inverseImage hπ' ℤ_[ℓ]).obj Q) I).closedPartIso.hom

theorem toZeros_zerosHom : toZeros @hπ P I ≫ zerosHom @hπ @hπ' @hφ @hΦ f I =
    sheafHom @hπ @hπ' @hφ @hΦ f ≫ (inverseImage hΦ ℤ_[ℓ]).map (toZeros @hπ' Q I) := by
  rw [zerosHom, toClosedPart_closedPartHom_assoc, IsOpenQuotient.toClosedPart_closedPartIso_hom]

theorem zerosHom_map_zerosMap {I I' : Finset ι} (u : I ⟶ I') :
    zerosHom @hπ @hπ' @hφ @hΦ f I ≫ (inverseImage hΦ ℤ_[ℓ]).map (zerosMap @hπ' Q u) =
      zerosMap @hπ P u ≫ zerosHom @hπ @hπ' @hφ @hΦ f I' := by
  rw [← cancel_epi (toZeros @hπ P I), reassoc_of% toZeros_zerosHom, ← Functor.map_comp,
    toZeros_zerosMap, reassoc_of% toZeros_zerosMap @hπ P u, toZeros_zerosHom]

theorem isIso_zerosHom [IsIso f] : IsIso (zerosHom @hπ @hπ' @hφ @hΦ f I) := by
  have : IsIso (closedPartHom (hP := noCommonZero_of_hom (t := coordinate χ) (I := I))
      (hQ := noCommonZero_of_hom (t := coordinate χ) (I := I)) le_rfl
        (sheafHom @hπ @hπ' @hφ @hΦ f)) :=
    inferInstanceAs (IsIso ((closedPart _).map (sheafHom @hπ @hπ' @hφ @hΦ f)))
  rw [zerosHom]
  infer_instance

section Comp

variable {χ'' : ι → Character U} {θ : Map T U} (hθ : θ.IsSmooth)
  {h' : ∀ i, (χ'' i).pullback θ = χ' i} (hπ'' : (projection χ'').IsSmooth)
  (hΘ : (map θ h').IsSmooth) {R : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])}
  (g : Q ⟶ (inverseImage hθ ℤ_[ℓ]).obj R) {η : Map S U} (hη : η.IsSmooth) (h₁ : θ.comp φ = η)
  {h'' : ∀ i, (χ'' i).pullback η = χ i} (hH : (map η h'').IsSmooth)

omit [Fintype k] in
include h₁ in
theorem map_comp_map : (map θ h').comp (map φ h) = map η h'' := by
  subst h₁
  rfl

theorem sheafHom_comp : sheafHom @hπ @hπ' @hφ @hΦ f ≫
      (inverseImage hΦ ℤ_[ℓ]).map (sheafHom @hπ' @hπ'' @hθ @hΘ g) ≫
        (Classes.compIso F ℓ @hΦ @hΘ @hH (map_comp_map h₁)).hom.app
          ((inverseImage hπ'' ℤ_[ℓ]).obj R) =
      sheafHom @hπ @hπ'' @hη @hH (f ≫ (inverseImage hφ ℤ_[ℓ]).map g ≫
        (Classes.compIso F ℓ @hφ @hθ @hη h₁).hom.app R) := by
  subst h₁
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
  rfl

theorem zerosHom_comp : zerosHom @hπ @hπ' @hφ @hΦ f I ≫
      (inverseImage hΦ ℤ_[ℓ]).map (zerosHom @hπ' @hπ'' @hθ @hΘ g I) ≫
        (Classes.compIso F ℓ @hΦ @hΘ @hH (map_comp_map h₁)).hom.app (zeros @hπ'' R I) =
      zerosHom @hπ @hπ'' @hη @hH (f ≫ (inverseImage hφ ℤ_[ℓ]).map g ≫
        (Classes.compIso F ℓ @hφ @hθ @hη h₁).hom.app R) I := by
  let α := Classes.compIso F ℓ @hΦ @hΘ @hH (map_comp_map h₁)
  have hα := α.hom.naturality (toZeros @hπ'' R I)
  rw [← cancel_epi (toZeros @hπ P I), toZeros_zerosHom,
    ← sheafHom_comp @hπ @hπ' @hφ @hΦ f @hθ @hπ'' @hΘ g @hη h₁ @hH,
    reassoc_of% toZeros_zerosHom @hπ @hπ' @hφ @hΦ f I, Category.assoc, Category.assoc, ← hα,
    ← Functor.map_comp_assoc, toZeros_zerosHom, Functor.map_comp_assoc]
  rfl

end Comp

section Classes

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The inverse image of classes on the zeros of some coordinates. -/
def pullZeros : Classes (zeros @hπ' Q I) →ₗ[ℤ_[ℓ]] Classes (zeros @hπ P I) :=
  Classes.comap (zerosHom @hπ @hπ' @hφ @hΦ f I) ∘ₗ Classes.pull @hΦ (zeros @hπ' Q I)

theorem comap_toZeros_pullZeros (z : Classes (zeros @hπ' Q I)) :
    Classes.comap (toZeros @hπ P I) (pullZeros @hπ @hπ' @hφ @hΦ f I z) =
      Classes.comap (sheafHom @hπ @hπ' @hφ @hΦ f)
        (Classes.pull @hΦ _ (Classes.comap (toZeros @hπ' Q I) z)) := by
  rw [Classes.pull_comap, Classes.comap_comap, pullZeros, LinearMap.comp_apply, Classes.comap_comap,
    toZeros_zerosHom]

variable {I} in
theorem comap_pullZeros {y : Classes Q} {z : Classes (zeros @hπ' Q I)}
    (hz : Classes.comap (toZeros @hπ' Q I) z = Classes.pull @hπ' Q y) :
    Classes.comap (toZeros @hπ P I) (pullZeros @hπ @hπ' @hφ @hΦ f I z) =
      Classes.pull @hπ P (Classes.comap f (Classes.pull @hφ Q y)) := by
  rw [comap_toZeros_pullZeros, hz, comap_squareMap]

theorem pullZeros_pullZeros {χ'' : ι → Character U} {θ : Map T U} (hθ : θ.IsSmooth)
    {h' : ∀ i, (χ'' i).pullback θ = χ' i} (hπ'' : (projection χ'').IsSmooth)
    (hΘ : (map θ h').IsSmooth) {R : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])}
    (g : Q ⟶ (inverseImage hθ ℤ_[ℓ]).obj R) {η : Map S U} (hη : η.IsSmooth) (h₁ : θ.comp φ = η)
    {h'' : ∀ i, (χ'' i).pullback η = χ i} (hH : (map η h'').IsSmooth)
    (z : Classes (zeros @hπ'' R I)) :
    pullZeros @hπ @hπ' @hφ @hΦ f I (pullZeros @hπ' @hπ'' @hθ @hΘ g I z) =
      pullZeros @hπ @hπ'' @hη @hH (f ≫ (inverseImage hφ ℤ_[ℓ]).map g ≫
        (Classes.compIso F ℓ @hφ @hθ @hη h₁).hom.app R) I z := by
  rw [pullZeros, pullZeros, pullZeros, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, Classes.pull_comap, Classes.pull_pull @hΦ @hΘ @hH (map_comp_map h₁),
    Classes.comap_comap, Classes.comap_comap, Category.assoc, zerosHom_comp]

theorem comap_zerosMap_pullZeros {I I' : Finset ι} (u : I ⟶ I') (z : Classes (zeros @hπ' Q I')) :
    Classes.comap (zerosMap @hπ P u) (pullZeros @hπ @hπ' @hφ @hΦ f I' z) =
      pullZeros @hπ @hπ' @hφ @hΦ f I (Classes.comap (zerosMap @hπ' Q u) z) := by
  rw [pullZeros, pullZeros, LinearMap.comp_apply, LinearMap.comp_apply, Classes.pull_comap,
    Classes.comap_comap, Classes.comap_comap, zerosHom_map_zerosMap]

theorem pullZeros_mul (c : ChernClasses.{w} k F ℓ) {ξ : Character (lineSum χ)}
    {ξ' : Character (lineSum χ')} (hξ : ∀ (A : Type) [CommRing A] [Algebra k A]
      (g : (lineSum χ).Group A), ξ'.value A ((map φ h).onGroup A g) = ξ.value A g)
    (z : Classes (zeros @hπ' Q I)) : pullZeros @hπ @hπ' @hφ @hΦ f I (c.mul ξ' z) =
      c.mul ξ (pullZeros @hπ @hπ' @hφ @hΦ f I z) := by
  rw [pullZeros, LinearMap.comp_apply, LinearMap.comp_apply, c.pull_mul @hΦ hξ, c.comap_mul]

end Classes

end Map

end lineSum

end WebsterWilliamson.QuotientStack

import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins
import Canon.Lemmas.SatakeTheory.Existence.Strata.Functors
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfColours

/-!
# Joins of values as transports

In the triangulated categories of objects over the tuples of colours, a join of values of a functor
of one label is the transport of a family of values.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.exists_transport`
-/

universe w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.OneLabelFunctor

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  {C : Type u₁} [Category.{v₁} C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} [MonoidalCategory C] {F : OneLabelFunctor C P}
  {M : h.stratification.Realisation P}

/-- **Joins of values are transports** of families of values. -/
theorem IsValueJoin.exists_transport {p : ℕ} {V : Fin p → C} {X : FactorisationOperad.{w}}
    {f : steps p ⟶ X} {J : 𝒯 X} (hJ : F.IsValueJoin V f ((M.incl X).obj J)) :
    ∃ A : 𝒯 (steps p), Nonempty ((T f).obj A ≅ J) ∧ ∀ (b : Fin p) {U : 𝒯 (steps 1)}
      (i : F.toFunctor.obj (V b) ≅ (M.incl _).obj U), P.IsHomLift (𝟙 (steps 1)) i.hom →
        Nonempty ((T (positionMap (steps p) b)).obj A ≅ U) := by
  obtain ⟨T₀, a, ⟨hT, hT'⟩, ha⟩ := hJ
  obtain ⟨A, φ, hφ⟩ := M.exists_iso T₀ hT
  have hφ' : P.IsHomLift (𝟙 (steps p)) φ.inv := inferInstance
  have key {Y : FactorisationOperad.{w}} {g : steps p ⟶ Y} {B : 𝒯 Y} (c : T₀ ⟶ (M.incl Y).obj B)
      (hc : P.IsStronglyCocartesian g c) : Nonempty ((T g).obj A ≅ B) := by
    obtain ⟨i, -⟩ := M.exists_iso_of_isStronglyCocartesian _ (M.isStronglyCocartesian g A)
      (φ.inv ≫ c) (isStronglyCocartesian_comp (.of_isIso P (𝟙 (steps p)) φ.inv) hc
        (Category.id_comp _).symm)
    exact ⟨i⟩
  refine ⟨A, key a ha, fun b U i hi => ?_⟩
  obtain ⟨π, hπ⟩ := hT' b
  exact key (π ≫ i.hom) (isStronglyCocartesian_comp hπ (.of_isIso P (𝟙 (steps 1)) i.hom)
    (Category.comp_id _).symm)

end SatakeTheory.OneLabelFunctor

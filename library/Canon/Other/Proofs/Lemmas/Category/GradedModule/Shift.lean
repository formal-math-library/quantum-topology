import Canon.Other.Proofs.Category.GradedModule.Restrict
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Shifts of finite dimensional graded modules

Shifts compose by adding, are equivalences and pass restriction along a map that keeps degrees.

## Main definitions

* `Canon.GradedLeftModule.finiteShiftAdd`: the composite of two shifts.
* `Canon.GradedLeftModule.finiteShiftEquivalence`: a shift as an equivalence.
* `Canon.GradedLeftModule.finiteShiftRestrictIso`: shifts pass restriction.
-/

noncomputable section

open CategoryTheory

namespace Canon.GradedLeftModule

universe w v u u'

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {G : Type*} [AddCommGroup G]
  {𝒜 : G → Submodule k A}

/-- Shifting twice adds the degrees. -/
def shiftByAdd (M : GradedLeftModule.{w} 𝒜) (a b : G) :
    (M.shiftBy a).shiftBy b ≅ M.shiftBy (a + b) where
  hom := ⟨LinearMap.id, fun {i x} hx => show x ∈ M.piece (i - (a + b)) by
    rw [add_comm a b, ← sub_sub]; exact hx⟩
  inv := ⟨LinearMap.id, fun {i x} hx => show x ∈ M.piece (i - b - a) by
    rw [sub_sub, add_comm b a]; exact hx⟩

/-- Shifting by nothing changes nothing. -/
def shiftByZero (M : GradedLeftModule.{w} 𝒜) : M.shiftBy 0 ≅ M where
  hom := ⟨LinearMap.id, fun {i x} hx => show x ∈ M.piece i by
    rw [← sub_zero i]; exact hx⟩
  inv := ⟨LinearMap.id, fun {i x} hx => show x ∈ M.piece (i - 0) by rwa [sub_zero]⟩

instance (s : G) : (finiteShiftFunctor.{w} (𝒜 := 𝒜) s).Additive where

instance (s : G) : Functor.Linear k (finiteShiftFunctor.{w} (𝒜 := 𝒜) s) where

/-- The composite of two shifts. -/
def finiteShiftAdd (a b : G) :
    finiteShiftFunctor.{w} (𝒜 := 𝒜) a ⋙ finiteShiftFunctor b ≅ finiteShiftFunctor (a + b) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (M.obj.shiftByAdd a b))
    fun _ => rfl

/-- Shifts by equal degrees. -/
def finiteShiftCongr {a b : G} (h : a = b) :
    finiteShiftFunctor.{w} (𝒜 := 𝒜) a ≅ finiteShiftFunctor b := eqToIso (by rw [h])

/-- The shift by nothing. -/
def finiteShiftZero : finiteShiftFunctor.{w} (𝒜 := 𝒜) (0 : G) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ M.obj.shiftByZero) fun _ => rfl

/-- A shift is an equivalence, inverse to the opposite shift. -/
def finiteShiftEquivalence (s : G) :
    (finiteDimensional.{w} 𝒜).FullSubcategory ≌ (finiteDimensional.{w} 𝒜).FullSubcategory :=
  CategoryTheory.Equivalence.mk (finiteShiftFunctor s) (finiteShiftFunctor (-s))
    ((finiteShiftAdd s (-s) ≪≫ finiteShiftCongr (add_neg_cancel s) ≪≫ finiteShiftZero).symm)
    (finiteShiftAdd (-s) s ≪≫ finiteShiftCongr (neg_add_cancel s) ≪≫ finiteShiftZero)

section restrict

variable [IsNoetherianRing k] {B : Type u'} [Ring B] [Algebra k B] [SetLike.GradedOne 𝒜]
  {ℬ : G → Submodule k B} {φ : A →ₙₐ[k] B} (hφ : ∀ i, ∀ a ∈ 𝒜 i, φ a ∈ ℬ i)

/-- Restriction commutes with shifts. -/
def finiteShiftRestrictIso (s : G) :
    finiteShiftFunctor.{w} (𝒜 := ℬ) s ⋙ finiteRestrictFunctor φ hφ ≅
      finiteRestrictFunctor φ hφ ⋙ finiteShiftFunctor s :=
  NatIso.ofComponents (fun _ => ObjectProperty.isoMk _
    { hom := ⟨LinearMap.id, fun h => h⟩, inv := ⟨LinearMap.id, fun h => h⟩ }) fun _ => rfl

/-- Restriction between two shifts is one shifted restriction. -/
def shiftRestrictShiftIso (a b : G) :
    finiteShiftFunctor.{w} (𝒜 := ℬ) a ⋙ finiteRestrictFunctor φ hφ ⋙ finiteShiftFunctor b ≅
      finiteRestrictFunctor φ hφ ⋙ finiteShiftFunctor (a + b) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (finiteShiftRestrictIso hφ a) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (finiteShiftAdd a b)

/-- A functor that is a shifted restriction stays one between two shifts. -/
def shiftConjugateRestrictIso
    {E : (finiteDimensional.{w} ℬ).FullSubcategory ⥤ (finiteDimensional.{w} 𝒜).FullSubcategory}
    {b : G} (hE : E ≅ finiteRestrictFunctor φ hφ ⋙ finiteShiftFunctor b) (p q : G) :
    finiteShiftFunctor p ⋙ E ⋙ finiteShiftFunctor q ≅
      finiteRestrictFunctor φ hφ ⋙ finiteShiftFunctor (p + b + q) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight hE _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (finiteShiftAdd b q)) ≪≫ shiftRestrictShiftIso hφ p (b + q) ≪≫
      Functor.isoWhiskerLeft _ (finiteShiftCongr (add_assoc p b q).symm)

end restrict

end Canon.GradedLeftModule

end
